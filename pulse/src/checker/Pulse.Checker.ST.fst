(*
   Copyright 2023 Microsoft Research

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
*)

module Pulse.Checker.ST
open FStar.Tactics.V2
open Pulse.Syntax
open Pulse.Typing
open Pulse.Checker.Pure
open Pulse.Checker.Base
open Pulse.Reflection.Util

module T = FStar.Tactics.V2
module RU = Pulse.RuntimeUtils
module P = Pulse.Syntax.Printer
open Pulse.Checker.Prover
open Pulse.Show

let should_allow_ambiguous (t:term) : T.Tac bool =
  Pulse.Reflection.Util.head_has_attr_string "Pulse.Lib.Core.allow_ambiguous" t

open Pulse.PP
#push-options "--fuel 0 --ifuel 1 --z3rlimit_factor 3"
let check
  (g:env)
  (ctxt:slprop)
  (post_hint:post_hint_opt g)
  (res_ppname:ppname)
  (t:st_term { Tm_ST? t.term })
  // Used to check the match/raise generated when a native call is unwrapped;
  // passing the recursive checker avoids depending on Pulse.Checker itself.
  (check:check_t)
  : T.Tac (checker_result_t g ctxt post_hint) =

  let g = push_context "st" t.range g in
  let post_hint: post_hint_opt g = post_hint in
  let range = t.range in
  let Tm_ST { t=e; args } = t.term in
  if Cons? args then
    fail_doc g (Some t.range) [
      text "Internal error: trailing combinator arguments not lifted in Tm_ST";
      fquotes (pp t)
    ];
  let e, ty, eff = tc_term_elab g e in
  // A raising callee has an exception comp type. The call itself is the
  // outcome-valued computation it unfolds to; unwrap below splits it.
  let readback_call (ty:term) : option ((c:comp { not (exn_comp c) }) & option (term & term)) =
    match Pulse.Readback.readback_comp ty with
    | Some (C_ST_Exn exn r s) -> Some (exn_comp_as_st (C_ST_Exn exn r s), Some (exn, s.res))
    | Some (C_STDiv_Exn exn r s) -> Some (exn_comp_as_st (C_STDiv_Exn exn r s), Some (exn, s.res))
    | Some c -> Some (c, None)
    | None -> None
  in
  match readback_call ty with
  | None -> fail g (Some range) (Printf.sprintf "readback of %s failed" (show ty))
  | Some (C_Tot _, _) ->
    let h, a = T.collect_app_ln e in
    let (| _, _, th |) = Pulse.Checker.Pure.compute_term_type g h in
    let open Pulse.PP in
    fail_doc g 
      (Some range)
      [text "Expected an application of a function returning a computation type { stt, stt_ghost, stt_atomic }";
       text "But the application:";
       fquotes (pp e);
       text "is a total term";
       text "Maybe it is not fully applied?"]

  | Some (c0, _) -> (
    let allow_ambiguous = should_allow_ambiguous e in
    let (| g', ctxt', k |) = prove (RU.range_of_term e) g ctxt (comp_pre c0) allow_ambiguous in

    if not (RU.no_uvars_in_term e) then
      fail_doc g (Some range) [
        text "Unexpected unresolved uvars in the term:";
        fquotes (pp e)
      ];
    if not (RU.no_uvars_in_term ty) then
      fail_doc g (Some range) [
        text "Unexpected unresolved uvars in the type:";
        fquotes (pp ty)
      ];

    // remove spurious beta-redexes
    let e = e |> RU.beta_lax (elab_env g) |> RU.deep_compress in
    let ty = ty |> RU.beta_lax (elab_env g) |> RU.deep_compress in
    // As before, we trust that beta-reduction does not change the comp read
    // back from ty, so c is c0. For a raising callee, c is the outcome-valued
    // unfolding of ty, and elab_comp c is equal to ty only up to delta.
    let (c, raises) : ((c:comp { not (exn_comp c) }) & option (term & term)) =
      match readback_call ty with
      | Some r -> r
      | None -> fail g (Some range) (Printf.sprintf "readback of %s failed" (show ty)) in
    assume (c == c0);
    assume (elab_comp c == ty);

    let eff = core_check_term_at_type g' e ty in
    let t = { t with term = Tm_ST { t=e; args=[] }; effect_tag = Some (ctag_of_comp_st c) } in
    if not (eff = T.E_Total) then (
      match c with
      | C_ST _ | C_STDiv _ | C_STAtomic .. ->
        let open Pulse.PP in
        fail_doc g (Some range)
          [text "Application of a stateful or atomic computation cannot have a ghost effect";
          fquotes (pp t);
          text "has computation type";
          fquotes (pp c)]
      | C_STGhost .. ->
        let token = is_non_informative g' c in
        (match token with
         | None ->
           fail g' (Some range)
             (Printf.sprintf "Unexpected informative result for %s" (P.comp_to_string c))
         | Some _ -> ())
    );
 // TODO: thread through prover
      // The callee's exception comp type is a call-site control-flow
      // convention, not merely data of type outcome. Split EVERY such call,
      // even without a visible exception label and even when the source
      // discards the result. Otherwise `let _ = f (); ...` could swallow an
      // unhandled exceptional exit. A callee whose type is spelled as the
      // unfolding, stt (outcome ..) .., returns outcome data like any other.
      if Some? raises then
        let Some (exn, a) = raises in
        // Frame before splitting so both Normal and Raised carry ctxt'. The
        // Raised branch must then transfer that frame to its destination or
        // crossed cleanup scopes; it cannot leave it in a dead continuation.
        let c = add_frame c ctxt' in
        let framed : checker_result_t g ctxt NoHint =
          checker_result_for_st_typing (k NoHint (| t, c |)) res_ppname in
        // post_hint describes the unwrapped a-valued continuation, not the
        // intermediate outcome. Apply it only after unwrap's match.
        Pulse.Checker.Exceptions.unwrap post_hint res_ppname framed exn a (comp_post c) range check
      else if comp_post c `eq_tm` tm_is_unreachable then
        let framed = checker_result_for_st_typing (k _ (| t, add_frame c ctxt' |)) res_ppname in
        RU.record_stats "prove_post_hint" fun _ -> prove_post_hint framed post_hint range
      else
        // TODO: not sure why we need the type equality check below..
        let c = match_comp_res_with_post_hint t c post_hint in
        let framed = checker_result_for_st_typing (k _ (| t, add_frame c ctxt' |)) res_ppname in
        RU.record_stats "prove_post_hint" fun _ -> prove_post_hint framed post_hint range
  )
#pop-options