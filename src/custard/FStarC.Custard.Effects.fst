(*
   Copyright 2008-2026 Microsoft Research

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

module FStarC.Custard.Effects

open FStarC
open FStarC.Effect
open FStarC.List
open FStarC.Syntax.Syntax
open FStarC.Custard.Syntax
open FStarC.Errors.Msg

module E      = FStarC.Errors
module Ident  = FStarC.Ident
module PC     = FStarC.Parser.Const
module S      = FStarC.Syntax.Syntax
module SS     = FStarC.Syntax.Subst
module TcEnv  = FStarC.TypeChecker.Env
module TcUtil = FStarC.TypeChecker.Util
module U      = FStarC.Syntax.Util
module Range  = FStarC.Range

(* [l] is expected to be a *root* effect name.  An effect abbreviation is a
   bare alias resolved away by the desugarer, so [comp_typ.effect_name] --- the
   only source [of_comp] draws from --- already is one, and there is nothing
   left to normalize. *)
let of_lid (env:TcEnv.env) (l:Ident.lident) : ML eff =
  (* Section 125.10.  An effect carrying [@@erasable] is [GHOST] by another
     name: a computation in it has no runtime content whatever its result
     type says, so it drops, duplicates and reorders exactly as a ghost one
     does.  [GHOST] itself is spelled out above rather than looked up because
     it is the one whose lid is known. *)
  if Ident.lid_equals l PC.effect_GHOST_lid
  || Ident.lid_equals l PC.effect_Ghost_lid
  || TcEnv.is_erasable_effect env l
  then E_Ghost
  else if Ident.lid_equals l PC.effect_PURE_lid
       || Ident.lid_equals l PC.effect_Pure_lid
       || Ident.lid_equals l PC.effect_Tot_lid
  then E_Pure
  else
    (* Everything else is impure.  We do not distinguish [Extract_reify] from
       [Extract_primitive] here: reification changes the *term* we extract, not
       the drop/duplicate/reorder question, which is all [eff] is used for.
       (Custard does not reify yet; a reifiable effect is extracted through its
       representation type, which is the same thing the ML pipeline does after
       reifying.) *)
    match TcUtil.effect_extraction_mode env l with
    | S.Extract_none reason ->
      E.raise_error0 E.Error_CustardUnextractableEffect [
        text ("Custard cannot extract the effect " ^ Ident.string_of_lid l ^ ".");
        text reason
      ]
    | _ -> E_Impure

(* Section 7.2: Pulse's [stt] and friends are not F* effects, they are type
   constructors carrying [@@extract_as_impure_effect].  The attribute has to be
   looked up on the head of the *normalized* codomain, because [stt] is usually
   behind an abbreviation. *)

(* Pulse.Lib.Outcome.stt_raises and stt_div_raises, the types of functions with
   a raises clause, carry [@@exn_comp_head] rather than the marker: they are
   abbreviations of [stt (outcome exn a) ..] that the Pulse checker keeps
   folded.  A raising function returns its outcome as data, so a call to one is
   an impure computation of that outcome type.  Unfold the head once, without
   normalizing ([t] may mention bound universes of the enclosing signature),
   so that such a call is not mistaken for a pure value -- and dropped when its
   result is unused. *)
let exn_comp_head_lid = Ident.lid_of_path ["Pulse"; "Lib"; "Outcome"; "exn_comp_head"] Range.dummyRange

let unfold_exn_comp (env:TcEnv.env) (fv:fv) (t:typ) : ML (option typ) =
  if not (TcEnv.fv_has_attr env fv exn_comp_head_lid) then None else
  match TcEnv.lookup_nonrec_definition [TcEnv.Unfold S.delta_constant] env fv.fv_name with
  | Some ([], def) ->
    let args = snd (U.head_and_args_full t) in
    let bs, body, _ = U.abs_formals def in
    let n = List.length bs in
    if List.length args < n then None
    else
      let now, rest = List.splitAt n args in
      Some (U.mk_app (SS.subst (U.subst_of_list bs now) body) rest)
  | _ -> None

let rec marked (env:TcEnv.env) (may_unfold:bool) (t:typ) : ML (option typ) =
  let hd, _ = U.head_and_args_full t in
  match (U.un_uinst (SS.compress hd)).n with
  | Tm_fvar fv when TcEnv.fv_has_attr env fv PC.extract_as_impure_effect_lid -> Some t
  | Tm_fvar fv when may_unfold ->
    (match unfold_exn_comp env fv t with
     | Some t' -> marked env false t'
     | None -> None)
  | _ -> None

let head_is_impure_marker (env:TcEnv.env) (t:typ) : ML bool =
  Some? (marked env true t)

let impure_effect_result (env:TcEnv.env) (t:typ) : ML (option typ) =
  match marked env true t with
  | Some t ->
    (* [stt a pre post]: the representation is [a], the indices are erased. *)
    (match snd (U.head_and_args_full t) with
     | (a, _) :: _ -> Some a
     | [] -> None)
  | None -> None

let is_erasable (env:TcEnv.env) (c:comp) : ML bool =
  TcEnv.is_erasable_effect env (U.comp_effect_name c)

(* Section 125.10.  What a computation *returns*, as a type.  An erasable
   effect returns nothing: [MGhost int] is an [int] the program cannot hold,
   so the type that describes the value a caller gets back is [unit].  Saying
   [int] there is not conservative, it is wrong --- the body extracts to [()],
   and a declaration that disagrees with its own body does not compile.  This
   is the same answer {!Extract.is_erasable} gives for a definition carrying
   the attribute itself; the difference is only where the attribute sits. *)
let result_typ (env:TcEnv.env) (c:comp) : ML typ =
  if is_erasable env c then S.t_unit else
  let r = U.comp_result c in
  match impure_effect_result env r with
  | Some a -> a
  | None -> r

let of_comp (env:TcEnv.env) (c:comp) : ML eff =
  let e = of_lid env (U.comp_effect_name c) in
  (* The promotion happens on the arrow, so it is visible at every call site of
     every function of that type -- including one reached through a [Poly]
     binder, which is the whole point. *)
  if head_is_impure_marker env (U.comp_result c) then E_Impure else e

(* -------------------------------------------------------------------- *)
(* Reification (section 7.5)                                            *)
(* -------------------------------------------------------------------- *)

let is_reifiable (env:TcEnv.env) (l:Ident.lident) : ML bool =
  match TcUtil.effect_extraction_mode env l with
  | S.Extract_reify -> true
  | _ -> false

(* The steps are the ML extraction's, deliberately: this reduction has to
   *finish the job*.  [reify e] is only a marker, and what makes it a term of
   the representation type is unfolding the effect's [bind] and [return], which
   is what [norm_reify] is for.  Leaving a [Tm_constant Const_reify] in the
   term would reach the translator as a node it has no meaning for. *)
let reify_steps : list TcEnv.step =
  [TcEnv.Inlining; TcEnv.ForExtraction; TcEnv.Unascribe]

let reify_comp (env:TcEnv.env) (c:comp) : ML typ =
  TcEnv.reify_comp env c S.U_unknown

(* The normalizer reduces [reify (bind e k)] and [reify (return v)], but a
   [let rec] is neither: it is not a monadic node, so [reify (let rec f = d in
   e)] is stuck, and everything *after* the [let rec] is left as an unreified
   [Tac] term.  Nothing downstream then knows those applications are effectful
   and they compile as if they were pure values -- which type-checks in F* but
   emits OCaml that adds a proofstate-taking closure to an integer.  A [let
   rec] does not bind the effect, so the reify commutes with it; we push it
   through by hand and reify the body, which is where the monadic structure
   resumes. *)
let rec maybe_reify (env:TcEnv.env) (t:term) (l:Ident.lident) : ML term =
  if not (is_reifiable env l) then t
  else
    match (SS.compress t).n with
    | Tm_let {lbs=(true, lbs); body} ->
      let lbs, body = SS.open_let_rec lbs body in
      let env' =
        List.fold_left
          (fun env lb -> match lb.lbname with
                         | Inl bv -> TcEnv.push_bv env bv
                         | Inr _ -> env)
          env lbs in
      let body = maybe_reify env' body l in
      let lbs, body = SS.close_let_rec lbs body in
      S.mk (Tm_let {lbs=(true, lbs); body}) t.pos
    | _ -> TcUtil.norm_reify env reify_steps (U.mk_reify t (Some l))
