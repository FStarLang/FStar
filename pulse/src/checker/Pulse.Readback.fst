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

module Pulse.Readback
open Pulse.Elaborate.Pure
module R = FStar.Reflection.V2
open Pulse.Syntax.Base
open Pulse.Reflection.Util
open Pulse.Common
module RU = Pulse.RuntimeUtils
module RT = FStar.Reflection.Typing
module T = FStar.Tactics.V2
module L = FStar.List.Tot.Base
let debug_log (f: unit -> T.Tac unit) : T.Tac unit = if RU.debug_at_level_no_module "readback" then f()

let readback_observability (t:R.term)
: option (obs:observability { same_term (elab_observability obs) t })
= let open R in
  match inspect_ln t with
  | R.Tv_FVar fv ->
    let fv_lid = inspect_fv fv in
    same_fvar t fv_lid;
    if fv_lid = observable_lid
    then Some Observable
    else if fv_lid = neutral_lid
    then Some Neutral
    else None
  | _ -> None

#push-options "--z3rlimit_factor 20"
// TODO: FIXME: may be mark as opaque_to_smt
let try_readback_st_comp (t:R.term)
  : option (c:comp{same_term (elab_comp c) t}) =

  let open R in
  let hd, args = collect_app_ln t in
  match inspect_ln hd with
  | Tv_UInst fv [u] ->
    let fv_lid = inspect_fv fv in
    if fv_lid = stt_lid
    then match args with
         | [res; pre; post] ->
           (match inspect_ln (fst post) with
            | Tv_Abs b body ->
              let res' = fst res in
              let pre' = fst pre in
              let post' = body in
              let c = C_ST {u; res=res'; pre=pre';post=post'} in
              assume (same_term (elab_comp c) t);
              Some (c <: c:Pulse.Syntax.Base.comp{ same_term (elab_comp c) t })
            | _ -> None)
         | _ -> None
    else if fv_lid = stt_div_lid
    then match args with
         | [res; pre; post] ->
          (match inspect_ln (fst post) with
           | Tv_Abs b body ->
             let res' = fst res in
             let pre' = fst pre in
             let post' = body in
             let c = C_STDiv {u; res=res'; pre=pre';post=post'} in
             assume (same_term (elab_comp c) t);
             Some (c <: c:Pulse.Syntax.Base.comp{ same_term (elab_comp c) t })
           | _ -> None)
         | _ -> None
    else if fv_lid = stt_atomic_lid
    then match args with
         | [res; obs; opened; pre; post] ->
           (match inspect_ln (fst post) with
            | Tv_Abs b body ->
              let res' = fst res in
              let? obs' = readback_observability (fst obs) in
              let opened' = fst opened in
              let pre' = fst pre in
              let post' = body in
              let c = C_STAtomic opened' obs' ({u; res=res'; pre=pre';post=post'}) in
              assume (same_term (elab_comp c) t);
              Some (c <: c:Pulse.Syntax.Base.comp { same_term (elab_comp c) t })
            | _ -> None)
         | _ -> None
    else if fv_lid = stt_ghost_lid
    then match args with
         | [res; inames; pre; post] ->
           (match inspect_ln (fst post) with
            | Tv_Abs b body ->
              let res' = fst res in
              let inames' = fst inames in
              let pre' = fst pre in
              let post' = body in
              let c = C_STGhost inames' ({u; res=res'; pre=pre';post=post'}) in
              assume (same_term (elab_comp c) t);
              Some (c <: c:Pulse.Syntax.Base.comp { same_term (elab_comp c) t })
            | _ -> None)
         | _ -> None    
    else None  
  | Tv_FVar fv
  | Tv_UInst fv [] ->
    // A transparent definition, recognized by its head like the stt family.
    // Types written as its unfolding are ordinary outcome-valued stt.
    let fv_lid = inspect_fv fv in
    if fv_lid = stt_raises_lid || fv_lid = stt_div_raises_lid
    then match args with
         | [exn; res; pre; post; raises] ->
           (match inspect_ln (fst post) with
            | Tv_Abs b body ->
              let s = {u=RT.u_zero; res=fst res; pre=fst pre; post=body} in
              let c =
                if fv_lid = stt_raises_lid
                then C_ST_Exn (fst exn) (fst raises) s
                else C_STDiv_Exn (fst exn) (fst raises) s in
              assume (same_term (elab_comp c) t);
              Some (c <: c:Pulse.Syntax.Base.comp { same_term (elab_comp c) t })
            | _ -> None)
         | _ -> None
    else None
  | _ -> None
#pop-options

let readback_comp (t:R.term)
  : option (c:comp { same_term (elab_comp c) t }) =

  let ropt = try_readback_st_comp t in
  match ropt with
  | Some c ->
    // debug_log (fun _ -> T.print (Printf.sprintf "readback_comp: %s as\n%s\n" (T.term_to_string t) (P.comp_to_string c)));
    ropt
  | _ ->
    let t' = t in
    Some (C_Tot t' <: c:comp{ same_term (elab_comp c) t })

let rec readback_pat (p : R.pattern) : option pattern =
  match p with
  | R.Pat_Cons fv _ args ->
    let fv = R.inspect_fv fv in
    let? args = map_opt_dec p readback_sub_pat args in
    Some (Pat_Cons {fv_name=fv; fv_range=range_0} args)
  | R.Pat_Constant c ->
    Some (Pat_Constant c)
  | R.Pat_Var st nm ->
    Some (Pat_Var nm (RU.map_seal st RU.deep_compress))
  | R.Pat_Dot_Term None -> Some (Pat_Dot_Term None)
  | R.Pat_Dot_Term (Some t) ->
    if R.Tv_Unknown? (R.inspect_ln t)
    then None
    else
      let t = RU.deep_compress t in
      let t = RU.set_range t range_0 in
      Some (Pat_Dot_Term (Some t))
  | _ -> None
and readback_sub_pat (pb : R.pattern & bool) : option (pattern & bool) =
  let (p, b) = pb in
  let? p = readback_pat p in
  Some (p, b)
