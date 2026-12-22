(*
   Copyright 2008-2014 Nikhil Swamy and Microsoft Research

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
module FStarC.Syntax.Free
open FStarC.Effect
open FStarC.List

open FStarC
open FStarC.Syntax
open FStarC.Syntax.Syntax
module UF = FStarC.Syntax.Unionfind

open FStarC.Class.Ord
open FStarC.Class.Show
open FStarC.Class.Setlike

let compare_uv uv1 uv2 : ML _ = UF.uvar_id uv1.ctx_uvar_head - UF.uvar_id uv2.ctx_uvar_head
let compare_universe_uvar x y : ML _ = UF.univ_uvar_id x - UF.univ_uvar_id y

instance deq_ctx_uvar : deq ctx_uvar = {
  (=?) = (fun u v -> UF.uvar_id u.ctx_uvar_head =? UF.uvar_id v.ctx_uvar_head);
}
instance ord_ctx_uvar : ord ctx_uvar = {
  super = Tactics.Typeclasses.solve;
  cmp = (fun u v -> UF.uvar_id u.ctx_uvar_head `cmp` UF.uvar_id v.ctx_uvar_head);
}
instance deq_univ_uvar : deq universe_uvar = {
  (=?) = (fun u v -> UF.univ_uvar_id u =? UF.univ_uvar_id v);
}
instance ord_univ_uvar : ord universe_uvar = {
  super = Tactics.Typeclasses.solve;
  cmp = (fun u v -> UF.univ_uvar_id u `cmp` UF.univ_uvar_id v);
}

let ctx_uvar_typ (u:ctx_uvar) : ML _ = 
    (UF.find_decoration u.ctx_uvar_head).uvar_decoration_typ


(********************************************************************************)
(************************* Free names and unif variables ************************)
(********************************************************************************)

type use_cache_t =
  | Def
  | Fvars
  | Full

(* We use an RBSet for the fvars, as order definitely does not matter here
and it's faster. *)
type free_vars_and_fvars = free_vars & RBSet.t Ident.lident

let no_free_vars : free_vars_and_fvars = {
    free_names      = empty();
    free_uvars      = empty();
    free_univs      = empty();
    free_univ_names = empty();
}, empty ()

(* The free variables are collected by a single traversal that adds every
   occurrence to an accumulator. Combining the sets of the subterms with
   unions instead costs the size of the sets at every node: for a term
   mentioning many distinct names (e.g., a large list of records of many
   different types) that is quadratic.

   The FlatSets keep their elements in the order of their first occurrence,
   and some clients depend on it (e.g., the order of universe
   generalization), so the traversal visits subterms in a fixed order.

   Only the components in [want] are collected. *)
noeq type want = {
  w_names      : bool;
  w_uvars      : bool;
  w_univs      : bool;
  w_univ_names : bool;
  w_fvars      : bool;
}

let want_none = { w_names = false; w_uvars = false; w_univs = false; w_univ_names = false; w_fvars = false }

let add_fvar (w:want) (fv:fv) (acc:free_vars_and_fvars) : ML free_vars_and_fvars =
  if w.w_fvars then fst acc, add fv.fv_name (snd acc) else acc
let add_bv (w:want) (x:bv) (acc:free_vars_and_fvars) : ML free_vars_and_fvars =
  if w.w_names then { fst acc with free_names = add x (fst acc).free_names }, snd acc else acc
let add_uv (w:want) (x:ctx_uvar) (acc:free_vars_and_fvars) : ML free_vars_and_fvars =
  if w.w_uvars then { fst acc with free_uvars = add x (fst acc).free_uvars }, snd acc else acc
let add_univ (w:want) (x:universe_uvar) (acc:free_vars_and_fvars) : ML free_vars_and_fvars =
  if w.w_univs then { fst acc with free_univs = add x (fst acc).free_univs }, snd acc else acc
let add_univ_name (w:want) (x:univ_name) (acc:free_vars_and_fvars) : ML free_vars_and_fvars =
  if w.w_univ_names then { fst acc with free_univ_names = add x (fst acc).free_univ_names }, snd acc else acc

let rec free_univs (w:want) u (acc:free_vars_and_fvars) : ML free_vars_and_fvars =
  match Subst.compress_univ u with
  | U_zero
  | U_bvar   _
  | U_unknown -> acc
  | U_name uname -> add_univ_name w uname acc
  | U_succ u -> free_univs w u acc
  | U_max us -> List.fold_left (fun acc x -> free_univs w x acc) acc us
  | U_unif u -> add_univ w u acc

//the interface of Syntax.Free now supports getting fvars in a term also
//fvars are not part of the free_vars record: the functions below compute a
//tuple, free_vars * set lident, where the second component is the fvars lids
//the use_cache flag no longer controls any memoization (there is none); it now
//only says whether to descend into the types of resolved unification
//variables (Full); what to collect is given by [want]
let rec free_names_and_uvs' (w:want) tm (use_cache:use_cache_t) (acc:free_vars_and_fvars)
  : ML free_vars_and_fvars =
    let t = Subst.compress tm in
    match t.n with
      | Tm_delayed _ -> failwith "Impossible"

      | Tm_name x ->
        add_bv w x acc

      | Tm_uvar (uv, _) ->
        let acc = add_uv w uv acc in
        if use_cache = Full
        then free_names_and_uvars w (ctx_uvar_typ uv) use_cache acc
        else acc

      | Tm_type u ->
        free_univs w u acc

      | Tm_bvar _ -> acc
      | Tm_fvar fv -> add_fvar w fv acc

      | Tm_constant _
      | Tm_lazy _
      | Tm_unknown ->
        acc

      | Tm_uinst(t, us) ->
        let acc = free_names_and_uvars w t use_cache acc in
        List.fold_left (fun acc u -> free_univs w u acc) acc us

      | Tm_abs {b; body=t; rc_opt=ropt} ->
        let acc = free_names_and_uvars_binders w [b] use_cache acc in
        let acc = free_names_and_uvars w t use_cache acc in
        (match ropt with
         | Some { residual_typ = Some t } -> free_names_and_uvars w t use_cache acc
         | _ -> acc)

      | Tm_arrow {b; comp=c} ->
        let acc = free_names_and_uvars_binders w [b] use_cache acc in
        free_names_and_uvars_comp w c use_cache acc

      | Tm_refine {b=bv; phi=t} ->
        let acc = free_names_and_uvars_binders w [mk_binder bv] use_cache acc in
        free_names_and_uvars w t use_cache acc

      | Tm_app {hd=t; arg} ->
        let acc = free_names_and_uvars w t use_cache acc in
        free_names_and_uvars_args w [arg] use_cache acc

      | Tm_match {scrutinee=t; ret_opt=asc_opt; brs=pats; rc_opt} ->
        let acc =
          match rc_opt with
          | Some { residual_typ = Some t } -> free_names_and_uvars w t use_cache acc
          | _ -> acc in
        let acc = free_names_and_uvars w t use_cache acc in
        let acc =
          match asc_opt with
          | None -> acc
          | Some (b, asc) ->
            let acc = free_names_and_uvars_binders w [b] use_cache acc in
            free_names_and_uvars_ascription w asc use_cache acc in
        pats |> List.fold_left (fun acc (p, wopt, t) ->
            let acc =
              pat_bvs p |> List.fold_left (fun acc x -> free_names_and_uvars w x.sort use_cache acc) acc in
            let acc =
              match wopt with
              | None -> acc
              | Some e -> free_names_and_uvars w e use_cache acc in
            free_names_and_uvars w t use_cache acc)
          acc

      | Tm_ascribed {tm=t1; asc} ->
        let acc = free_names_and_uvars w t1 use_cache acc in
        free_names_and_uvars_ascription w asc use_cache acc

      | Tm_let {lbs; body=t} ->
        let acc = free_names_and_uvars w t use_cache acc in
        snd lbs |> List.fold_left (fun acc lb ->
          let acc = free_names_and_uvars w lb.lbtyp use_cache acc in
          free_names_and_uvars w lb.lbdef use_cache acc)
        acc

      | Tm_quoted (tm, qi) ->
        begin match qi.qkind with
        | Quote_static  -> List.fold_left (fun acc t -> free_names_and_uvars w t use_cache acc) acc (snd qi.antiquotations)
        | Quote_dynamic -> free_names_and_uvars w tm use_cache acc
        end

      | Tm_meta {tm=t; meta=m} ->
        let acc = free_names_and_uvars w t use_cache acc in
        begin match m with
        | Meta_pattern (_, args) ->
            (* The pattern lists are visited last to first. *)
            List.fold_left (fun acc a -> free_names_and_uvars_args w a use_cache acc) acc (List.rev args)

        | Meta_monadic(_, t') ->
          free_names_and_uvars w t' use_cache acc

        | Meta_monadic_lift(_, _, t') ->
          free_names_and_uvars w t' use_cache acc

        | Meta_labeled _
        | Meta_desugared _
        | Meta_named _ -> acc
        end


and free_names_and_uvars_binders w bs use_cache acc : ML _ =
  bs |> List.fold_left (fun acc b ->
    free_names_and_uvars w b.binder_bv.sort use_cache acc) acc


and free_names_and_uvars_ascription w asc use_cache acc : ML _ =
  let asc, tacopt, _ = asc in
  let acc =
    match asc with
    | Inl t -> free_names_and_uvars w t use_cache acc
    | Inr c -> free_names_and_uvars_comp w c use_cache acc in
  match tacopt with
  | None -> acc
  | Some tac -> free_names_and_uvars w tac use_cache acc

and free_names_and_uvars w t use_cache acc : ML _ =
  free_names_and_uvs' w t use_cache acc

and free_names_and_uvars_args w args use_cache acc : ML _ =
   args |> List.fold_left (fun acc (x, _) -> free_names_and_uvars w x use_cache acc) acc

and free_names_and_uvars_comp w c use_cache acc : ML _ =
         match c.n with
            | Comp ct ->
              //return type, then the decreases clause, then the SMT patterns
              let acc = free_names_and_uvars w ct.result_typ use_cache acc in
              let acc =
                match List.tryFind (function DECREASES _ -> true | _ -> false) ct.flags with
                | Some (DECREASES dec_order) ->
                  free_names_and_uvars_dec_order w dec_order use_cache acc
                | _ -> acc
              in
              match List.tryFind (function SMTPAT _ -> true | _ -> false) ct.flags with
              | Some (SMTPAT p) -> free_names_and_uvars w p use_cache acc
              | _ -> acc

and free_names_and_uvars_dec_order w dec_order use_cache acc : ML _ =
  match dec_order with
  | Decreases_lex l ->
    l |> List.fold_left (fun acc t -> free_names_and_uvars w t use_cache acc) acc
  | Decreases_wf (rel, e) ->
    let acc = free_names_and_uvars w rel use_cache acc in
    free_names_and_uvars w e use_cache acc

let w_names = { want_none with w_names = true }
let w_uvars = { want_none with w_uvars = true }
let w_univs = { want_none with w_univs = true }
let w_univ_names = { want_none with w_univ_names = true }
let w_fvars = { want_none with w_fvars = true }

let names t : ML _ = (fst (free_names_and_uvars w_names t Def no_free_vars)).free_names
let names_comp c : ML _ = (fst (free_names_and_uvars_comp w_names c Def no_free_vars)).free_names
let names_of_binders (bs:binders) : ML _ =
  ((fst (free_names_and_uvars_binders w_names bs Def no_free_vars)).free_names)

let fvars t : ML _ = snd (free_names_and_uvars w_fvars t Fvars no_free_vars)

let uvars t : ML _ = (fst (free_names_and_uvars w_uvars t Def no_free_vars)).free_uvars
let uvars_uncached t : ML _ = (fst (free_names_and_uvars w_uvars t Def no_free_vars)).free_uvars
let uvars_full t : ML _ = (fst (free_names_and_uvars w_uvars t Full no_free_vars)).free_uvars

let univs t : ML _ = (fst (free_names_and_uvars w_univs t Def no_free_vars)).free_univs

let univnames t : ML _ = (fst (free_names_and_uvars w_univ_names t Def no_free_vars)).free_univ_names
let univnames_comp c : ML _ = (fst (free_names_and_uvars_comp w_univ_names c Def no_free_vars)).free_univ_names

let has_uvars_or_univ_uvars t : ML bool =
  let fv = fst (free_names_and_uvars { want_none with w_uvars = true; w_univs = true } t Def no_free_vars) in
  not (is_empty fv.free_uvars && is_empty fv.free_univs)
