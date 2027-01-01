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

module FStarC.TypeChecker.Util

open FStarC
open FStarC.Effect
open FStarC.List
open FStarC.Errors
open FStarC.Errors.Msg
open FStarC.Pprint
open FStarC.Defensive
open FStarC.TypeChecker
open FStarC.TypeChecker.Common
open FStarC.TypeChecker.Env
open FStarC.TypeChecker.Rel
open FStarC.Syntax.Syntax
open FStarC.Ident
open FStarC.Syntax.Subst
open FStarC.Syntax
open FStar.Dyn
open FStarC.Class.Show
open FStarC.Class.PP
open FStarC.Class.Monoid

module Listlike = FStarC.Class.Listlike

module SS = FStarC.Syntax.Subst
module S = FStarC.Syntax.Syntax
module BU = FStarC.Util
module U = FStarC.Syntax.Util
module N = FStarC.TypeChecker.Normalize
module TcComm = FStarC.TypeChecker.Common
module C = FStarC.Parser.Const
module UF = FStarC.Syntax.Unionfind
module TEQ = FStarC.TypeChecker.TermEqAndSimplify
module Print = FStarC.Syntax.Print
module Overload = FStarC.TypeChecker.Overload
module Core = FStarC.TypeChecker.Core
module Visit = FStarC.Syntax.Visit
module VCUtil = FStarC.TypeChecker.VCUtil

open FStarC.Class.Setlike

let dbg_bind                 = Debug.get_toggle "Bind"
let dbg_Coercions            = Debug.get_toggle "Coercions"
let dbg_Dec                  = Debug.get_toggle "Dec"
let dbg_Extraction           = Debug.get_toggle "Extraction"
let dbg_LayeredEffects       = Debug.get_toggle "LayeredEffects"
let dbg_LayeredEffectsApp    = Debug.get_toggle "LayeredEffectsApp"
let dbg_Pat                  = Debug.get_toggle "Pat"
let dbg_Rel                  = Debug.get_toggle "Rel"
let dbg_ResolveImplicitsHook = Debug.get_toggle "ResolveImplicitsHook"
let dbg_Return               = Debug.get_toggle "Return"
let dbg_Simplification       = Debug.get_toggle "Simplification"
let dbg_SMTEncodingReify     = Debug.get_toggle "SMTEncodingReify"

(************************************************************************)
(* Unification variables *)
(************************************************************************)
let new_implicit_var reason r env k unrefine =
  Env.new_implicit_var_aux reason r env k Strict None unrefine

let close_guard_implicits env solve_deferred (xs:binders) (g:guard_t) : ML guard_t =
  if Options.eager_subtyping ()
  || solve_deferred
  then
    let solve_now, defer =
      g.deferred |> Listlike.to_list |> List.partition (fun (_, _, p) -> Rel.flex_prob_closing env xs p)
    in
    if !dbg_Rel
    then begin
      Format.print_string "SOLVE BEFORE CLOSING:\n";
      List.iter (fun (_, s, p) -> Format.print2 "%s: %s\n" s (Rel.prob_to_string env p)) solve_now;
      Format.print_string " ...DEFERRED THE REST:\n";
      List.iter (fun (_, s, p) -> Format.print2 "%s: %s\n" s (Rel.prob_to_string env p)) defer;
      Format.print_string "END\n"
    end;
    let g = Rel.solve_non_tactic_deferred_constraints false env ({g with deferred = Listlike.from_list solve_now}) in
    let g = {g with deferred = Listlike.from_list defer} in
    g
  else g

let check_uvars r t : ML _ =
  let uvs = Free.uvars t in
  if not (is_empty uvs) then begin
    (* ignoring the hide_uvar_nums and print_implicits flags here *)
    Options.push();
    Options.set_option "hide_uvar_nums" (Options.Bool false);
    Options.set_option "print_implicits" (Options.Bool true);
    Errors.log_issue r Errors.Error_UnconstrainedUnificationVar
      (Format.fmt2 "Unconstrained unification variables %s in type signature %s; \
       please add an annotation" (show uvs) (show t));
    Options.pop()
  end

(************************************************************************)
(* Extracting annotations, notably the decreases clause, for a recursive definion *)
(* We support several styles of writing decreases clauses:

   1. val f (x:t) : Tot t' (decreases d)
      let rec f x = e

      and variations such as the following, where the definition is
      partially annotated.

      val f (x:t) : Tot t' (decreases d)
      let rec f (x:t) : t' = e

   2. val f (x:t) : Tot t'
      let rec f x : Tot _ (decreases d) = e

   3. let rec f (x:t) : Tot t' (decreases d) = e

   4. let rec f x = e

   The first style is mainly for legacy reasons. Annotating a `val`
   with a decreases clause isn't pretty, but there is a fair bit of
   code using it.

   The second style is useful in conjunction with interfaces, where
   the val may appear in the interface and is defined using a
   recursive function separately. It may also be useful when the user
   wants to check the type of f first and separately from the
   definition, and then try to define it afterwards.

   The third style is common in another scenarios.

   The fourth style leaves it to type inference to figure output.

   A fifth style is the following:

   5. val f (x:t) : Tot t (decreases d)
      let rec f (x:t) : Tot t' (decreases d) = e

   where the decreases clause appears more than once. This style now
   raises a warning.

   In the function below,
       extract_let_rec_annotation env lb

   the general idea is to

     1. prefer the decreases clause annotated on the
        term, if any

     2. Remove the decreases clause from the ascription on the body

     3. construct a type with the decreases clause and use that as the
        lbtyp, which TcTerm will use to implement the termination
        check

   returns the following:

   - lb.univ_vars: The opened universe names for the letbinding
     (incidentally, they are the same as the input univ_vars)

   - lbtyp: This is the type to be used to check the recursive
     definition.

       - In case 1, it is simply the annotated type from the
         val, i.e., lb.lbtyp

       - In case 2, we lift the decreases clause from the ascription
         and return  `x:t -> Tot t' (decreases d)`

       - In case 3, it is simply the ascribed type

       - In case 4, just build a type `_ -> _` and return it

       - In case 5, warn and ignore the decrease clause on the val,
         and treat it as case 2

   - lbdef: lb.lbdef adapted to remove any decreases clause annotation

   - check: A flag that signals when the constructed type should be
     re-typechecked. Except in case 1, the flag is set.
*)
(************************************************************************)
let extract_let_rec_annotation env (lb:letbinding) :
    ML (list univ_name
   & typ
   & term
   & bool) //true indicates that the type needs to be checked; false indicates that it is already checked
   =
  let {lbname; lbunivs=univ_vars; lbtyp=t; lbdef=e} = lb in
  let rng = S.range_of_lbname lbname in
  let t = SS.compress t in
  let u_subst, univ_vars = SS.univ_var_opening univ_vars in
  let e = SS.subst u_subst e in
  let t = SS.subst u_subst t in
  if !dbg_Dec
  then Format.print2 "extract_let_rec_annotation lbdef=%s; lbtyp=%s\n"
                 (show e)
                 (show t);
  let env = Env.push_univ_vars env univ_vars in
  let un_arrow t =
    (* Under the unary representation an n-ary arrow *is* a Tot-nested spine, so
       flattening recovers exactly the binders the arrow was built with. *)
      match (SS.compress t).n with
      | Tm_arrow _ ->
        U.arrow_formals_comp_strict t
      | _ ->
        raise_error rng Errors.Fatal_LetRecArgumentMismatch [
            text "Recursive functions must be introduced at arrow types.";
        ]
  in
  (* [n_opt], when given, is the arity the definition is written at, i.e. the
     number of binders of its outermost lambda. It cannot be recovered from
     [tarr] alone: the arrow node is unary, so a definition ascribed
     [Tot (int -> int)] is indistinguishable from one ascribed [int -> int],
     while [annot] may stop earlier because it carries a decreases clause. *)
  let reconcile_let_rec_ascription_and_body_type tarr lbtyp_opt (n_opt:option int) =
      let get_decreases c =
          U.comp_flags c |> BU.prefix_until (function DECREASES _ -> true | _ -> false)
      in
      let fallback () =
        let bs, c = U.arrow_formals_comp_strict tarr in
        match get_decreases c with
        | Some (pfx, DECREASES d, sfx) ->
           let c = Env.comp_set_flags env c (pfx @ sfx) in
           U.arrow bs c, tarr, true
        | _ -> tarr, tarr, true
      in
      match lbtyp_opt with
      | None ->
        fallback()

      | Some annot ->
        let bs, c =
          match n_opt with
          | Some n -> N.get_n_binders_no_unrefine env n tarr
          | None -> un_arrow tarr
        in
        let n_bs = List.length bs in
        let bs', c' = N.get_n_binders_no_unrefine env n_bs annot in
        if List.length bs' <> n_bs
        then raise_error rng Errors.Fatal_LetRecArgumentMismatch [
                 text "Arity mismatch on let rec annotation";
                 text "(explain)";
               ];
        let move_decreases d flags flags' =
          let d' =
            let s = U.rename_binders bs bs' in
            SS.subst_decreasing_order s d
          in
          let c = Env.comp_set_flags (Env.push_binders env bs) c flags in
          let tarr = U.arrow bs c in
          let c' = Env.comp_set_flags (Env.push_binders env bs') c' (DECREASES d'::flags') in
          let tannot = U.arrow bs' c' in
          tarr, tannot, true
        in
        match get_decreases c, get_decreases c' with
        | None, _ -> tarr, annot, false
        | Some (pfx, DECREASES d, sfx), Some (pfx', DECREASES d', sfx') ->
          Errors.log_issue rng Warning_DeprecatedGeneric [
              text "This definitions has multiple decreases clauses.";
              text "The decreases clause on the declaration is ignored, please remove it."
          ];
          move_decreases d (pfx@sfx) (pfx'@sfx')
        | Some (pfx, DECREASES d, sfx), None ->
          move_decreases d (pfx@sfx) (U.comp_flags c')
        | _ -> failwith "Impossible"
  in
  let extract_annot_from_body (lbtyp_opt:option typ)
    : ML (typ
    & term
    & bool)
    = let rec aux_lbdef e
        : ML (typ & term & bool)
        = let e = SS.compress e in
          match e.n with
          | Tm_meta {tm=e';meta=m} ->
            let t, e', recheck = aux_lbdef e' in
            t, S.mk (Tm_meta {tm=e'; meta=m}) e.pos, recheck

          | Tm_ascribed {tm=e'; asc=(Inr c, tac_opt, use_eq); eff_opt=lopt} ->
            if U.is_total_comp c
            then let t, lbtyp, recheck = reconcile_let_rec_ascription_and_body_type (U.comp_result c) lbtyp_opt None in
                 let e = S.mk (Tm_ascribed {tm=e';
                                            asc=(Inr (S.mk_Total t), tac_opt, use_eq);
                                            eff_opt=lopt}) e.pos in
                 lbtyp, e, recheck
            else raise_error rng Errors.Fatal_UnexpectedComputationTypeForLetRec [
                     text "Expected a 'let rec' to be annotated with a value type";
                     text "Got a computation type" ^/^ pp c ^/^ text "instead";
                   ]

          | Tm_ascribed {tm=e'; asc=(Inl t, tac_opt, use_eq); eff_opt=lopt} ->
            let t, lbtyp, recheck = reconcile_let_rec_ascription_and_body_type t lbtyp_opt None in
            let e = S.mk (Tm_ascribed {tm=e'; asc=(Inl t, tac_opt, use_eq); eff_opt=lopt}) e.pos in
            lbtyp, e, recheck

          | Tm_abs _ ->
            let bs, body, rcopt = U.abs_formals_maybe_unascribe_body false e in
            let mk_comp t =
              S.mk_Total t
            in
            let mk_arrow c = U.arrow bs c in
            let rec aux_abs_body body : ML _ =
              let body = SS.compress body in
              match body.n with
              | Tm_meta {tm=body; meta=m} ->
                let t, body', recheck = aux_abs_body body in
                let body = S.mk (Tm_meta {tm=body'; meta=m}) body.pos in
                t, body, recheck

              | Tm_ascribed {asc=(Inl t, _, use_eq)} -> //no decreases clause here
                //
                //AR: In this case, the type in the ascription is moving to lbtyp
                //    if use_eq is true, then we are in trouble
                //    since we don't yet support equality in lbtyp
                //
                if use_eq
                then raise_error t Errors.Fatal_NotSupported [
                         text "Equality ascription in this case" ^/^ parens (pp t) ^/^ text "is not yet supported.";
                         text "Please use subtyping instead";
                       ];
                begin
                match lbtyp_opt with
                | Some lbtyp ->
                  lbtyp, body, false

                | None ->
                  let t = mk_arrow (mk_comp t) in
                  t, body, true
                end

              | Tm_ascribed {tm=body'; asc=(Inr c, tac_opt, use_eq); eff_opt=lopt} ->
                let tarr = mk_arrow c in
                let n_bs = List.length bs in
                let tarr, lbtyp, recheck =
                  reconcile_let_rec_ascription_and_body_type tarr lbtyp_opt (Some n_bs) in
                let bs', c = N.get_n_binders_no_unrefine env n_bs tarr in
                if List.length bs' <> n_bs
                then failwith "Impossible"
                else let subst = U.rename_binders bs' bs in
                     let c = SS.subst_comp subst c in
                     let body = S.mk (Tm_ascribed {tm=body';
                                                      asc=(Inr c, tac_opt, use_eq);
                                                      eff_opt=lopt}) body.pos in
                     lbtyp, body, recheck

              | _ ->
                match lbtyp_opt with
                | Some lbtyp ->
                  lbtyp, body, false

                | None ->
                  let tarr = mk_arrow (mk_comp S.tun) in
                  tarr, body, true
            in
            let lbtyp, body, recheck = aux_abs_body body in
            lbtyp, U.abs bs body rcopt, recheck
            
          | _ ->
            raise_error e Errors.Fatal_UnexpectedComputationTypeForLetRec [
                text "The definition of a 'let rec' must be a function literal";
                text "Got" ^/^ pp e ^/^ text "instead";
            ]
      in
      aux_lbdef e
    in
    match t.n with
    | Tm_unknown ->
      let lbtyp, e, _ = extract_annot_from_body None in
      univ_vars, lbtyp, e, true

    | _ ->
      let _, c = U.arrow_formals_comp t in
      if not (U.comp_effect_name c |> Env.lookup_effect_quals env |> List.contains TotalEffect)
      then //no termination check anyway, so don't bother rearranging decreases clauses
           univ_vars, t, e, false
      else
        let lbtyp, e, check_lbtyp = extract_annot_from_body (Some t) in
        univ_vars, lbtyp, e, check_lbtyp

(************************************************************************)
(* Utilities on patterns  *)
(************************************************************************)

//let decorate_pattern env p exp =
//    let qq = p in
//    let rec aux p e : pat  =
//        let pkg q = withinfo q p.p in
//        let e = U.unmeta e in
//        match p.v, e.n with
//            | _, Tm_uinst(e, _) -> aux p e

//            | Pat_constant _, _ ->
//              pkg p.v

//            | Pat_var x, Tm_name y ->
//              if not (bv_eq x y)
//              then failwith (Format.fmt2 "Expected pattern variable %s; got %s" (show x) (show y));
//              if !dbg_Pat
//              then Format.print2 "Pattern variable %s introduced at type %s\n" (show x) (Normalize.term_to_string env y.sort);
//              let s = Normalize.normalize [Env.Beta] env y.sort in
//              let x = {x with sort=s} in
//              pkg (Pat_var x)

//            | Pat_wild x, Tm_name y ->
//              if bv_eq x y |> not
//              then failwith (Format.fmt2 "Expected pattern variable %s; got %s" (show x) (show y));
//              let s = Normalize.normalize [Env.Beta] env y.sort in
//              let x = {x with sort=s} in
//              pkg (Pat_wild x)

//            | Pat_dot_term(x, _), _ ->
//              pkg (Pat_dot_term(x, e))

//            | Pat_cons(fv, []), Tm_fvar fv' ->
//              if not (Syntax.fv_eq fv fv')
//              then failwith (Format.fmt2 "Expected pattern constructor %s; got %s" (string_of_lid fv.fv_name) (string_of_lid fv'.fv_name));
//              pkg (Pat_cons(fv', []))

//            | Pat_cons(fv, argpats), Tm_app({n=Tm_fvar(fv')}, args)
//            | Pat_cons(fv, argpats), Tm_app({n=Tm_uinst({n=Tm_fvar(fv')}, _)}, args) ->

//              if fv_eq fv fv' |> not
//              then failwith (Format.fmt2 "Expected pattern constructor %s; got %s" (string_of_lid fv.fv_name) (string_of_lid fv'.fv_name));

//              let fv = fv' in
//              let rec match_args matched_pats args argpats = match args, argpats with
//                | [], [] -> pkg (Pat_cons(fv, List.rev matched_pats))
//                | arg::args, (argpat, _)::argpats ->
//                  begin match arg, argpat.v with
//                        | (e, BQ_Implicit), Pat_dot_term _ ->
//                          let x = Syntax.new_bv (Some p.p) S.tun in
//                          let q = withinfo (Pat_dot_term(x, e)) p.p in
//                          match_args ((q, true)::matched_pats) args argpats

//                        | (e, imp), _ ->
//                          let pat = aux argpat e, S.is_implicit imp in
//                          match_args (pat::matched_pats) args argpats
//                 end

//                | _ -> failwith (Format.fmt2 "Unexpected number of pattern arguments: \n\t%s\n\t%s\n" (show p) (show e)) in

//              match_args [] args argpats

//           | _ ->
//            failwith (Format.fmt3
//                            "(%s) Impossible: pattern to decorate is %s; expression is %s\n"
//                            (Range.string_of_range qq.p)
//                            (show qq)
//                            (show exp))
//    in
//    aux p exp

 let rec decorated_pattern_as_term (pat:pat) : ML (list bv & term) =
    let mk f : ML term = mk f pat.p in

    let pat_as_arg (p, i) =
        let vars, te = decorated_pattern_as_term p in
        vars, (te, S.as_aqual_implicit i)
    in
    match pat.v with
    | Pat_constant c ->
        [], mk (Tm_constant c)

    | Pat_var x  ->
        [x], mk (Tm_name x)

    | Pat_cons(fv, us_opt, pats) ->
        let vars, args = pats |> List.map pat_as_arg |> List.unzip in
        let vars = List.flatten vars in
        let head = Syntax.fv_to_tm fv in
        let head = 
          match us_opt with
          | None -> head
          | Some us -> S.mk_Tm_uinst head us
        in
        vars,  S.mk_Tm_app head args pat.p

    | Pat_dot_term eopt ->
        (match eopt with
         | None -> failwith "TcUtil::decorated_pattern_as_term: dot pattern not resolved"
         | Some e -> [], e)


(*********************************************************************************************)
(* Utils related to monadic computations *)
(*********************************************************************************************)

let mk_comp_l mname result flags : ML _ =
  mk_Comp ({ effect_name=mname;
             result_typ=result;
             flags=flags;
             source_effect_name=mname})

let mk_comp md : ML _ = mk_comp_l md.mname

let label = VCUtil.label

let label_opt env (reason:option (unit -> ML (list Pprint.document))) r f : ML _ = match reason with
    | None -> f
    | Some reason ->
        if not <| Env.should_verify env
        then f
        else label (reason()) r f

let label_guard r reason (g:guard_t) : ML _ = match g.guard_f with
    | Trivial -> g
    | NonTrivial f -> {g with guard_f=NonTrivial (label reason r f)}

(* Lifting a computation to a larger effect is just a rename: specifications
   are effect-independent in the simplified system. *)
let lift_comp env (c:comp_typ) (m:lident) : ML (comp & guard_t) =
  //an erasable computation may only be lifted to a non-erasable effect
  //if its result type is non-informative
  if Env.is_erasable_effect env c.effect_name
  && not (Env.is_erasable_effect env m)
  && not (N.non_info_norm env c.result_typ)
  then raise_error env Errors.Error_TypeError [
         text "Cannot lift erasable expression from" ^/^ pp c.effect_name
           ^/^ text "~>" ^/^ pp m ^/^ text "since its type" ^/^ pp c.result_typ
           ^/^ text "is informative"
       ];
  (* [source_effect_name] describes how the computation was *written*; once the
     effect label changes it no longer does. *)
  S.mk_Comp ({ c with effect_name = m; flags = [];
                      source_effect_name =
                        if lid_equals c.effect_name m then c.source_effect_name else m }),
  Env.trivial_guard

let join_effects env l1 l2 : ML _ =
  match Env.join_opt env l1 l2 with
  | Some m -> m
  | None ->
    raise_error env Errors.Fatal_EffectsCannotBeComposed [
        text "Effects" ^/^ pp l1 ^/^ text "and" ^/^ pp l2 ^/^ text "cannot be composed"
    ]

let join_comp env c1 c2 : ML _ =
  if U.is_total_comp c1
  && U.is_total_comp c2
  then C.primitive_pure_lid
  else join_effects env (U.comp_effect_name c1) (U.comp_effect_name c2)

// GM, 2023/01/30: This is here to make c2 well-scoped in lift_comps_sep_guards
// below. Is it needed to push a null_binder, as below, when b is None? Not for
// scoping, at least.
let maybe_push (env : Env.env) (b : option bv) : ML Env.env =
  match b with
  | None -> env
  | Some bv -> Env.push_bv env bv

(*
 * This functions returns the two lifted computations,
 *   and guards for each of them
 *
 * The separate guards are important when it is called from the pattern matching code (bind_cases)
 *   where the two guards are weakened using different branch conditions
 *)
let lift_comps_sep_guards env c1 c2 (b:option bv) (for_bind:bool)
: ML (lident & comp & comp & guard_t & guard_t) =
  let c1 = U.comp_to_comp_typ c1 in
  let env2 = maybe_push env b in
  let c2 = U.comp_to_comp_typ c2 in
  match Env.join_opt env c1.effect_name c2.effect_name with
  | Some m ->
    let c1, g1 = lift_comp env c1 m in
    let c2, g2 = lift_comp env2 c2 m in
    m, c1, c2, g1, g2
  | None ->
    raise_error env Errors.Fatal_EffectsCannotBeComposed [
      text "Effects" ^/^ pp c1.effect_name ^/^ text "and" ^/^ pp c2.effect_name ^/^ text "cannot be composed"
    ]

let lift_comps env c1 c2 (b:option bv) (for_bind:bool)
  : ML (lident & comp & comp & guard_t) =
  let l, c1, c2, g1, g2 = lift_comps_sep_guards
    env
    c1
    c2
    b
    for_bind in
  l, c1, c2, Env.conj_guard g1 g2

(* A computation type carries no logical content any more, so there is nothing
   to quantify: only the flags, which describe *this* occurrence, have to be
   dropped. *)
let drop_comp_flags env bvs (c:comp) : ML _ =
    def_check_scoped c.pos "drop_comp_flags" (Env.push_bvs env bvs) c;
    match c.n with
    | Comp ct ->
      S.mk_Comp ({ ct with flags = [] })

let close_comp_and_guard env bvs (c:comp) (g:guard_t) : ML (comp & guard_t) =
  let bs = bvs |> List.map S.mk_binder in
  drop_comp_flags env bvs c,
  g |> Env.close_guard env bs |> close_guard_implicits env false bs

let close_layered_comp_with_combinator env bvs c g : ML _ = close_comp_and_guard env bvs c g

(*
 * Closing of computations via substitution
 *)
let close_layered_comp_with_substitutions env bvs tms (c:comp) (g:guard_t) : ML (comp & guard_t) =
  let bs = bvs |> List.map S.mk_binder in
  let substs = List.map2 (fun bv tm ->
    NT (bv, tm)
  ) bvs tms in
  SS.subst_comp substs c,
  g |> Env.close_guard env bs |> close_guard_implicits env false bs

(* See [VCUtil]. *)
let is_stuck_match = VCUtil.is_stuck_match
let should_return = VCUtil.should_return

(*
 * Sequential composition in the simplified effect system.
 *
 * A computation type is now nothing but an effect label and a result type, so
 * sequencing is just the join of the two labels.  The logical content that used
 * to be composed here lives elsewhere:
 *
 *  - [c1]'s postcondition is a refinement on [ct1.result_typ], hence in scope as
 *    a hypothesis for [c2] through the binder [x];
 *  - [c2]'s obligations live in a [guard_t], which the caller ([bind]) closes
 *    over [x] and weakens with [x == e1].
 *)
let mk_bind env
  (c1:comp)
  (b:option bv)
  (c2:comp)
  (r1:Range.t) : ML (comp & guard_t) =

  let env2 = maybe_push env b in
  def_check_scoped r1 "mk_bind.in.c1" env c1;
  def_check_scoped r1 "mk_bind.in.c2" env2 c2;
  let m, _c1, c2, g_lift = lift_comps env c1 c2 b true in
  let ct2 = U.comp_to_comp_typ c2 in
  let res = S.mk_Comp ({ effect_name = m; result_typ = ct2.result_typ; flags = [];
                         source_effect_name =
                           U.combine_source_effect_name m
                             (U.comp_source_effect_name c1)
                             (U.comp_source_effect_name c2) }) in
  (* [res] takes its result type from [c2], so it is scoped in [env2]: it may
     still mention [b].  Getting [b] out of it is the caller's job -- see
     [composite_result_typ]. *)
  def_check_scoped r1 "mk_bind.out" env2 res;
  res, g_lift

(* [strengthen_comp env r c f] asserts [f] before running [c].  A computation
   type carries no specification, so the assertion becomes an obligation on the
   returned guard; [label_opt] attaches [reason] so the eventual error message
   points here. *)
let formula_as_labeled_guard env (reason:option (unit -> ML (list Pprint.document))) (f:formula) : ML guard_t =
    if env.admit || U.is_t_true f
    then Env.trivial_guard
    else
      let r = Env.get_range env in
      Env.guard_of_guard_formula (NonTrivial (label_opt env reason r f))

(*
 * Return a value in eff_lid.  There is no specification to record the returned
 * value in: [bind] relates a let-bound variable to its definition itself (see
 * the [x_eq_e] equation there), and everything else about the result is carried
 * by its type.
 *)
let return_value env eff_lid t v : ML (comp & guard_t) =
  S.mk_Comp ({ effect_name = eff_lid; result_typ = t; flags = [];
               source_effect_name = eff_lid }),
  Env.trivial_guard

(* [weaken_comp env c f] used to assume [f] before running [c].  A computation
   type carries no specification any more, so there is nothing to weaken: the
   hypothesis belongs on whatever *guard* carries [c]'s obligations, and it is
   the caller's job to put it there with [TcComm.weaken_guard_formula]. *)
let weaken_comp env (c:comp) (formula:term) : ML (comp & guard_t) =
  c, Env.trivial_guard

let simplify_and_label_guard
      (reason:option (unit -> ML (list Pprint.document)))
      env (g0:guard_t)
: ML guard_t 
= if Env.is_trivial_guard_formula g0
  then g0
  else if env.admit || Options.admit_smt_queries ()
  then {g0 with guard_f=Trivial}
  else (
      let g0 = Rel.simplify_guard env g0 in
      match guard_form g0 with
      | Trivial -> g0
      | NonTrivial f ->
        {g0 with guard_f=NonTrivial (label_opt env reason (Env.get_range env) f)}
  )


(*
 * This is used in bind, when c1 is a Tot (x:unit{phi})
 * In such cases, e1 is inlined in c2, but we still want to capture inhabitance of phi
 *
 * For wp-effects, we do forall (x:unit{phi}). c2
 * For layered effects, we do: weaken_comp (phi[x/()]) c2
 *
 * We should make wp-effects also same as the layered effects
 *)
(* Returns the computation with [x] substituted away, the hypothesis captured
   from [x]'s type ([True] when there is none), and whether [c] is now closed
   over [x].  The hypothesis is for the caller to add to whatever guard carries
   [c]'s obligations. *)
let is_unit_like = VCUtil.is_unit_like

(* How a binder's type relates to [unit].  A binder at a [unit]-shaped type has
   [()] as its only possible value, so it can be substituted away rather than
   quantified over -- but a refinement of [unit] still says something, and that
   something has to be recovered before the binder disappears.

   Every consumer of this classification used to inline its own copy; they are
   now all phrased against [unit_shape_of]. *)
type unit_shape =
  | Not_unit
  | Bare_unit
  (* [_:unit{phi}], with [()] already substituted for the refinement's own
     binder, so [phi] is closed and can be assumed as it stands. *)
  | Refined_unit of term

let unit_shape_of (env:env) (t:term) : ML unit_shape =
  let is_unit_fv (t:term) =
    match (SS.compress t).n with
    | Tm_fvar fv -> S.fv_eq_lid fv C.unit_lid
    | _ -> false
  in
  let t = N.normalize_refinement N.whnf_steps env t in
  match t.n with
  | Tm_refine {b; phi} when is_unit_fv b.sort ->
    let b, phi = SS.open_term_bv b phi in
    Refined_unit (SS.subst [NT (b, S.unit_const)] phi)
  | _ -> if is_unit_fv t then Bare_unit else Not_unit

let maybe_capture_unit_refinement (env:env) (t:term) (x:bv) (c:comp)
: ML (comp & term & bool)
= match unit_shape_of env t with
  | Refined_unit phi ->
    (* [x : unit{phi}], so its only possible value is [()].  Substituting it
       away is what actually *closes* [c] over [x]; the caller relies on the
       [true] below to skip the universal closure.  [phi] would be lost with
       it, so hand it back to be assumed. *)
    SS.subst_comp [NT (x, S.unit_const)] c, phi, true
  | Bare_unit ->
    (* Likewise for an unrefined [unit] binder: [()] is its only value, so the
       binder carries no information and need not be quantified over. *)
    SS.subst_comp [NT (x, S.unit_const)] c, U.t_true, true
  | Not_unit -> c, U.t_true, false

(* The equation relating a let-bound variable to its definition, for the guard
   that carries the continuation's obligations.  [t] is passed explicitly
   because the callers do not agree on whether it is [x.sort] or [c1]'s result
   type; the two coincide, but only [close_with_type_of_x] makes it so. *)
let mk_binder_eqn (env:env) (t:typ) (x:bv) (e:term) : ML term =
  if is_unit_like t then U.t_true
  else U.mk_eq2 (env.universe_of env t) t e (bv_to_name x)

(* ---------------------------------------------------------------------------
   The result type of a bind.

   [bind] eliminates a binder [x] that stands for [e1]'s value.  Two things have
   to happen to it, and they are easy to confuse because they look alike:

     - [x] must disappear from the composite's *result type*, which is read in a
       context where [x] is not bound.  That is what this section does, by
       substituting [e1] when it may legally appear in a type, and by
       existentially closing [x] otherwise.

     - [x] is deliberately *kept* in the composite's *guard*, where it is related
       to [e1] by an equation [x == e1] under a [forall x].  That is what
       [simplify_bind] and [bind_general] do below, and it is what keeps
       verification conditions small (see issue #3800).

   The two are complementary, not alternatives: types are closed by
   substitution, formulas by quantification.
   --------------------------------------------------------------------------- *)

(* Should [e1] be substituted for [x] in [c2]'s result type?  Only if [x] is
   actually there, and only if [e1] is a term that may appear in a type at all:
   an effectful computation need not produce the same value twice, and a term
   mentioning a [let rec]-bound name would not survive the [let rec].  When the
   substitution is refused, [eliminate_binder_from_typ] closes [x]
   existentially instead, which for [_ == x] yields [exists x. _ == x] and so
   simplifies away -- the fact is dropped, but no unusable name was ever put in
   a type to have to drop it later. *)
let bind_result_subst (env:Env.env) (e1opt:option term) (lc1:comp) (b:option bv) (lc2:comp)
: ML (list subst_elt)
= match b, e1opt with
  | Some x, Some e1 when mem x (Free.names (U.comp_result lc2))
                      && U.is_pure_or_ghost_comp lc1
                      && not (Env.mentions_rec_name env e1) -> [NT (x, e1)]
  | _ -> []

(* [check_no_escape] normalizes with the same steps [TcTerm] uses to
   expose the head of a type. *)
let norm_escape env t : ML term =
  N.normalize [Env.Beta; Env.Eager_unfolding; Env.NoFullNorm; Env.Exclude Env.Zeta] env t

let check_no_escape (cause : escape_cause)
    (env : Env.env)
    (fvs:list bv)
    (kt : term)
: ML (term & guard_t)
=
  Errors.with_ctx "While checking for escaped variables" (fun () ->
    let fail (x:bv) =
      let open FStarC.Pprint in
      let msg =
        match cause with
        | Escapes_application head -> [
            text "Bound variable" ^/^ fquotes (pp x)
              ^/^ text "escapes because of impure applications in the type of"
              ^/^ fquotes (N.term_to_doc env head);
            text "Add explicit let-bindings to avoid this";
          ]
        | _ -> [
           text "Bound variable" ^/^ fquotes (pp x)
             ^/^ text "would escape in the type of this letbinding";
           text "Add a type annotation that does not mention it";
        ]
      in
      raise_error env Errors.Fatal_EscapedBoundVar msg
    in
    match fvs with
    | [] -> kt, mzero
    | _ ->
    let rec aux try_norm t : ML _ =
      let t = if try_norm then norm_escape env t else t in
      let fvs' = Free.names t in
      match List.tryFind (fun x -> mem x fvs') fvs with
      | None -> t, mzero
      | Some x ->
        (* some variable x seems to escape, try normalizing if we haven't *)
        if not try_norm
        then aux true (norm_escape env t)
        else
          (* A postcondition is a refinement of the result type now, so a
             result type routinely mentions the binders of its arrow (e.g.
             [assume_result_eq_pure_term_in_m] states [_ == f x y]).  That is
             fine for the arrow itself, but at an application whose arguments
             had to be let-bound the binders go out of scope.  Weakening the
             type is always sound -- we simply claim less about the result --
             and is far better than failing.  Whatever cannot be salvaged is
             discarded conjunct by conjunct: [normalize_refinement] flattens
             nested refinements into a single conjunction, so discarding the
             whole refinement would also throw away the user's own
             annotation. *)
          (* The escaping variables of [t], in scope order.  [fvs] is
             accumulated innermost-first, so it has to be reversed for the
             binders of a quantifier to be well-scoped: a later binder's sort
             may mention an earlier one. *)
          let escaping_vars (t:term) : ML (list bv) =
            let ns = Free.names t in
            fvs |> List.rev |> List.filter (fun x -> mem x ns)
          in
          let escapes t = Cons? (escaping_vars t) in
          let rec conjuncts (phi:term) : ML (list term) =
            let hd, args = U.head_and_args_full phi in
            match (U.un_uinst hd).n, args with
            | Tm_fvar fv, [(a, _); (b, _)] when S.fv_eq_lid fv C.and_lid ->
              conjuncts a @ conjuncts b
            | _ -> [phi]
          in
          (* Rather than drop what mentions a variable going out of scope,
             quantify that variable existentially.  The variable itself
             witnesses the existential, so this is still a weakening, but the
             fact gets a chance to survive: simplifying applies the one-point
             rule, which eliminates the quantifier when the formula pins the
             variable down.  So [_ == x] with [x : nat] is not lost but
             recovered as [_ >= 0], and [_ == f x /\ x == 3] as [_ == f 3].

             The whole formula is closed at once, not one conjunct at a time:
             with [y] going out of scope, [x == y /\ y == z] is recovered as
             [x == z], which quantifying the conjuncts separately would reduce
             to nothing.

             The binders' sorts are normalized because the one-point rule
             restates the eliminated binder's typing hypothesis, which it
             cannot see through a type abbreviation -- that is what turns
             [x : nat] into [_ >= 0].  Closing is iterated because a sort may
             itself mention an escaping variable, which then has to be bound
             further out. *)
          let close_escaping (phi:term) : ML term =
            match escaping_vars phi with
            | [] -> phi
            | _ ->
              (* The sorts may mention the variables going out of scope. *)
              let env_fvs = Env.push_bvs env (List.rev fvs) in
              (* The quantifier is instantiated at the universe of its binder,
                 as TcTerm would have it: this formula is not checked again. *)
              let close_exists (x:bv) (phi:term) : ML term =
                let x = { x with sort = N.normalize_refinement N.whnf_steps env x.sort } in
                U.mk_exists (env_fvs.universe_of env_fvs x.sort) x phi
              in
              let rec close (fuel:nat) (phi:term) : ML term =
                match escaping_vars phi with
                | [] -> phi
                | xs ->
                  if fuel = 0 then phi
                  else close (fuel - 1) (List.fold_right close_exists xs phi)
              in
              N.normalize [Env.Beta; Env.Simplify; Env.Primops] env
                          (close (List.length fvs) phi)
          in
          let rec weaken (t:term) : ML term =
            let t0 = N.normalize_refinement N.whnf_steps env t in
            match t0.n with
            | Tm_refine {b=x; phi} when escapes phi ->
              let sort = weaken x.sort in
              let y, phi = SS.open_term_bv x phi in
              let cs = conjuncts (close_escaping phi) in
              (* Closing does not always reach every variable -- the fuel above
                 is a bound, not a guarantee -- so drop whatever is still free. *)
              let cs = cs |> List.filter (fun c -> not (U.is_t_true c) && not (escapes c)) in
              if Nil? cs then sort
              else U.refine {y with sort} (U.mk_conj_l cs)
            | _ -> t
          in
          let tw = weaken t in
          if None? (List.tryFind (fun x -> mem x (Free.names tw)) fvs)
          then tw, mzero
          else
          (* if it still appears, try using the unifier to equate 't' to a uvar
          created in the "short" env, which cannot mention any of the fvs. If any exception
          is raised, we just report that 'x' escapes. Since we're calling try_teq with
          SMT disabled it should not log an error. *)
          try
            let env_extended = Env.push_bvs env fvs in
            let s, _, g0 = new_implicit_var "no escape" (Env.get_range env) env (fst <| U.type_u()) false in
            match Rel.try_teq false env_extended t s with
            | Some g ->
              let g = Rel.solve_deferred_constraints env_extended (g ++ g0) in
              s, g
            | _ -> fail x
          with
            | _ -> fail x
    in
    aux false kt
  )

(* Get [x] out of a type when it cannot be substituted away.  The fact that [x]
   records is still worth keeping -- it is what relates the result to the
   computation that produced it -- so bind [x] existentially, which is exactly
   what a postcondition of the composite says.  The result never mentions [x]:
   if no sound weakening can eliminate it, this raises rather than return a
   type that is ill-scoped at the point it is about to be used. *)
let eliminate_binder_from_typ (env:Env.env) (x:bv) (e1opt:option term) (lc1:comp) (t:typ)
: ML (typ & guard_t)
= if not (mem x (Free.names t)) then t, mzero
  else
  (* Only normalize when [t] is not already a refinement: [normalize_refinement]
     also whnf's the *base* type, which delta-unfolds type abbreviations (e.g.
     [tac unit] into [ref proofstate -> ML unit]).  The unfolded head cannot be
     re-folded later, and unification against a flex application [?m ?a] then
     has no first-order solution. *)
  let tn =
    match (SS.compress t).n with
    (* Flatten, so that a refinement nested in the *sort* of the outer one
       (which is how successive binds stack their facts) is merged into a
       single [z:base{...}]: the existential below can only be introduced
       when [x] does not occur in [z]'s sort. *)
    | Tm_refine _ -> U.flatten_refinement (SS.compress t)
    | _ -> N.normalize_refinement N.whnf_steps (Env.push_bv env x) t
  in
  match tn.n with
  | Tm_refine {b=z; phi} when not (mem x (Free.names z.sort)) ->
    let z, phi = SS.open_term_bv z phi in
    let u_x = env.universe_of env x.sort in
    U.refine z (U.mk_exists_unrefined u_x x phi), mzero
  | _ ->
    (* [x] occurs in the type itself, not only in a refinement of it, so
       there is nothing to existentially close. *)
    match e1opt with
    | Some e1 when U.is_pure_or_ghost_comp lc1
                && not (Env.mentions_rec_name env e1) ->
      (* Substitution is exact for a pure or ghost [e1], and is what
         [bind_result_subst] would already have done had [x] been reachable
         without normalizing. *)
      SS.subst [NT (x, e1)] t, mzero
    | _ ->
      (* [e1] is effectful (or absent), so it must not be put in a type: it may
         diverge, and two occurrences need not produce the same value.  This is
         the one place that could be tempted to substitute it anyway, and doing
         so would silently manufacture a type mentioning an impure application.
         [check_no_escape] is the authority on getting a variable out of a type,
         so defer to it: it normalizes first, seeing through [squash] and other
         abbreviations that [U.unrefine] cannot, closes what it can
         existentially, drops the rest conjunct by conjunct, and reports an
         error if [x] is irreducibly in the type proper.  Whatever it returns
         does not mention [x]. *)
      check_no_escape Escapes_let env [x] t

(* The result type of the composite.

   This is the *sole* authority on a bind's result type.  [simplify_bind] and
   [bind_general] below build a comp from [c2]: they may leave [x] free in its
   result type, or substitute [()] for it.  [bind] therefore always overwrites
   what they produce with what this returns. *)
let composite_result_typ
      (env:Env.env) (e1opt:option term) (lc1:comp) (b:option bv) (lc2:comp)
: ML (typ & guard_t)
= let subst_x = bind_result_subst env e1opt lc1 b lc2 in
  (* [g_esc] is [mzero] except on [eliminate_binder_from_typ]'s last resort,
     where [check_no_escape] may equate the type to a fresh uvar. *)
  let res_typ, g_esc =
    let t = SS.subst subst_x (U.comp_result lc2) in
    match b with
    | Some x when Nil? subst_x -> eliminate_binder_from_typ env x e1opt lc1 t
    | _ -> t, mzero
  in
  (* The composite's type is outside [x]'s scope; so must its
     metavariables be (see [Rel.restrict_escaping_uvars]). *)
  let g_restrict =
    match b with
    | Some x -> Rel.restrict_escaping_uvars env [x] res_typ
    | None -> mzero
  in
  res_typ, g_esc ++ g_restrict


(* Everything a bind's comp-and-guard construction works from, after the
   ghost-to-pure downgrade.  Bundled because [simplify_bind] and [bind_general]
   each need all of it, and because they must agree on it exactly. *)
type bind_input = {
  bi_env   : Env.env;
  bi_range : Range.t;
  bi_is_let: bool;      // an explicit source [let], as opposed to an intermediate value
  bi_e1    : option term;
  bi_c1    : comp;
  bi_g1    : guard_t;
  bi_x     : option bv; // the binder standing for [c1]'s result
  bi_c2    : comp;
  bi_g2    : guard_t;
}

let bind_debug (f: unit -> ML unit) : ML unit =
  if Debug.extreme () || !dbg_bind then f ()

(*
 * AR: we need to be careful about handling g_c2 since it may have x free
 *     whereever we return/add this, we have to either close it or substitute it
 *)
let bind_trivial_guard (bi:bind_input) : ML guard_t =
  Env.conj_guard bi.bi_g1 (
    match bi.bi_x with
    | Some x ->
      let b = S.mk_binder x in
      if S.is_null_binder b then bi.bi_g2
      else Env.close_guard bi.bi_env [b] bi.bi_g2
    | None -> bi.bi_g2)

(* The binder [bind] was handed may carry a coarser sort than the computation it
   stands for.  Everything that closes over it must agree on this retyping. *)
let binder_for_result (c1:comp) (x:bv) : bv = { x with sort = U.comp_result c1 }

(* Eliminate [x] from [c] and [g].  When [x : unit{phi}] its only value is [()],
   so it is substituted away and [phi] assumed instead; quantifying over it as
   well would add a binder saying exactly what [phi] already does, once per
   statement in a sequence.  Otherwise [x] is universally quantified in [g].
   Reports which of the two happened; [x] is expected to be retyped already. *)
let close_over_unit_binder (env:Env.env) (x:bv) (c:comp) (g:guard_t)
: ML (comp & guard_t & bool)
= let c, phi, closed = maybe_capture_unit_refinement env x.sort x c in
  let g = TcComm.weaken_guard_formula g phi in
  if closed
  then c, Env.map_guard g (SS.subst [NT (x, S.unit_const)]), true
  else c, Env.close_guard env [S.mk_binder x] g, false

(* [c]'s obligations live in [g2]; whatever [c1]'s result type says has to be
   assumed there, since a computation type no longer has a postcondition to
   carry it.  When [x] survives as a quantified binder the comp is closed over
   it too. *)
let close_with_type_of_x (env:Env.env) (c1:comp) (x:bv) (c:comp) (g2:guard_t)
: ML (comp & guard_t)
= let x = binder_for_result c1 x in
  let c, g2, closed = close_over_unit_binder env x c g2 in
  if closed then c, g2 else drop_comp_flags env [x] c, g2


(* A let-bound variable is kept opaque in the verification condition: [phi[e/x]]
   becomes [forall x. x == e ==> phi], which the SMT encoding emits as a
   [declare-fun]/[assert] pair.  Substituting instead would make VCs blow up
   exponentially (see issue #3800), so it only happens for non-let bindings
   (intermediate values) and for [let unfold]. *)
(* How much of a bind can be discharged here, rather than by [mk_bind]?
   [Inl (c, g, why)] is the answer; [Inr why] declines, and [bind_general]
   takes over.  The result type of [c] is not to be trusted -- see
   [composite_result_typ], which is the sole authority on it. *)
let simplify_bind (bi:bind_input) : ML (either (comp & guard_t & string) string) =
  let env = bi.bi_env in
  let is_let_binding = bi.bi_is_let in
  let e1opt = bi.bi_e1 in
  let c1 = bi.bi_c1 in
  let g_c1 = bi.bi_g1 in
  let b = bi.bi_x in
  let c2 = bi.bi_c2 in
  let g_c2 = bi.bi_g2 in
  let trivial_guard = bind_trivial_guard bi in
  (* The last resort of the simplifier: an ML-to-ML bind needs no bookkeeping,
     anything else is [bind_general]'s problem. *)
  let both_ml_or_give_up () =
    if U.is_ml_comp c1 && U.is_ml_comp c2
    then Inl (c2, trivial_guard, "both ml")
    else Inr "both are not ML" in
  (* A computation type carries no specification any more, so [c2]
     mentions [x] only through its result type; the continuation's
     logical content -- and hence almost every real use of [x] -- is in
     [g_c2].  Any test for "is the binder used in the continuation?"
     has to look at both. *)
  let used_in_continuation (x:bv) : ML bool =
    mem x (Free.names_comp c2) ||
    (match g_c2.guard_f with
     | NonTrivial f -> mem x (Free.names f)
     | Trivial -> false) in
    let close_with_type_of_x (x:bv) (c:comp) (g2:guard_t) =
    close_with_type_of_x env c1 x c g2
  in
  if U.is_total_comp c1
  then
      match e1opt, b with
      | Some e, Some x when (
          not is_let_binding //non-let bindings, e.g., in applications, are inlined
        ) ->
        (* Closing with [c1]'s result type: when it is [_:t{phi}] it is useful
           to know that [t{phi}] is inhabited, even though [e] was inlined. *)
        let x' = binder_for_result c1 x in
        let c2, phi, _ =
          maybe_capture_unit_refinement env x'.sort x' (SS.subst_comp [NT (x, e)] c2)
        in
        let g2 =
          TcComm.weaken_guard_formula
            (Env.map_guard g_c2 (SS.subst [NT (x, e)]))
            phi in
        Inl (c2, Env.conj_guard g_c1 g2, "c1 Tot")
      | Some e, Some x -> (
        let default_with_eqn () =
          let g2 =
            TcComm.weaken_guard_formula g_c2 (mk_binder_eqn env x.sort x e) in
          let c2, g2 = close_with_type_of_x x c2 g2 in
          Inl (c2, Env.conj_guard g_c1 g2, "c1 Tot with eq")
        in
        if U.is_tot_or_gtot_comp c2
        && not (used_in_continuation x)
        then (
          //x is not free in c2; but if it is a unit refinement, the
          //binder may legitimately be unused in the continuation,
          //with only its type relevant---so close with unit refinement
          //See, e.g., Unit1.Basic.bind_test2
          //Note, closing with the type of x unconditionally causes
          //other examples to blow up, e.g., in Registers.List.fst in native_tactics
          //closing with the type of every let binding even with a tot continuation
          //moves the continuation out of Tot to pure, and then
          //we fall into the default case with equations.
          //So, this is trying to strike a balance:
          //Compact VCs for let bound Tot terms with Tot/GTot continuations
          //remaining in Tot/GTot;
          //Except if the let-bound terms binds a unit refinement,
          //then we close with the unit refinement, so that the
          //the refinement is captured.
          let c2, g2, _ =
            close_over_unit_binder env (binder_for_result c1 x) c2 g_c2 in
          Inl (c2, Env.conj_guard g_c1 g2,  "both Tot/GTot")
        )
        else default_with_eqn ()
      )
      | _, Some x ->
         let c2, g2 = close_with_type_of_x x c2 g_c2 in
         Inl (c2, Env.conj_guard g_c1 g2, "c1 Tot only close")
       | _, _ -> both_ml_or_give_up ()
  else if U.is_tot_or_gtot_comp c1
       && U.is_tot_or_gtot_comp c2
  then
    (* As in the [c1 Tot] cases above, [c2]'s obligations may be
       discharged knowing [x == e1] and whatever [c1]'s result type
       says: a computation type has no postcondition to carry either
       of those any more. *)
    (match b, e1opt with
     | Some x, Some e when not (S.is_null_binder (S.mk_binder x)) ->
       let g_c2 =
         TcComm.weaken_guard_formula g_c2
           (mk_binder_eqn env (U.comp_result c1) x e) in
       let c2, g2 = close_with_type_of_x x c2 g_c2 in
       Inl (S.mk_GTotal (U.comp_result c2), Env.conj_guard g_c1 g2, "both GTot")
     | Some x, None when not (S.is_null_binder (S.mk_binder x)) ->
       let c2, g2 = close_with_type_of_x x c2 g_c2 in
       Inl (S.mk_GTotal (U.comp_result c2), Env.conj_guard g_c1 g2, "both GTot")
     | _ ->
       Inl (S.mk_GTotal (U.comp_result c2), trivial_guard, "both GTot"))
  else both_ml_or_give_up ()

(* The general case: build the bind with [mk_bind], keeping [x] opaque in the
   guard and relating it to [e1] by an equation under a [forall x]. *)
let bind_general (bi:bind_input) : ML (comp & guard_t) =
  let env = bi.bi_env in
  let is_let_binding = bi.bi_is_let in
  let e1opt = bi.bi_e1 in
  let c1 = bi.bi_c1 in
  let g_c1 = bi.bi_g1 in
  let b = bi.bi_x in
  let c2 = bi.bi_c2 in
  let g_c2 = bi.bi_g2 in
  let r1 = bi.bi_range in
  let trivial_guard = bind_trivial_guard bi in
  let debug = bind_debug in
  let mk_bind c1 b c2 g =  (* AR: end code for inlining pure and ghost terms *)
    let c, g_bind = mk_bind env c1 b c2 r1 in
    c, Env.conj_guard g g_bind in

  (* AR: we have let the previously applied bind optimizations take effect,
      below is the code to do more inlining for pure and ghost terms *)
  let res_t1 = U.comp_result c1 in
  //c1 and c2 are bound to the input comps
  if Some? b
  && should_return env e1opt c1
  then let e1 = Option.must e1opt in
       let x = Option.must b in
       //we will inline e1 in the WP of c2
       //Aiming to build a VC of the form
       //
       //     M.bind (lift_(Pure/Ghost)_M wp1)
       //            (x == e1 ==> lift_M2_M (wp2[e1/x]))
       //
       //
       //The additional equality hypothesis may seem
       //redundant, but c1's post-condition or type may carry
       //some meaningful information Then, it's important to
       //weaken wp2 to with the equality, So that whatever
       //property is proven about the result of wp1 (i.e., x)
       //is still available in the proof of wp2 However, we
       //do one optimization:

  					//if c1 is already a return or a
  					//partial return, then it already provides this equality,
  					//so no need to add it again and instead generate
       //
       //    M.bind (lift_(Pure/Ghost)_M wp1)
       //           (lift_M2_M (wp2[e1/x]))

  				 //If the optimization does not apply,
       //then we generate the WP mentioned at the top,
       //i.e.
       //
       //    M.bind (lift_(Pure/Ghost)_M wp1)
       //           (x == e1 ==> lift_M2_M (wp2[e1/x]))

       if false
       then
            let _ = debug (fun () ->
              Format.print2 "(3) bind (case a): Substituting %s for %s\n" (N.term_to_string env e1) (show x)) in
            let c2 = SS.subst_comp [NT(x,e1)] c2 in
            let g = Env.conj_guard g_c1 (Env.map_guard g_c2 (SS.subst [NT (x, e1)])) in
            mk_bind c1 b c2 g
       else
            let _ = debug (fun () ->
              Format.print2 "(3) bind (case b): Adding equality %s = %s\n" (N.term_to_string env e1) (show x)) in
            let c2 = 
              if not is_let_binding
              then SS.subst_comp [NT(x,e1)] c2
              else c2
            in
            let x_eq_e = mk_binder_eqn env res_t1 x e1 in
            let c2, g_w = weaken_comp (Env.push_binders env [S.mk_binder x]) c2 x_eq_e in
            let g = Env.conj_guards [
              g_c1;
              Env.close_guard env [S.mk_binder x] g_w;
              Env.close_guard env [S.mk_binder x] (TcComm.weaken_guard_formula g_c2 x_eq_e) ] in
            mk_bind c1 b c2 g
      //Caution: here we keep the flags for c2 as is, these flags will be overwritten later when we do md.bind below
      //If we decide to return c2 as is (after inlining), we should reset these flags else bad things will happen
  else mk_bind c1 b c2 trivial_guard

let bind
      (r1:Range.t)
      (is_let_binding:bool)
      (env:Env.env) (e1opt:option term) (lc1_g : comp & guard_t) (binder_lc2:comp_with_binder) : ML (comp & guard_t) =
  let (lc1, g_c1) = lc1_g in
  let (b, lc2, g_c2) = binder_lc2 in
  let lc1, lc2 = N.ghost_to_pure2 env (lc1, lc2) in  //downgrade from ghost to pure, if possible
  let bi = { bi_env=env; bi_range=r1; bi_is_let=is_let_binding; bi_e1=e1opt;
             bi_c1=lc1; bi_g1=g_c1; bi_x=b; bi_c2=lc2; bi_g2=g_c2 } in
  bind_debug (fun () ->
    Format.print5 "(1) bind (is_let_binding=%s): \n\tc1=%s\n\tx=%s\n\tc2=%s\n\te1=%s\n(1. end bind)\n"
      (show is_let_binding) (show lc1)
      (match b with None -> "none" | Some x -> show x)
      (show lc2)
      (match e1opt with None -> "none" | Some e1 -> show e1));
  (* The result type is computed here and nowhere else: the comps returned below
     are derived from [lc2] and may still mention [b], which is out of scope for
     the caller. *)
  let res_typ, g_esc = composite_result_typ env e1opt lc1 b lc2 in
  let c, g =
    match simplify_bind bi with
    | Inl (c, g, reason) ->
      bind_debug (fun () ->
        Format.print2 "(2) bind: Simplified (because %s) to\n\t%s\n" reason (show c));
      c, g
    | Inr reason ->
      bind_debug (fun () ->
        Format.print1 "(2) bind: Not simplified because %s\n" reason);
      bind_general bi
  in
  U.set_result_typ c res_typ, Env.conj_guard g g_esc

let weaken_guard g1 g2 : ML _ = match g1, g2 with
    | NonTrivial f1, NonTrivial f2 ->
      let g = (U.mk_imp f1 f2) in
      NonTrivial g
    | _ -> g2


let assume_result_eq_pure_term_in_m = VCUtil.assume_result_eq_pure_term_in_m
let maybe_assume_result_eq_pure_term_in_m = VCUtil.maybe_assume_result_eq_pure_term_in_m
let maybe_assume_result_eq_pure_term = VCUtil.maybe_assume_result_eq_pure_term

let maybe_return_e2_and_bind
        (r:Range.t)
        (is_let_binding:bool)
        (env:env)
        (e1opt:option term)
        (lc1_g : comp & guard_t)
        (e2:term)
        (xlc2: comp_with_binder)
   : ML (comp & guard_t) =
   let (lc1, g_c1) = lc1_g in
   let (x, lc2, g_c2) = xlc2 in
   let env_x =
     match x with
     | None -> env
     | Some x -> Env.push_bv env x in

   let lc1, lc2 = N.ghost_to_pure2 env (lc1, lc2) in

   //AR: use c1's effect to return c2 into
   let lc2 =
        let eff1 = U.comp_effect_name lc1 in
        let eff2 = U.comp_effect_name lc2 in

        (*
         * AR: If eff1 and eff2 cannot be composed, and eff2 is PURE,
         *     we must return eff2 into eff1,
         *)
        if U.is_pure_effect eff2 &&
           Env.join_opt env eff1 eff2 |> None?
        then assume_result_eq_pure_term_in_m env_x (eff1 |> Some) e2 lc2
        else lc2 in
   bind r is_let_binding env e1opt (lc1, g_c1) (x, lc2, g_c2)

let fvar_env env lid : ML _ =  S.fvar (Ident.set_lid_range lid (Env.get_range env)) None

(*
 * Conjunction of two branch computations under the branch condition [p].
 * Neither carries a specification any more, so all that is left is the effect
 * label and the common result type; the branch conditions are pushed onto the
 * branches' *guards* by [bind_cases].
 *)
let mk_conjunction env (a:term) (p:typ) (ct1:comp_typ) (ct2:comp_typ) (r:Range.t)
: ML (comp & guard_t) =
  S.mk_Comp ({ effect_name = ct1.effect_name; result_typ = a; flags = [];
               source_effect_name =
                 U.combine_source_effect_name ct1.effect_name
                   ct1.source_effect_name ct2.source_effect_name }),
  Env.trivial_guard

(*
 * When typechecking a match term, typechecking each branch returns
 *   a branch condition
 *
 * E.g. match e with | C -> ... | D -> ...
 *   the two branch conditions would be (is_C e) and (is_D e)
 *
 * This function builds a list of formulas that are the negation of
 *   all the previous branches
 *
 * In the example, neg_branch_conds would be:
 *   [True; not (is_C e); not (is_C e) /\ not (is_D e)]
 *   thus, the length of the list is one more than lcases
 *
 * The return value is then ([True; not (is_C e)], not (is_C e) /\ not (is_D e))
 *
 * (The last element of the list becomes the branch condition for the
     unreachable branch to check for pattern exhaustiveness)
 *)
let get_neg_branch_conds (branch_conds:list formula)
  : ML (list formula & formula)
  = branch_conds
    |> List.fold_left (fun (conds, acc) g ->
        let cond = U.mk_conj acc (g |> U.b2t |> U.mk_neg) in
        (conds@[cond]), cond) ([U.t_true], U.t_true)
    |> fst
    |> (fun l -> List.splitAt (List.length l - 1) l)  //the length of the list is at least 1
    |> (fun (l1, l2) -> l1, List.hd l2)

(* The branches of a match need not agree on a result type.  What they do agree
   on is that, under the condition that it is the branch taken, branch [i]
   establishes whatever its own result type refines.  A postcondition is a
   refinement of the result type now, so this is the only place that per-branch
   knowledge can be recovered from -- without it, [if b then l1 () else l2 (); e]
   forgets everything the two lemmas proved.

   Nothing is claimed of a branch that it did not itself establish, and a branch
   whose result type mentions its pattern variables (so does not make sense
   outside the match) simply contributes nothing. *)
(* A bare unification variable says nothing at all about the type it stands for.
   It is the one metavariable case that must *not* coarsen a result type: the
   subtyping constraint [res_typ <: ?t] has already been registered, so [?t] is
   still solved, and overwriting [res_typ] with it only throws the precision
   away -- what [?t] eventually gets solved to may be coarser still. *)
let is_bare_flex (t:typ) : ML bool =
  match (SS.compress (fst (U.head_and_args_full t))).n with
  | Tm_uvar _ -> true
  | _ -> false

let combine_branch_res_typs env (guard_x:bv) (res_t:typ) (lcases:list (formula & typ)) : ML typ =
  match lcases with
  | [] -> res_t
  (* The branch conditions are only built when verifying (see
     [build_and_check_branch_guard]); when elaborating (with [admit] set) they
     are all [true], and a refinement built from them would be nonsense.
     Worse, it would not stay local: the elaborated type is recorded as the
     annotation of the enclosing let-binding, and Core checks the branches
     against it. *)
  | _ when not (Env.should_verify env) -> res_t
  | _ ->
    let unref t = U.unrefine (N.normalize_refinement N.whnf_steps env t) in
    (* [res_t] is typically a unification variable here -- a match in statement
       position has no expected type -- and refining *that* would produce a type
       nobody can look through until it is solved.  The branches, on the other
       hand, all have a concrete type; when they share an unrefined base, that
       base is a result type for the match. *)
    let base =
      (* A branch whose base type is still a unification variable agrees with
         whatever the others settle on -- it will be solved to it -- so it does
         not veto a common base; its refinement is still worth keeping.  But if
         *every* branch's base is that same unification variable -- which is what
         a match in statement position looks like, since each branch is checked
         against the same fresh expected type -- then it is the common base, and
         refusing it here would throw away every branch's refinement. *)
      let bases = lcases |> List.map (fun (_, t) -> unref t) in
      let concrete = bases |> List.filter (fun b -> not (is_bare_flex b)) in
      match (if Cons? concrete then concrete else bases) with
      | b0 :: rest when rest |> List.for_all (fun b -> TEQ.eq_tm env b b0 = TEQ.Equal)
                     && Env.closed env b0 -> Some b0
      | _ -> None in
    match base with
    | None -> res_t
    | Some base ->
      let neg_conds, _ = get_neg_branch_conds (lcases |> List.map fst) in
      let x = S.new_bv (Some res_t.pos) base in
      let xt = S.bv_to_name x in
      (* [x] names the match's result and [guard_x] its scrutinee; both are bound
         here ([guard_x] is substituted away by [bind] in [tc_match]).  Everything
         else a branch's type mentions -- its pattern variables, above all -- goes
         out of scope at the branch, so it cannot appear in the match's type. *)
      let env_x = Env.push_bvs env [x; guard_x] in
      let rec conjuncts (t:term) : ML (list term) =
        let hd, args = U.head_and_args_full t in
        match (U.un_uinst hd).n, args with
        | Tm_fvar fv, [(a, _); (b, _)] when S.fv_eq_lid fv C.and_lid ->
          conjuncts a @ conjuncts b
        | _ -> [t] in
      let phi =
        List.fold_left2 (fun acc (g, t) neg_cond ->
          (* Keep the conjuncts that are in scope rather than dropping the whole
             branch: a recursive call's type, for one, is [squash phi] refined
             with the [decreases] facts, and those mention pattern variables. *)
          let phi_i =
            U.refinement_hypothesis (N.normalize_refinement N.whnf_steps env t) xt
            |> conjuncts
            |> List.filter (Env.closed env_x)
            |> List.fold_left U.mk_conj_simp U.t_true in
          if U.is_t_true phi_i then acc
          else U.mk_conj_simp acc (U.mk_imp (U.mk_conj_simp neg_cond (U.b2t g)) phi_i))
          U.t_true lcases neg_conds in
      if U.is_t_true phi then res_t else U.refine x phi

(*
 * The formula in each element of lcases is the individual branch guard, a boolean
 *
 * This function returns a computation type for the match expression, though
 * without considering the scrutinee expression (that is the job of tc_match).
 * The most interesting bit is its WP, which combines the WP for each branch
 * under the appropriate reachability hypothesis (see also get_neg_branch_conds
 * above). It also includes a `False` obligation under the hypothesis that no
 * branch matches: i.e. the exhaustiveness check.
 *)
let bind_cases env0 (res_t:typ)
  (lcases:list (formula & lident & list cflag & (bool -> ML (comp & guard_t))))
  (scrutinee:bv) : ML (comp & guard_t) =
    let env = Env.push_binders env0 [scrutinee |> S.mk_binder] in
    let eff = List.fold_left (fun eff (_, eff_label, _, _) -> join_effects env eff eff_label)
                             C.primitive_pure_lid
                             lcases
    in
    let bind_cases_flags : list cflag = [] in
        let maybe_return eff_label_then (cthen: bool -> ML (comp & guard_t)) : ML (comp & guard_t) =
           if not (U.is_pure_or_ghost_effect eff)
           then cthen true //inline each branch, if eligible
           else cthen false //the entire match is pure and inlineable
        in

        let neg_branch_conds, exhaustiveness_branch_cond =
          get_neg_branch_conds (lcases |> List.map (fun (g, _, _, _) -> g)) in

        let comp, g_comp =
          match lcases with
          | [] -> mk_Total res_t, Env.trivial_guard
          | _ ->
            let lcases, neg_branch_conds, comp, g_comp =
              let neg_branch_conds, neg_last =
                neg_branch_conds
                |> List.splitAt (List.length lcases - 1)
                |> (fun (l1, l2) -> l1, List.hd l2) in

              let lcases, (g_last, eff_last, _, c_last) =
                lcases
                |> List.splitAt (List.length lcases - 1)
                |> (fun (l1, l2) -> l1, List.hd l2) in

              let c, g =
                let c, g = maybe_return eff_last c_last in
                c, TcComm.weaken_guard_formula g (U.mk_conj (U.b2t g_last) neg_last) in

              lcases, neg_branch_conds, c, g in

            List.fold_right2 (fun (g, eff_label, _, cthen) neg_cond (celse, g_comp) ->
              let cthen, g_then = maybe_return eff_label cthen in
              let m, cthen, celse, g_lift_then, g_lift_else =
                lift_comps_sep_guards env cthen celse None false in
              let ct_then = cthen |> U.comp_to_comp_typ in
              let ct_else = celse |> U.comp_to_comp_typ in

              let c, g_conjunction =
                mk_conjunction env res_t (U.b2t g) ct_then ct_else (Env.get_range env) in

              //weaken the then and else guards
              //neg_cond is the negated branch condition upto this branch
              let g_then, g_else =
                let g = U.b2t g in
                TcComm.weaken_guard_formula
                  (Env.conj_guard g_then g_lift_then)
                  (U.mk_conj neg_cond g),
                TcComm.weaken_guard_formula
                  g_lift_else
                  (U.mk_conj neg_cond (U.mk_neg g)) in

              c,
              Env.conj_guards [g_comp; g_then; g_else; g_conjunction]
            ) lcases neg_branch_conds (comp, g_comp) in

        //strengthen comp with the exhaustiveness check
        let g =
            let check = U.mk_imp exhaustiveness_branch_cond U.t_false in
            let check = label Err.exhaustiveness_check (Env.get_range env) check   in
            formula_as_labeled_guard env None check
        in
        comp, g_comp ++ g

let check_comp env (use_eq:bool) (e:term) (c:comp) (c':comp) : ML (term & comp & guard_t) =
  def_check_scoped c.pos "check_comp.c" env c;
  def_check_scoped c'.pos "check_comp.c'" env c';
  if Debug.extreme () then
    Format.print4 "Checking comp relation:\n%s has type %s\n\t %s \n%s\n"
            (show e)
            (show c)
            (if use_eq then "$:" else "<:")
            (show c');
  (* [use_eq] (a [$]-marked binder, or an equality-typed ascription) demands
     that the annotation match exactly, so that unification rather than
     subtyping relates the two.  That is what keeps a [$]-binder from being
     instantiated by subtyping.  Since a computation type is now just an effect
     label and a result type, "exactly" means: equate the result types, and
     still relate the effects by the lattice. *)
  let eq_result_and_subsume () =
    match Rel.try_teq true env (U.comp_result c) (U.comp_result c') with
    | None -> None
    | Some g_eq ->
      match Rel.sub_comp env c c' with
      | None -> None
      | Some g -> Some (g_eq ++ g) in
  let g =
    if use_eq
    then eq_result_and_subsume ()
    else Rel.sub_comp env c c' in
  match g with
    | None ->
        if use_eq
        then Err.computed_computation_type_does_not_match_annotation_eq env (Env.get_range env) e c c'
        else Err.computed_computation_type_does_not_match_annotation env (Env.get_range env) e c c'
    | Some g -> e, c', g

(*
 * The universe of a computation type [M t], where [t : Type u#u_res].
 *)
let universe_of_comp env u_res c : ML _ =
  Env.effect_universe env (U.comp_effect_name c) u_res

(* A computation type carries no precondition any more -- there is nothing left
   to discharge here. *)
let check_trivial_precondition_wp env c : ML _ =
  let ct = c |> U.comp_to_comp_typ in
  ct, U.t_true, Env.trivial_guard

//Decorating terms with monadic operators
(*
 * The result type recorded in a [Meta_monadic]/[Meta_monadic_lift] annotation is
 * a hint, not a claim: [tc_term] drops it when it re-checks such a term,
 * extraction ignores it, and the normalizer uses it only to build the effect's
 * representation type when reifying.  Record the bare type, with no
 * specification attached.
 *
 * This matters now that a postcondition is a refinement of the result type.  An
 * inferred postcondition embeds the very terms it describes -- the definiens of
 * a pure [let] ([assume_result_eq_pure_term]), the result of every branch of a
 * match ([combine_branch_res_typs]) -- so an annotation that carried it would
 * hold a second copy of the computation it annotates.  Effectful code binds at
 * every step, so the copies nest, and the elaborated term grows multiplicatively
 * with the nesting depth.  A [Tac] function that traverses terms feels this
 * sharply: reducing [FStar.Tactics.Visit.visit_tm] over a term of size n took
 * time exponential in n, which is what made tests/bug-reports/closed/Bug3210.fst
 * take twenty minutes.  Before specifications moved into the result type this
 * information lived in the WP, which was never part of the term; dropping it
 * here keeps annotated terms the size they were then.
 *)
let monadic_annot_typ (t:typ) : ML typ = U.unrefine t

let maybe_lift env e c1 c2 t : ML _ =
    let t = monadic_annot_typ t in
    // The several spellings of the pure and ghost effects may be used in Prims
    // before the abbreviations relating them are declared; normalize by hand.
    let norm_eff l =
      if U.is_pure_effect l then C.primitive_pure_lid
      else if U.is_ghost_effect l then C.primitive_ghost_lid
      else l
    in
    let m1 = norm_eff c1 in
    let m2 = norm_eff c2 in
    if Ident.lid_equals m1 m2
    || (U.is_pure_effect c1 && U.is_ghost_effect c2)
    || (U.is_pure_effect c2 && U.is_ghost_effect c1)
    then e
    else mk (Tm_meta {tm=e; meta=Meta_monadic_lift(m1, m2, t)}) e.pos

let maybe_monadic env e c t : ML _ =
    let t = monadic_annot_typ t in
    let m = c in
    (* [is_pure_or_ghost_effect] recognizes every spelling of the pure and
       ghost effects, including the ones used in Prims before the
       abbreviations relating them are declared. *)
    if U.is_pure_or_ghost_effect m
    then e
    else mk (Tm_meta {tm=e; meta=Meta_monadic (m, t)}) e.pos

let coerce_with (env:Env.env)
                (e : term) (lc : comp) // original term and its computation type
                (f : lident) // coercion
                (us : universes) (eargs : args) // extra arguments to coertion
                (comp2 : comp) // new result computation type
                : ML (term & comp & guard_t) =
    match Env.try_lookup_lid env f with
    | Some _ ->
        if !dbg_Coercions then
            Format.print1 "Coercing with %s!\n" (Ident.string_of_lid f);
        let lc2 = comp2 in
        let lc_res, g_res = bind e.pos false env (Some e) (lc, Env.trivial_guard) (None, lc2, Env.trivial_guard) in
        let coercion = S.fvar (Ident.set_lid_range f e.pos) None in
        let coercion = S.mk_Tm_uinst coercion us in

        //
        //Creating the coerced term:
        //  If lc is pure or ghost, then just create the application node
        //  Else create let x = e in f x
        //    with appropriate meta monadic nodes
        //
        let e =
          if U.is_pure_or_ghost_comp lc
          then mk_Tm_app coercion (eargs@[S.as_arg e]) e.pos
          else let x = S.new_bv (Some e.pos) (U.comp_result lc) in
               let e2 = mk_Tm_app coercion (eargs@[x |> S.bv_to_name |> S.as_arg]) e.pos in
               let e = maybe_lift env e (U.comp_effect_name lc) (U.comp_effect_name lc_res) (U.comp_result lc) in
               let e2 = maybe_lift (Env.push_bv env x) e2 (U.comp_effect_name lc2) (U.comp_effect_name lc_res) (U.comp_result lc2) in
               let lb = U.mk_letbinding (Inl x) [] (U.comp_result lc) (U.comp_effect_name lc_res) e [] e.pos in
               let e = mk (Tm_let {lbs=(false, [lb]); body=SS.close [S.mk_binder x] e2}) e.pos in
               maybe_monadic env e (U.comp_effect_name lc_res) (U.comp_result lc_res) in
        e, lc_res, g_res
    | None ->
        Errors.log_issue e Errors.Warning_CoercionNotFound
                                (Format.fmt1 "Coercion %s was not found in the environment, not coercing."
                                            (string_of_lid f));
        e, lc, Env.trivial_guard

type isErased =
    | Yes of term
    | Maybe
    | No

let rec check_erased (env:Env.env) (t:term) : ML isErased =
  let norm' = N.normalize [Beta; Eager_unfolding;
                           UnfoldUntil delta_constant;
                           Exclude Zeta; Primops;
                           Unascribe; Unmeta; Unrefine;
                           Weak; HNF; Iota]
  in
  let t = norm' env t in
  let h, args = U.head_and_args_full t in
  let h = U.un_uinst h in
  let r =
    match (SS.compress h).n, args with
    | Tm_fvar fv, [(a, _)] when S.fv_eq_lid fv C.erased_lid ->
      Yes a

    (* In these two cases, we cannot guarantee that `t` is not
     * an erased, so we're conservatively returning `false` *)
    | Tm_uvar _, _
    | Tm_unknown, _ -> Maybe

    (*
     * AR: For Tm_match:
     *     We are only interested in returning a No or Maybe
     *     Since even if all the branched are erased types,
     *       we need to find their join to return to the caller
     *     That's messy
     *     We can't always return Maybe, since that breaks simple
     *       cases like the int types in FStar.Integers
     *     So we iterate over all the branches and return a No if possible
     *)
    | Tm_match {brs=branches}, _ ->
      branches |> List.fold_left (fun acc br ->
        match acc with
        | Yes _ | Maybe -> Maybe
        | No ->
          let _, _, br_body = Subst.open_branch br in
          match
            br_body
            |> check_erased
                (br_body
                 |> Free.names
                 |> elems // GGG: bad, order-depending
                 |> Env.push_bvs env) with
          | No -> No
          | _ -> Maybe) No


    (* Anything else cannot be `erased` *)
    | _ ->
      No
  in
  (* if Debug.any () then *)
  (*   Format.print2 "check_erased (%s) = %s\n" *)
  (*     (show t) *)
  (*     (match r with *)
  (*      | Yes a -> "Yes " ^ show a *)
  (*      | Maybe -> "Maybe" *)
  (*      | No -> "No"); *)
  r

let rec first_opt (f : 'a -> ML (option 'b)) (xs : list 'a) : ML (option 'b) =
  match xs with
  | [] -> None
  | x::xs -> Option.catch (f x) (fun () -> first_opt f xs)

[@@FStar.Attributes.custard_inline]
let (let?) = Option.bind
let bool_guard (b:bool) : ML (option unit) =
  if b then Some () else None

(* See find_coercion. [f_typ] is the type of a coercion; if the type of its
   coerced argument is closed, check that it matches [computed_t]. *)
let source_type_matches (env:Env.env) (f_typ:typ) (computed_t:typ) : ML bool =
  let f_bs, _ = U.arrow_formals_comp f_typ in
  let rec drop_trailing_implicits (bs:list binder) : list binder =
    if Nil? bs then bs
    else if S.is_bqual_implicit_or_meta (List.last bs).binder_qual
    then drop_trailing_implicits (List.init bs)
    else bs
  in
  match drop_trailing_implicits f_bs with
  | [] -> true
  | bs ->
    let src = (List.last bs).binder_bv.sort in
    if not (is_empty (FStarC.Syntax.Free.names src)) then true
    else
      let unfold_ t = N.unfold_whnf' [Unascribe; Unmeta; Unrefine] env t in
      let tx = UF.new_transaction () in
      let ok = Rel.teq_nosmt_force env (unfold_ computed_t) (unfold_ src) in
      UF.rollback tx;
      ok

let find_coercion (env:Env.env) (checked: comp) (exp_t: typ) (e:term)
: ML (option (term & comp & guard_t))
// returns coerced term, new comp type, and guard
// or None if no coercion applied
=
 Errors.with_ctx "find_coercion" (fun () ->
  let rec is_type retry t : ML bool =
      match (SS.compress t).n with
      | Tm_type _ -> true
      | _ when retry ->
        let t = N.unfold_whnf env t in
        let t = U.unrefine t in (* mostly to catch `prop` too *)
        is_type false t
      | _ -> false
  in
  let is_type = is_type true in
  let rec head_of (t : term) : ML term =
      match (compress t).n with
      | Tm_match {scrutinee=t}
      | Tm_ascribed {tm=t}
      | Tm_meta {tm=t} -> head_of t
      | Tm_app _ ->
        let t, _ = U.head_and_args_full t in
        head_of t
      | Tm_abs _ ->
        let _, t, _ = U.abs_formals_ln t in
        head_of t
      | Tm_refine {b} -> head_of b.sort
      | _ -> t
  in
  let is_prop t : ML bool =
    match (SS.compress (head_of t)).n with
    | Tm_fvar fv -> S.fv_eq_lid fv C.prop_lid
    | _ -> false
  in
  let is_bool t : ML bool =
    match (SS.compress (head_of t)).n with
    | Tm_fvar fv -> S.fv_eq_lid fv C.bool_lid
    | _ -> false
  in
  let is_head_defined t =
    let h = head_of t in
    let h = SS.compress h in
    Tm_fvar? h.n || Tm_uinst? h.n || Tm_type? h.n
  in

  let head_unfold env t = N.unfold_whnf' [Unascribe; Unmeta; Unrefine] env t in

  (* Bail out early if either the computed or expected type are not
  defined at the head *)
  bool_guard (is_head_defined exp_t && is_head_defined (U.comp_result checked));?

  (* The computed type for `e`. *)
  let computed_t = head_unfold env (U.comp_result checked) in
  let head, args = U.head_and_args_full computed_t in

  (* The expected type according to the context. *)
  let exp_t = head_unfold env exp_t in

  match (U.un_uinst head).n, args with
  (* b2t is primitive... for now *)
  | Tm_fvar fv, [] when S.fv_eq_lid fv C.bool_lid && is_prop exp_t ->
    let lc2 = S.mk_Total S.t_prop in
    let lc_res, g_res = bind e.pos false env (Some e) (checked, Env.trivial_guard) (None, lc2, Env.trivial_guard) in
    Some (U.mk_b2t e, lc_res, g_res)

  (* squash *)
  | Tm_fvar fv, [] when S.fv_eq_lid fv C.prop_lid && is_type exp_t ->
    let lc2 = S.mk_Total U.ktype0 in
    let lc_res, g_res = bind e.pos false env (Some e) (checked, Env.trivial_guard) (None, lc2, Env.trivial_guard) in
    Some (U.mk_squash e, lc_res, g_res)
  
  (* squash + b2t *)
  | Tm_fvar fv, [] when S.fv_eq_lid fv C.bool_lid && is_type exp_t ->
    let lc2 = S.mk_Total U.ktype0 in
    let lc_res, g_res = bind e.pos false env (Some e) (checked, Env.trivial_guard) (None, lc2, Env.trivial_guard) in
    Some (U.mk_squash (U.mk_b2t e), lc_res, g_res)

  (* t2b *)
  | Tm_fvar fv, [] when S.fv_eq_lid fv C.prop_lid && is_bool exp_t ->
    let lc2 = S.mk_GTotal U.t_bool in
    let lc_res, g_res = bind e.pos false env (Some e) (checked, Env.trivial_guard) (None, lc2, Env.trivial_guard) in
    Some (U.mk_t2b e, lc_res, g_res)

  (* user coercions, find candidates with the @@coercion attribute and try. *)
  |  _ ->
    let head_lid_of t =
      match (SS.compress (head_of t)).n with
      | Tm_fvar fv
      | Tm_uinst ({ n = Tm_fvar fv }, _) ->
        Some (S.lid_of_fv fv)
      | _ -> None
    in

    let? exp_head_lid = head_lid_of exp_t in
    let? computed_head_lid = head_lid_of computed_t in

    Overload.coercions_in_scope env |> first_opt (fun (c:Env.coercion_info) ->
      (* `f` is the candidate coercion, `e` the term to coerce *)
      (* `f` must have type `b1 -> b2 -> .... -> bN -> TB -> M TC ...`.
         Before attempting unification, which is expensive, we check that the
         head of TB is an fvar which matches the type of e, and that the head of
         TC is an fvar which matches the expected type. That is exactly the pair
         `Overload.coercion_source_and_target` computes; overload resolution
         consults the same function to decide which types a coercion can bridge,
         so the two cannot disagree about which coercions exist. *)
      bool_guard (lid_equals computed_head_lid (S.lid_of_fv c.coe_src));?
      bool_guard (lid_equals exp_head_lid (S.lid_of_fv c.coe_tgt));?

      let _, f_typ = SS.open_univ_vars c.coe_us c.coe_typ in

      (* Matching heads are not enough when the source type is closed: a
         coercion from [erased nat] must not shadow the builtin [reveal] for
         an [erased real]. So for a closed source type, also require it to be
         equal to the computed type, up to refinements. This is only a test, so
         roll back any uvar solutions. *)
      bool_guard (source_type_matches env f_typ computed_t);?

      (* We will now typecheck the coercion applied to `e` at expected type
         `exp_t` likely causing implicits to be instantiated for the coercion
         function (if any). If this succeeds, the elaborated term is the
         result we want.

         FIXME: ideally, we would not pass `e` through the typechecker again,
         but checking the coercion alone means we need to compute its effect (easy)
         and effect indices (not easy).

         Note: we could perhaps backtrack on an error here (using
         catch_errors and UF.new_transaction), but that can get
         expensive, and it's perhaps unexpected. Currently, the head FVs
         define which coercions apply, and that's a firm choice.
       *)

      let f_tm = S.fvar c.coe_name None in
      let tt = U.mk_app f_tm [S.as_arg e] in
      Some (env.tc_term { env with nocoerce=true; admit=true; expected_typ = Some (exp_t, false) } tt)
      // NB: tc_term returns exactly elaborated term, comp, and guard, so we just return that.
    )
)

let maybe_coerce_lc env (e:term) (lc:comp) (exp_t:term) : ML (term & comp & guard_t) =
  let head_types_equal t0 t1 =
    match (U.un_uinst (U.unrefine t0)).n, (U.un_uinst (U.unrefine t1)).n with
    | Tm_fvar fv0, Tm_fvar fv1 -> S.fv_eq fv0 fv1
    | _ -> false
  in
  let should_coerce =
      not env.nocoerce &&
      not (head_types_equal (U.comp_result lc) exp_t)
  in
  if not should_coerce then (
    if !dbg_Coercions then
      Format.print4 "(%s) NOT Trying to coerce %s from type (%s) to type (%s)\n"
              (show e.pos) (show e) (show (U.comp_result lc)) (show exp_t);
    (e, lc, Env.trivial_guard)
  ) else (
    if !dbg_Coercions then
      Format.print4 "(%s) Trying to coerce %s from type (%s) to type (%s)\n"
              (show e.pos) (show e) (show (U.comp_result lc)) (show exp_t);
    match find_coercion env lc exp_t e with
    | Some (coerced, lc, g) ->
      let _ = if !dbg_Coercions then
              Format.print3 "(%s) COERCING %s to %s\n"
                      (Range.string_of_range e.pos)
                      (show e)
                      (show coerced)
      in
      coerced, lc, g
    | None ->
      let _ = if !dbg_Coercions then
              Format.print1 "(%s) No user coercion found\n"
                      (Range.string_of_range e.pos)
      in
      
      (* TODO: hide/reveal also user coercions? it's trickier for sure *)

      let strip_hide_or_reveal (e:term) (hide_or_reveal:lident) : ML (option term) =
        let hd, args = U.leftmost_head_and_args e in
        match (SS.compress hd).n, args with
        | Tm_uinst (hd, _), [(_, aq_t); (e, aq_e)]
          when U.is_fvar hide_or_reveal hd &&
               Q_Implicit? aq_t &&
               Q_Explicit? aq_e ->
          Some e
        | _ -> None
      in

      match check_erased env (U.comp_result lc), check_erased env exp_t with
      | No, Yes ty ->
          begin
          let u = env.universe_of env ty in
          match Rel.try_subtype env (U.comp_result lc) ty with
          | None ->
            e, lc, Env.trivial_guard
          | Some g ->
            let e_hide, lc, g_c = coerce_with env e lc C.hide [u] [S.iarg ty] (S.mk_Total exp_t) in
            //
            // AR: an optimization to see if input e is a reveal e',
            //     we can just take e', rather than hide (reveal e') 
            //
            //     we still let coerce_with happen just above,
            //     since it has logic to compute the correct lc
            //  
            let e_hide = Option.dflt e_hide (strip_hide_or_reveal e C.reveal) in
            e_hide, lc, Env.conj_guard g g_c
          end

      | Yes ty, No ->
        let u = env.universe_of env ty in
        let e_reveal, lc, g_c = coerce_with env e lc C.reveal [u] [S.iarg ty] (S.mk_GTotal ty) in
        let e_reveal = Option.dflt e_reveal (strip_hide_or_reveal e C.hide) in
        e_reveal, lc, g_c

      | _ ->
        e, lc, Env.trivial_guard
  )

(* An effectful computation has nowhere else to record what it promises:
   [assume_result_eq_pure_term] cannot restate the result of a [Dv] call, and a
   computation type has no postcondition any more.  Coarsening its result type
   to an unrefined expected type therefore loses the fact for good -- including
   for the binder [bind] introduces for an effectful argument, which is where
   [let x = ppname_default, fresh g in ...] gets its freshness from.
   Elaboration records this type on the let-binding it elaborates, and Core
   reads it back as an authoritative annotation. *)
let keep_effectful_res_typ_refinement env (lc:comp) (t:typ) : ML bool =
  let is_refinement (t:typ) : ML bool =
    match (N.normalize_refinement N.whnf_steps env t).n with
    | Tm_refine _ -> true
    | _ -> false in
  not (U.is_pure_or_ghost_comp lc) &&
  TEQ.eq_tm env t (U.comp_result lc) <> TEQ.Equal &&
  is_refinement (U.comp_result lc) &&
  not (is_refinement t)

let keep_effectful_res_typ env (lc:comp) (t:typ) : ML bool =
  keep_effectful_res_typ_refinement env lc t &&
  is_empty (Free.uvars (U.comp_result lc))

let effectful_res_typ_at env (lc:comp) (t:typ) : ML typ =
  if keep_effectful_res_typ_refinement env lc t
  then
    let x = S.new_bv None t in
    let phi = U.refinement_hypothesis (N.normalize_refinement N.whnf_steps env (U.comp_result lc)) (S.bv_to_name x) in
    U.refine x phi
  else t

(* A precondition is a *trailing implicit* binder of squash type, so an arrow
   that has one has exactly one binder more than an otherwise identical arrow
   that does not.  Subtyping on its own cannot bridge that: it would have to
   relate the term's *result* type to an arrow, which it never is.  What is
   needed is an eta-expansion of the term, after which the two arrows line up
   binder for binder and [tc_abs] supplies the missing implicit binders itself
   -- exactly as it already does for a term written as a lambda.

   This is what lets a function that has no precondition be used, point-free,
   where one that has a precondition is expected: [fst] against
   [x: (a & b) -> Ghost a (requires p x) (ensures q)], say.

   We only try this when the two arities genuinely differ, when the extra
   binders on whichever side has more are all implicit, and when [e] is not
   already an abstraction of the arity we would give it.  In that case the
   direct check is bound to fail, so nothing is lost by trying.  The last
   condition also rules out a loop: the term we hand back to [tc_term] is an
   abstraction of exactly [n] binders, so it cannot come back here.

   The mismatch runs in both directions.  A term whose type has *fewer*
   binders than expected is the [fst] case above.  A term whose type has
   *more* is its mirror: a function that itself has a precondition, used where
   one without a precondition is expected, as in
   [f: (x: t -> Pure u (requires p) (ensures q))] passed where [t -> u] is
   wanted.  Either way [e] is applied to the smaller of the two arities' worth
   of arguments, taken from the term's own binders (whose sorts are known)
   rather than the expected type's (which may still be unification variables).

   The abstraction, however, binds *all* of the expected type's binders: the
   extra implicits are trailing, so binding them here is what makes the result
   have the expected arity.  [tc_abs] would not insert them --- it only adds
   *leading* implicits --- and leaving them to the body would push the same
   mismatch one level down, where there is no arrow left to eta-expand. *)
let try_eta_expand_to_expected_typ env (cheap:bool) (e:term) (t1:typ) (t2:typ) (use_eq:bool)
  : ML (option (term & comp & guard_t)) =
  (* [cheap] callers run on every result-type weakening, so they must not pay
     for a normalization on each one: they only look at types that are already
     syntactically arrows, and leave the rest to the caller that runs after
     ordinary subtyping has failed. *)
  if cheap && not (Tm_arrow? (SS.compress t1).n && Tm_arrow? (SS.compress t2).n)
  then None
  else
  let whnf t = if cheap then t else N.unfold_whnf env t in
  let bs1, _ = U.arrow_formals (whnf t1) in
  let bs2, _ = U.arrow_formals_comp (whnf t2) in
  let n1 = List.length bs1 in
  let n2 = List.length bs2 in
  let n = if n1 < n2 then n1 else n2 in
  let actuals, _, _ = U.abs_formals e in
  let extra = if n1 < n2 then bs2 else bs1 in
  if n = 0 || n1 = n2 || List.length actuals = n
  then None
  else if not (extra |> List.splitAt n |> snd
                     |> List.for_all (fun b -> S.is_bqual_implicit b.binder_qual))
  then None
  else
    let applied = bs1 |> List.splitAt n |> fst in
    let bs, args = U.args_of_binders applied in
    (* When the expected type is the longer one, its trailing implicits are
       part of the abstraction we must build. Their sorts may mention the
       binders it shares with [bs1], so rename those to the ones we just
       bound. *)
    let bs =
      if n1 < n2
      then let pfx, sfx = List.splitAt n bs2 in
           (* A trailing implicit [squash ?p] binder is the expected type's
              precondition, and [?p] is still open exactly when the expected
              type came from an application whose own precondition is an
              implicit argument -- [FStar.Classical.move_requires]'s [#p], say.
              Binding the sort as it stands would leave [?p] unconstrained and
              the caller would report an unresolved implicit.

              But [e] has no such binder at all, and in this encoding that is
              precisely the statement that its precondition is [True].  So say
              so: bind [squash True], and let the ordinary check between the
              eta-expansion's type and [t2] be what solves [?p := True].  Only
              an *open* precondition is rewritten; if the expected one is
              already known, the binder must keep it, since [e] is then being
              used at a stronger precondition, which is sound and must go on
              working. *)
           let sfx =
             sfx |> List.map (fun b ->
               match U.is_squash b.binder_bv.sort with
               | Some p when Tm_uvar? (U.head_and_args_full p |> fst |> SS.compress).n ->
                 { b with binder_bv = { b.binder_bv with sort = U.mk_squash U.t_true } }
               | _ -> b)
           in
           bs @ (sfx |> SS.subst_binders (U.rename_binders pfx bs))
      else bs
    in
    let eta = U.abs bs (S.mk_Tm_app e args e.pos) None in
    let tx = UF.new_transaction () in
    let _, res =
      Errors.catch_errors_and_ignore_rest (fun () ->
        env.tc_term (Env.set_expected_typ_maybe_eq env t2 use_eq) eta)
    in
    match res with
    | Some r -> UF.commit tx; Some r
    | None -> UF.rollback tx; None

(************************************************************************)
(* Coercing between functions with different domains                     *)
(************************************************************************)

(* There is no subtyping on the domains of functions: [int -> int] is not a
   subtype of [nat -> int], since a function is determined by its values on
   its domain (see #5239). Rel nevertheless relates the domains
   contravariantly, as that is what the code below needs: where an
   [f : int -> int] is used at [nat -> int], we elaborate it to its
   restriction, [fun (x:nat) -> f x]. *)

type domain_coercion =
  | Same_domains                (* No coercion is needed, or we do not know of any *)
  | Pending_domains             (* The domains still mention unification variables *)
  | Coerced of term

let has_uvars (t:term) : ML bool =
  not (is_empty (Free.uvars t)) || not (is_empty (Free.univs t))

let rec cheap_to_duplicate (e:term) : ML bool =
  match (SS.compress (U.unascribe (U.unmeta e))).n with
  | Tm_name _
  | Tm_fvar _
  | Tm_uinst _
  | Tm_constant _
  | Tm_abs _ -> true
  | Tm_app {hd; arg=(_, q)} -> S.is_aqual_implicit q && cheap_to_duplicate hd
  | _ -> false

let definitionally_equal env (t1 t2:typ) : ML bool =
  U.term_eq t1 t2 ||
  (match Errors.catch_errors_and_ignore_rest (fun () ->
           Core.check_term_equality false true env t1 t2) with
   | _, Some (Inl None) -> true
   | _ -> false)

(* Apply [f] to [args], substituting them if [f] is a lambda and they are names,
   so that, e.g., restricting a lambda gives a lambda with the same body. *)
let apply_atoms (f:term) (args:S.args) r : ML term =
  let atomic (a:S.arg) : ML bool = Tm_name? (SS.compress (fst a)).n in
  let rec beta (bs:binders) (subst:list subst_elt) (args:S.args) : ML (list subst_elt & binders & S.args) =
    match bs, args with
    | b::bs, a::args when atomic a -> beta bs (NT (b.binder_bv, fst a)::subst) args
    | _ -> subst, bs, args
  in
  match (SS.compress (U.unmeta f)).n with
  | Tm_abs _ ->
    let bs, body, rc = U.abs_formals f in
    let subst, bs, args' = beta bs [] args in
    let f = if Nil? bs then body else U.abs bs body rc in
    S.mk_Tm_app (SS.subst subst f) args' r
  | _ -> S.mk_Tm_app f args r

let rec coerce_domains env (share:bool) (eff:lident) (e:term) (t1 t2:typ) : ML domain_coercion =
  let whnf t = N.unfold_whnf env t |> U.unrefine |> N.unfold_whnf env |> U.unmeta in
  let is_flex t = Tm_uvar? (SS.compress (fst (U.head_and_args_full t))).n in
  if U.term_eq t1 t2 then Same_domains else
  let t1 = whnf t1 in
  let t2 = whnf t2 in
  match t1.n, t2.n with
  | Tm_arrow _, Tm_arrow _ ->
    let bs1, c1 = U.arrow_formals_comp t1 in
    let bs2, c2 = U.arrow_formals_comp t2 in
    let n = min (List.length bs1) (List.length bs2) in
    let split bs c =
      let bs, rest = List.splitAt n bs in
      bs, (if Nil? rest then c else S.mk_Total (U.arrow rest c))
    in
    let bs1, c1 = split bs1 c1 in
    let bs2, c2 = split bs2 c2 in
    let bs2, _ = U.args_of_binders bs2 in
    (* [U.args_of_binders] names anonymous binders, but keeps the variables. *)
    let share = share && not (cheap_to_duplicate e) in
    let f = S.new_bv (Some e.pos) t1 in
    let hd = if share then S.bv_to_name f else e in
    let rec coerce_args env subst bs1 bs2 (args:S.args) (changed:bool)
      : ML (option (Env.env & list subst_elt & S.args & bool)) =
      match bs1, bs2 with
      | b1::bs1, b2::bs2 ->
        let s1 = SS.subst subst b1.binder_bv.sort in
        let s2 = b2.binder_bv.sort in
        let x = S.bv_to_name b2.binder_bv in
        let arg =
          if U.term_eq s1 s2 then Some (x, false)
          else if has_uvars s1 || has_uvars s2 then None
          else if definitionally_equal env s1 s2 then Some (x, false)
          else match coerce_domains env true C.effect_Tot_lid x s2 s1 with
               | Same_domains -> Some (x, true)
               | Coerced x -> Some (x, true)
               | Pending_domains -> None
        in
        (match arg with
         | None -> None
         | Some (arg, changed') ->
           coerce_args (Env.push_binders env [b2]) (NT (b1.binder_bv, arg)::subst) bs1 bs2
             (args @ [arg, U.aqual_of_binder b2]) (changed || changed'))
      | _ -> Some (env, subst, args, changed)
    in
    if not (List.forall2 (fun b1 b2 -> U.bqual_compat b1.binder_qual b2.binder_qual) bs1 bs2)
    then Same_domains
    else begin match coerce_args env [] bs1 bs2 [] false with
    | None -> Pending_domains
    | Some (env, subst, args, changed) ->
      let c1 = SS.subst_comp subst c1 in
      let body = apply_atoms hd args e.pos in
      let result =
        (* The result of an effectful function is not coerced. *)
        if U.is_pure_or_ghost_comp c1
        then coerce_domains env false (U.comp_effect_name c1) body (U.comp_result c1) (U.comp_result c2)
        else Same_domains
      in
      let build body c =
        let e' = U.abs bs2 body (Some (U.residual_comp_of_comp c)) in
        if share
        then let lb = U.mk_letbinding (Inl f) [] t1 eff e [] e.pos in
             Coerced (S.mk (Tm_let {lbs=(false, [lb]); body=SS.close [S.mk_binder f] e'}) e.pos)
        else Coerced e'
      in
      match result with
      | Pending_domains -> Pending_domains
      | Coerced body -> build body (U.set_result_typ c1 (U.comp_result c2))
      | Same_domains -> if changed then build body c1 else Same_domains
    end
  | Tm_arrow _, _ when is_flex t2 -> Pending_domains
  | _, Tm_arrow _ when is_flex t1 -> Pending_domains
  | _ -> Same_domains

let pending_domain_coercion = Rel.pending_domain_coercion

(* Coerce [e], of computation type [lc], to the type [t], where [lc] and [t]
   have been related by [Rel.try_subtype]. If this depends on unification
   variables that are not solved yet, we leave a [Meta_coerce_domains], for
   [resolve_coercions]. *)
let maybe_coerce_domains env (e:term) (lc:comp) (t:typ) (use_eq:bool) : ML term =
  if use_eq || env.use_eq_strict || not (U.is_pure_or_ghost_comp lc) then e
  else
    let t1 = U.comp_result lc in
    match coerce_domains env true (U.comp_effect_name lc) e t1 t with
    | Same_domains -> e
    | Coerced e' ->
      if Debug.medium () then
        Format.print2 "Coerced domains of %s to %s\n" (show e) (show e');
      e'
    | Pending_domains -> pending_domain_coercion e t1 t

let has_pending_coercion (e:term) : ML bool =
  !Rel.any_pending_coercion && begin
    let found = mk_ref false in
    let _ = Visit.visit_term false (fun t ->
      (match t.n with
       | Tm_meta {meta=Meta_coerce_domains _} -> found := true
       | _ -> ());
      t) e
    in
    if Debug.medium () then Format.print1 "Pending coercions: %s\n" (show !found);
    !found
  end

(* [k] applied to [ts], with their dangling de Bruijn indices, if any,
   temporarily replaced by names. Nothing is known about the types of these
   names, which at worst leads to an unnecessary coercion. The environment [k]
   gets also has the universe names of [ts]. *)
let with_opened_indices env (ts:list term) (k:Env.env -> list term -> ML term) : ML term =
  let n : ref int = mk_ref 0 in
  let un : ref int = mk_ref 0 in
  ts |> List.iter (fun t ->
    ignore (Visit.visit_term_univs false
      (fun t ->
        (match t.n with
         | Tm_bvar x -> if x.index >= !n then n := x.index + 1
         | _ -> ());
        t)
      (fun u ->
        (match u with
         | U_bvar i -> if i >= !un then un := i + 1
         | _ -> ());
        u) t));
  let rec names (i:int) : ML (list (int & bv)) =
    if i >= !n then [] else (i, S.new_bv None S.tun) :: names (i + 1)
  in
  let rec univ_names (i:int) : ML (list (int & univ_name)) =
    if i >= !un then [] else (i, S.new_univ_name None) :: univ_names (i + 1)
  in
  let xs = names 0 in
  let us = univ_names 0 in
  let opening = List.map (fun (i, x) -> DB (i, x)) xs @ List.map (fun (i, u) -> UN (i, U_name u)) us in
  let closing = List.map (fun (i, x) -> NM (x, i)) xs @ List.map (fun (i, u) -> UD (u, i)) us in
  let ts = List.map (SS.subst opening) ts in
  let env =
    List.fold_left (fun env t ->
      Env.push_univ_vars env (elems (diff (Free.univnames t) (Env.univnames env)))) env ts
  in
  SS.subst closing (k env ts)

let resolve_coercions env (e:term) : ML term =
  if not (has_pending_coercion e) then e
  else
    e |> Visit.visit_term false (fun t ->
      match t.n with
      | Tm_meta {tm; meta=Meta_coerce_domains (t1, t2)} ->
        with_opened_indices env [tm; t1; t2] (fun env ts -> match ts with
          | [tm; t1; t2] ->
            let r = coerce_domains env true C.effect_Tot_lid tm t1 t2 in
            if Debug.medium () then
              Format.print4 "Resolving the coercion of %s from %s to %s: %s\n" (show tm) (show t1) (show t2)
                (match r with
                 | Coerced e -> show e
                 | Same_domains -> "not needed"
                 | Pending_domains -> "still pending");
            (match r with
             | Coerced e -> e
             | Same_domains -> tm
             | Pending_domains ->
               S.mk (Tm_meta {tm; meta=Meta_coerce_domains (t1, t2)}) tm.pos)
          | _ -> failwith "impossible: resolve_coercions")
      | _ -> t)

let finalize_elaboration env (e:term) : ML term =
  N.remove_uvar_solutions env (resolve_coercions env e)

let weaken_result_typ env (e:term) (lc_g : comp & guard_t) (t:typ) (use_eq:bool) : ML (term & comp & guard_t) =
  let (lc, g_lc) = lc_g in
  if Debug.high () then
    Format.print4 "weaken_result_typ use_eq=%s e=(%s) lc=(%s) t=(%s)\n"
            (show use_eq) (show e) (show lc) (show t);
  let use_eq =
    use_eq            ||  //caller wants to check equality
    env.use_eq_strict ||
    (match Env.effect_decl_opt env (U.comp_effect_name lc) with
     // See issue 881 for why weakening result type of a reifiable computation is problematic
     | Some (ed, qualifiers) -> qualifiers |> List.contains Reifiable
     | _ -> false)
  in
  (* The expected type may have more (implicit) binders than the term's own
     type -- a [requires] is a trailing implicit [squash] binder now -- in
     which case only an eta-expansion can bridge the two.  See
     [try_eta_expand_to_expected_typ], which rejects at once unless the two
     arities really do differ with all the extra binders implicit.

     This has to run *before* the subtyping check rather than in its failure
     branch: relating [x:a -> Tot b] to [x:a -> #_:squash p -> Tot b] does not
     fail, it succeeds with a [has_type b (#_:squash p -> Tot b)] obligation
     that no solver can discharge. It is restricted to pure and ghost
     computations: eta-expanding an effectful [e] would delay, duplicate or
     drop its effect. *)
  match (if U.is_pure_or_ghost_comp lc
         then try_eta_expand_to_expected_typ env true e (U.comp_result lc) t use_eq
         else None) with
  | Some (e, lc, g) -> e, lc, Env.conj_guard g_lc g
  | None ->
  (* Rel computes no logical guard: whether the result type is a subtype of
     [t] is for Core to prove, so [g] carries no logical payload. *)
  let gopt = if use_eq
             then Rel.try_teq true env (U.comp_result lc) t
             else Rel.try_subtype env (U.comp_result lc) t
  in
  match gopt with
  | None ->
    (match (if U.is_pure_or_ghost_comp lc
            then try_eta_expand_to_expected_typ env false e (U.comp_result lc) t use_eq
            else None) with
     | Some (e, lc, g) -> e, lc, Env.conj_guard g_lc g
     | None ->
    (*
      * AR: 11/18: should this always fail hard?
      *)
    if env.failhard
    then Err.raise_basic_type_error env e.pos (Some e) t (U.comp_result lc)
    else (
        subtype_fail env e (U.comp_result lc) t; //log a sub-typing error
        e, U.set_result_typ lc t, g_lc //and keep going to type-check the result of the program
    ))
  
  | Some g ->
    let e = maybe_coerce_domains env e lc t use_eq in
    if keep_effectful_res_typ env lc t
    then begin
      if Debug.extreme ()
      then Format.print2 "weaken_result_type: keeping the more precise res_typ %s rather than %s\n"
                      (show (U.comp_result lc)) (show t);
      e, lc, Env.conj_guard g_lc g
    end
    else
      (* E.g., the precise result type mentions a unification variable, that
         of the implicit [a] of [fail #a "" : x:a{False}], solved later by a
         deferred constraint relating it to [t]. *)
      e, U.set_result_typ lc (effectful_res_typ_at env lc t), Env.conj_guard g_lc g

(* A computation carries no specification any more: its precondition is an
   implicit binder on the arrow it came from, and its postcondition is part of
   its result type. *)
let pure_or_ghost_pre_and_post env comp : ML _ =
    None, U.comp_result comp

(* [norm_reify env t] assumes that [t] has the shape reify t0 *)
(* where env |- t0 : M t' for some effect M and type t' where M is reifiable *)
(* and returns the result of reducing t with reification on *)
let norm_reify (env:Env.env) (steps:Env.steps) (t:S.term) : ML S.term =
    def_check_scoped t.pos "norm_reify" env t;
    let t' = N.normalize
      ([Env.Beta; Env.Reify; Env.Eager_unfolding; Env.AllowUnboundUniverses; Env.Exclude Env.Zeta]@steps)
      env t in
    if !dbg_SMTEncodingReify
    then Format.print2 "Reified body %s \nto %s\n"
        (show t)
        (show t') ;
    t'

let remove_reify (t: S.term): ML S.term =
  if (match (SS.compress t).n with | Tm_app _ -> false | _ -> true)
  then t
  else
    let head, args = U.head_and_args_full t in
    if (match (SS.compress head).n with Tm_constant (FStarC.Const.Const_reify _) -> true | _ -> false)
    then begin match args with
        | [x] -> fst x
        | _ -> failwith "Impossible : Reify applied to multiple arguments after normalization."
    end
    else t


(*********************************************************************************************)
(* Instantiation and generalization *)
(*********************************************************************************************)
let maybe_implicit_with_meta_or_attr aq (attrs:list attribute) : ML _ =
  match aq, attrs with
  | BQ_Meta _, _
  | BQ_TcArg, _
  | BQ_Implicit, _::_ -> true
  | _ -> false

(* Instantiation of implicit arguments (meta or implicit)
 *
 * For meta arguments, we follow the exact same procedure as for instantiating an implicit,
 * except that we keep track of the (uvar, env, metaprogram) triple in the environment
 * so we can later come back to the implicit and, if it wasn't solved by unification,
 * run the metaprogram on it.
 *
 * Why don't we run the metaprogram here? At this stage, it's very likely that `t`
 * is full of unresolved uvars, and it wouldn't be a whole lot useful to try
 * to find an instance for it. We might not even be able to, since instances
 * are for concrete types.
 *)
let instantiate_one_binder (env:env_t) (r:Range.t) (b:binder) : ML (term & typ & aqual & guard_t) =
  if Debug.high () then
    Format.print1 "instantiate_one_binder: Instantiating implicit binder ‘%s’\n" (show b);
  let (++) = Env.conj_guard in
  let { binder_bv=x } = b in
  let ctx_uvar_meta, should_unrefine = uvar_meta_for_binder env b in (* meta/attrs computed here *)
  let t = x.sort in
  let varg, _, implicits =
    let msg =
      let is_typeclass =
        match ctx_uvar_meta with
        | Some (Ctx_uvar_meta_tc _) -> true
        | _ -> false
      in
      let name = "‘" ^ show x ^ "’" in
      if is_typeclass then "Typeclass constraint argument"
      else if Some? ctx_uvar_meta then "Instantiating meta argument " ^ name
      else "Instantiating implicit argument " ^ name
    in
    Env.new_implicit_var_aux msg r env t Strict ctx_uvar_meta should_unrefine
  in
  let aq = U.aqual_of_binder b in
  let arg = varg, aq in

  let r = varg, t, aq, implicits in
  if Debug.high () then
    Format.print1 "instantiate_one_binder: result = %s\n" (show (r._1, r._2));
  r

(* Will instantiate e, by applying it to some unification variables for its implicit
arguments, if that is needed to match the expected type in the environment. [t] is the type
of [e]. Returns elaborated [e'], its type [t'], and a guard. *)
let maybe_instantiate (env:Env.env) (e:term) (t:typ) : ML (term & typ & guard_t) =
  let torig = SS.compress t in
  if not env.instantiate_imp
  then e, torig, mzero
  else begin
       if Debug.high () then
         Format.print3 "maybe_instantiate: starting check for (%s) of type (%s), expected type is %s\n"
                 (show e) (show t) (show (Env.expected_typ env));
       (* Similar to U.arrow_formals, but makes sure to unfold
        * recursively to catch all the binders across type
        * definitions. TODO: Move to library? Revise other uses
        * of arrow_formals{,_comp}?*)
       let unfolded_arrow_formals env (t:term) : ML (list binder) =
         let rec aux (env:Env.env) (bs:list binder) (t:term) : ML (list binder) =
           let t = N.unfold_whnf env t in
           let bs', t = U.arrow_formals t in
           match bs' with
           | [] -> bs
           | bs' -> aux (Env.push_binders env bs') (bs@bs') t
         in
         aux env [] t
       in
       let number_of_implicits t =
            let formals = unfolded_arrow_formals env t in
            let n_implicits =
            match formals |> BU.prefix_until (fun ({binder_qual=imp}) -> BQ_Explicit? imp || BQ_Equality? imp) with
                | None -> List.length formals
                | Some (implicits, _first_explicit, _rest) -> List.length implicits in
            n_implicits
       in
       let inst_n_binders t =
           match Env.expected_typ env with
           | None -> None
           | Some (expected_t, _) ->  //the use_eq flag is irrelevant for instantiation
             let n_expected = number_of_implicits expected_t in
             let n_available = number_of_implicits t in
             if n_available < n_expected
             then raise_error env Errors.Fatal_MissingImplicitArguments [
                    text "Expected a term with " ^/^ pp #int n_expected ^/^ text " implicit arguments, but " ^/^
                      pp e ^/^ text " has only " ^/^ pp #int n_available ^^ text "."]
             else Some (n_available - n_expected)
        in
        let decr_inst = function
                | None -> None
                | Some i -> Some (i - 1)
        in
        let t = N.unfold_whnf env t in
        begin let bs,c = U.arrow_formals_comp t in
              match bs with
              | _::_ ->
              //instantiate at most inst_n implicit binders, when inst_n = Some n
              //otherwise, instantate all implicits
              //See issue #807 for why this is important
              let rec aux (subst:list subst_elt) inst_n bs : ML _ =
                  match inst_n, bs with
                  | Some 0, _ -> [], bs, subst, Env.trivial_guard //no more instantiations to do
                  | _, {binder_qual = BQ_Implicit} ::rest
                  | _, {binder_qual = BQ_TcArg} ::rest
                  | _, {binder_qual = BQ_Meta _} ::rest ->
                      let b = List.hd bs in
                      let b = SS.subst_binder subst b in
                      let tm, ty, aq, g = instantiate_one_binder env e.pos b in
                      let subst = NT(b.binder_bv, tm)::subst in
                      let args, bs, subst, g' = aux subst (decr_inst inst_n) rest in
                      (tm, aq)::args, bs, subst, g ++ g'

                 | _, bs -> [], bs, subst, mzero
              in
              let args, bs, subst, guard = aux [] (inst_n_binders t) bs in
              begin match args, bs with
                | [], _ -> //no implicits were instantiated
                  e, torig, guard

                | _, [] when not (U.is_total_comp c) ->
                  //don't instantiate implicitly, if it has an effect
                  e, torig, Env.trivial_guard

                | _ ->

                  let t = match bs with
                    | [] -> U.comp_result c
                    | _ -> U.arrow bs c in
                  let t = SS.subst subst t in
                  let e = S.mk_Tm_app e args e.pos in
                  e, t, guard
              end

            | _ -> e, torig, Env.trivial_guard
       end
  end

(************************************************************************)
(* Convertibility *)
(************************************************************************)
//check_has_type env e t1 t2
//checks is e:t1 has type t2, subject to some guard.

let check_has_type env (e:term) (t1:typ) (t2:typ) (use_eq:bool) : ML guard_t =
  let env = Env.set_range env e.pos in

  let g_opt =
    if env.use_eq_strict
    then match Rel.teq_nosmt_force env t1 t2 with
       | false -> None
       | true -> Env.trivial_guard |> Some
    else if use_eq
    then Rel.try_teq true env t1 t2
    else Rel.try_subtype env t1 t2 in

  match g_opt with
  | None -> Err.expected_expression_of_type env (Env.get_range env) t2 e t1
  | Some g -> g

let check_has_type_maybe_coerce env (e:term) (lc:comp) (t2:typ) use_eq : ML (term & comp & guard_t) =
  let env = Env.set_range env e.pos in
  let e, lc, g_c = maybe_coerce_lc env e lc t2 in
  match try_eta_expand_to_expected_typ env false e (U.comp_result lc) t2 use_eq with
  | Some (e, lc, g) -> e, lc, (Env.conj_guard g g_c)
  | None ->
  let g = check_has_type env e (U.comp_result lc) t2 use_eq in
  if !dbg_Rel then
    Format.print1 "Applied guard is %s\n" <| guard_to_string env g;
  let e = maybe_coerce_domains env e lc t2 use_eq in
  e, lc, (Env.conj_guard g g_c)

/////////////////////////////////////////////////////////////////////////////////
let check_top_level env g lc : ML (top_level_effect_action & comp) =
 Errors.with_ctx "While checking for top-level effects" (fun () ->
  if Debug.medium () then
    Format.print1 "check_top_level, lc = %s\n" (show lc);
  let discharge g =
    force_trivial_guard env g;
    if U.is_pure_comp lc then Keep_effect
    (* An effect marked [@@top_level_effect] may appear at the top level, but
       it need not terminate. *)
    else if Some? (Env.get_top_level_effect env (U.comp_effect_name lc)) then Mask_effect_and_check
    (* An effect with a representation is a value of that representation;
       running it at the top level is meaningless. *)
    else if Env.is_reifiable_effect env (U.comp_effect_name lc) then
      raise_error env Errors.Fatal_UnexpectedEffect [
        text "Effect" ^/^ pp (U.comp_effect_name lc) ^/^ text "cannot be used as a top-level effect"
      ]
    (* [NDET] computations always terminate, so the definition really does
       denote a value of its result type and there is nothing to warn about.
       The effect is still masked: an [NDET] computation is not a function of
       its definition, so the binding must not be given a defining equation.
       E.g. `let g1 = f ()` and `let g2 = f ()` for `f : unit -> Nd t` must
       not be provably equal. *)
    else if U.is_ndet_effect (U.comp_effect_name lc) then Mask_effect_silently
    (* Otherwise: warn, and mask the effect. *)
    else Mask_effect_and_warn in
  let g = Rel.solve_deferred_constraints env g in
  let c, g_c = lc, Env.trivial_guard in
  if U.is_total_comp lc
  then discharge (Env.conj_guard g g_c), c
  else let c = U.comp_to_comp_typ c in
       let steps = [Env.Beta; Env.NoFullNorm; Env.DoNotUnfoldPureLets] in
       let c = c
         |> S.mk_Comp
         |> Normalize.normalize_comp steps env in
       let ct, vc, g_pre = check_trivial_precondition_wp env c in
       if !dbg_Simplification
       then Format.print1 "top-level VC: %s\n" (show vc);
       discharge (Env.conj_guard g (Env.conj_guard g_c g_pre)), ct |> S.mk_Comp
 )

let short_circuit = VCUtil.short_circuit
let short_circuit_head = VCUtil.short_circuit_head



(************************************************************************)
(* maybe_add_implicit_binders (env:env) (bs:binders)                    *)
(* Adding implicit binders                                              *)
(* in case the expected type is of the form #a1 -> ... -> #an -> t      *)
(* and bs does not begin with any implicit binders                      *)
(* add #a1 ... #an to bs                                                *)
(* Note that there may be other implicit binders in t that bs don't     *)
(* We don't add them here, so in that sense it is best case effort      *)
(* This helps us sometimes to build a better decreases clause           *)
(*   since it helps us count the arity by including implicits           *)
(************************************************************************)
let maybe_add_implicit_binders (env:env) (bs:binders) : ML binders =
    let is_implicit_binder (b:binder) : ML bool =
        let q = b.binder_qual in
        match q with
        | BQ_Implicit
        | BQ_TcArg
        | BQ_Meta _ -> true
        | _ -> false in

    let pos bs = match bs with
        | ({binder_bv=hd})::_ -> S.range_of_bv hd
        | _ -> Env.get_range env in

    match bs with
        | b :: _ when is_implicit_binder b -> bs // bs begins with an implicit binder; don't add any
        | _ ->
          match Env.expected_typ env with
            | None -> bs
            | Some (t, _) ->  //the use_eq flag is not relevant
                let bs', _ = U.arrow_formals_comp_ln_strict t in
                match bs' with
                    | _::_ ->
                      begin match BU.prefix_until (fun b -> not (is_implicit_binder b)) bs' with
                        | None -> bs
                        | Some ([], _, _) -> bs // no implicits in the prefix
                        | Some (imps, _,  _) ->
                          let r = pos bs in
                          let imps =
                            imps |> List.map (fun b -> { b with binder_bv = (S.set_range_of_bv b.binder_bv r) }) in
                          imps@bs // we have a prefix of implicits
                      end

                    | _ -> bs


let must_erase_for_extraction (g:env) (t:typ) =
  let res = N.non_info_norm g t in
  if !dbg_Extraction then Format.print2 "must_erase=%s: %s\n" (if res then "true" else "false") (show t);
  res

let effect_extraction_mode env l : ML _ =
  l
    |> Env.get_effect_decl env
    |> (fun ed -> ed.extraction_mode)

let fresh_effect_repr env r eff_name signature_ts repr_ts_opt u a_tm : ML _ =
  raise_error r Errors.Fatal_UnexpectedEffect "Effects no longer have representations"

let fresh_effect_repr_en env r eff_name u a_tm : ML _ =
  let ed = Env.get_effect_decl env (eff_name) in
  match U.get_eff_repr ed with
  | None ->
    raise_error r Errors.Fatal_UnexpectedEffect
      (Format.fmt1 "Effect %s does not have a representation" (Ident.string_of_lid eff_name))
  | Some ts ->
    let repr = Env.inst_effect_fun_with [u] env ed ts in
    S.mk_Tm_app repr [S.as_arg a_tm] r, Env.trivial_guard

let layered_effect_indices_as_binders env r eff_name sig_ts u a_tm : ML binders = []

let get_field_projector_name env datacon index : ML _ =
  let _, t = Env.lookup_datacon env datacon in
  let err n =
    raise_error env Errors.Fatal_UnexpectedDataConstructor
      (Format.fmt3 "Data constructor %s does not have enough binders (has %s, tried %s)"
        (show datacon) (show n) (show index))  in
  let bs, _ = U.arrow_formals_comp_ln_strict t in
  match bs with
  | _::_ ->
    (* The index counts the fields only, not the type parameters. *)
    let n_params = Option.dflt 0 (Env.num_datacon_ty_params env datacon) in
    let _, bs = BU.first_N n_params bs in
    if List.length bs <= index then err (List.length bs)
    else
      let b = List.nth bs index in
      U.mk_field_projector_name datacon b.binder_bv index
  | _ -> err 0


let update_env_sub_eff env sub r : ML _ =
  let r0 = env.range in
  let env = Env.update_effect_lattice ({ env with range = r }) sub.source sub.target in
  let env =
    match sub.lift with
    | None -> env
    | Some ts -> Env.add_lift env sub.source sub.target ts in
  { env with range = r0 }

(*** Utilities for type-based record
     disambiguation ***)


(*
   For singleton inductive types named `typename`,
   it looks up the name of the constructor,
   and the field names of that constructor
 *)
let try_lookup_record_type env (typename:lident)
  : ML (option DsEnv.record_or_dc)
  = try
      match Env.datacons_of_typ env typename with
      | _, [dc] ->
        let se = Env.lookup_sigelt env dc in
        (match se with
         | Some ({sigel=Sig_datacon {t; num_ty_params=nparms}}) ->
           let formals, c = U.arrow_formals t in
           if nparms < List.length formals
           then let parms, fields = List.splitAt nparms formals in // Remove params. Whatever remains are fields.
                let fields = List.map (fun b -> b.binder_bv.ppname, S.is_bqual_implicit_or_meta b.binder_qual, b.binder_bv.sort) fields in
                let is_rec = Env.is_record env typename in
                let r : DsEnv.record_or_dc =
                  {
                    typename = typename;
                    constrname = Ident.ident_of_lid dc;
                    parms;
                    fields = fields;
                    is_private = false;
                    is_record = is_rec
                  }
                in
                Some r

           else (
            //  Format.print3 "Not enough formals; nparms=%s; type = %s; formals=%s\n"
            //    (show nparms)
            //    (show t)
            //    (Print.binders_to_string ", " formals);
             None
           )
         | _ ->
          //  Format.print1 "Could not find %s\n" (string_of_lid dc);
           None)
      | _, dcs ->
        // Format.print2 "Could not find type %s ... Got %s\n"
        //    (string_of_lid typename)
        //    (FStarC.Common.string_of_list Ident.string_of_lid dcs);
        None
    with
    | _ -> None

(*
   If ToSyntax guessed `uc`
   and the typechecker decided that type `t: option typ` was the type
   to be used for disambiguation, then if

    - t is None, the uc is used
    - otherwise t overrides uc
 *)

let head_fv_of_typ env (t:typ) : ML (option fv) =
    (* One shared implementation of "the rigid head symbol of a type", so that
       record, projector and general-name resolution all classify types the same
       way. See FStarC.TypeChecker.Overload. *)
    Overload.base_head_fv env t

let find_record_or_dc_from_head_fv env (head_fv:option fv) (uc:unresolved_constructor) rng : ML _ =
    let default_rdc () =
      let open FStarC.Errors.Msg in
      match uc.uc_typename, uc.uc_fields with
      | None, [] ->
        raise_error rng Errors.Error_CannotResolveRecord [
          text "Could not resolve the type for this record.";
        ]

      | None, f::_ ->
        let f = List.hd uc.uc_fields in
        raise_error f Errors.Error_CannotResolveRecord [
            text <| Format.fmt1 "Field name %s could not be resolved." (string_of_lid f);
        ]

      | Some tn, _ ->
        match try_lookup_record_type env tn with
        | Some rdc -> rdc
        | None ->
          raise_error tn Errors.Fatal_NameNotFound 
            (Format.fmt1 "Record name %s not found." (string_of_lid tn))
    in
    let rdc : DsEnv.record_or_dc =
      match head_fv with
      | None -> default_rdc()
      | Some type_name -> (
        match try_lookup_record_type env type_name.fv_name with
        | None -> default_rdc ()
        | Some r -> r
      )
    in
    let constrname =
          let name = lid_of_ids (ns_of_lid rdc.typename @ [rdc.constrname]) in
          Ident.set_lid_range name rng
    in
    let constructor =
        let qual =
          if rdc.is_record
            then (Some (Record_ctor(rdc.typename, rdc.fields |> List.map (fun (i, _, _) -> i))))
          else None
        in
        S.lid_as_fv constrname qual
    in
    rdc, constrname, constructor


(* Check if a user provided `field_name` in a constructor or projector
   matches `field` in `rdc`.

   The main subtlety is that if `field_name` is unqualified, then it only
   has to match `field`.

   Otherwise, its namespace also has to match the module name of `rdc`.

   This ensures that if the user wrote a qualified field name, then it
   has to resolve to a field in the unambiguous module reference in
   the qualifier.
*)
let field_name_matches (field_name:lident) (rdc:DsEnv.record_or_dc) (field:ident) : ML _ =
    Ident.ident_equals field (Ident.ident_of_lid field_name) &&
    (if ns_of_lid field_name <> []
     then nsstr field_name = nsstr rdc.typename
     else true)

(*
  The field assignments of a record constructor can be given out of
  order.

  Given that we've committed to `rdc` as the record constructor, if the user's
  field assignments are `fas`, then we order the alphas by the order in which
  they appear in `rdc`. This is the list we return, augmented with a boolean to
  indicate whether the field was implicit or not.

  If a particular field cannot be found, then we call not_found, which
  an provide a default.

  We raise errors if fields are not found and no default exists, or if
  redundant fields are present.
*)
let make_record_fields_in_order
       (env : Env.env)
       (uc : unresolved_constructor)
       (topt : option (either typ typ))
       (rdc : DsEnv.record_or_dc)
       (fas : list (lident & 'a))
       (not_found : (ident -> is_imp:bool -> ML (option 'a)))
       (rng : Range.t)
  : ML (list ('a & bool))
  = let debug () =
      let print_rdc (rdc:DsEnv.record_or_dc) =
        Format.fmt3 "{typename=%s; constrname=%s; fields=[%s]}"
          (string_of_lid rdc.typename)
          (string_of_id rdc.constrname)
          (List.map (fun (i, _, _) -> string_of_id i) rdc.fields |> String.concat "; ")
      in
      let print_topt topt =
        Format.fmt2 "topt=%s; rdc=%s" (show topt) (print_rdc rdc)
      in
      Format.print5 "Resolved uc={typename=%s;fields=%s}\n\ttopt=%s\n\t{rdc = %s\n\tfield assignments=[%s]}\n"
          (show uc.uc_typename)
          (show uc.uc_fields)
          (print_topt topt)
          (print_rdc rdc)
          (show (List.map fst fas))
    in
    let rest, as_rev, missing =
      List.fold_left
        (fun (fields, as_rev, missing) (field_name, is_imp, _) ->
           let matching, rest =
             List.partition
               (fun (fn, _) -> field_name_matches fn rdc field_name)
               fields
           in
           match matching with
           | [(_, a)] ->
             rest, (a, is_imp) ::as_rev, missing

           | [] -> (
             match not_found field_name is_imp with
             | None ->
//               debug();
               rest, as_rev, field_name :: missing
             | Some a ->
               rest, (a, is_imp) ::as_rev, missing
             )

           | x1::x2::_ ->
//             debug();
             raise_error (fst x1) Errors.Fatal_MissingFieldInRecord
                (Format.fmt2 "Field ‘%s’ of record type ‘%s’ is given multiple assignments."
                  (string_of_id field_name)
                  (string_of_lid rdc.typename)))
        (fas, [], [])
        rdc.fields
    in
    let pp_missing () =
      separate_map (comma ^^ break_ 1) (fun f -> fquotes (doc_of_string (show f))) missing
    in
    let _ =
      match rest, missing with
      | [], [] -> ()
      | (f, _)::_, _ ->
//        debug();
        raise_error f Errors.Fatal_MissingFieldInRecord [
            Errors.Msg.text <| Format.fmt2 "No field ‘%s’ in record type ‘%s’." (show f) (show rdc.typename);
            if Cons? missing then
              prefix 2 1 (text "Missing fields:")
                (pp_missing ())
            else
              Pprint.empty;
        ]

      | [], _ ->
        // debug ();
        raise_error rng Errors.Fatal_MissingFieldInRecord [
            prefix 2 1 (text <| Format.fmt1 "Missing fields for record type ‘%s’:" (show rdc.typename))
                (pp_missing ())
        ]
    in
    List.rev as_rev

let synth_admit : ref (option bool) = mk_ref None

let synth_mode () : ML (option bool) = !synth_admit

let with_synth (admit:bool) (f:unit -> ML 'a) : ML 'a =
  let old = !synth_admit in
  synth_admit := Some admit;
  let r = try f () with e -> synth_admit := old; raise e in
  synth_admit := old;
  r
