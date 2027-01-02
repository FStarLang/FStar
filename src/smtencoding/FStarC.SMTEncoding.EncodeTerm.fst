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

module FStarC.SMTEncoding.EncodeTerm
open FStarC.Effect
open FStarC.List
open FStarC
open FStarC.Defensive
open FStarC.TypeChecker.Env
open FStarC.Syntax
open FStarC.Syntax.Syntax
open FStarC.TypeChecker
open FStarC.SMTEncoding.Term
open FStarC.Ident
open FStarC.Const
open FStarC.SMTEncoding
open FStarC.SMTEncoding.Util
open FStarC.SMTEncoding.Env

module BU     = FStarC.Util
module Const  = FStarC.Parser.Const
module EMB    = FStarC.Syntax.Embeddings
module Env    = FStarC.TypeChecker.Env
module N      = FStarC.TypeChecker.Normalize
module RC     = FStarC.Reflection.V2.Constants
module R      = FStarC.Reflection.V2.Builtins
module SE     = FStarC.Syntax.Embeddings
module S      = FStarC.Syntax.Syntax
module SS     = FStarC.Syntax.Subst
module TcUtil = FStarC.TypeChecker.Util
module U      = FStarC.Syntax.Util

open FStarC.Class.Show
open FStarC.Class.Tagged
open FStarC.Class.Setlike
open FStarC.Syntax.Print {}
open FStarC.Reflection.V2.Embeddings {}

let dbg_PartialApp       = Debug.get_toggle "PartialApp"
let dbg_SMTEncoding      = Debug.get_toggle "SMTEncoding"
let dbg_SMTEncodingReify = Debug.get_toggle "SMTEncodingReify"

(*---------------------------------------------------------------------------------*)
(*  <Utilities> *)

let mkForall_fuel' mname r n (pats, vars, body) =
    let fallback () = mkForall r (pats, vars, body) in
    if (Options.unthrottle_inductives())
    then fallback ()
    else let fsym, fterm = fresh_fvar mname "f" Fuel_sort in
         let add_fuel tms =
            tms |> List.map (fun p -> match p with
            | Term.App (Var "HasType") args _ -> mkApp("HasTypeFuel", fterm::args)
            | _ -> p) in
         let pats = List.map add_fuel pats in
         let body = match body with
            | Term.App Imp [guard; body'] _ ->
              let guard = match guard with
                | App And guards _ -> mk_and_l (add_fuel guards)
                | _ -> add_fuel [guard] |> List.hd in
              mkImp(guard,body')
            | _ -> body in
         let vars = mk_fv (fsym, Fuel_sort)::vars in
         mkForall r (pats, vars, body)

let mkForall_fuel mname r = mkForall_fuel' mname r 1

let head_normal env t =
   let t = U.unmeta t in
   match t.n with
    | Tm_arrow _
    | Tm_refine _
    | Tm_bvar _
    | Tm_uvar _
    | Tm_abs _
    | Tm_constant _ -> true
    | Tm_fvar _
    | Tm_app _ ->
      (match (fst (U.head_and_args_full t)).n with
       | Tm_fvar fv -> Env.lookup_definition [Env.Eager_unfolding_only] env.tcenv fv.fv_name |> None?
       | _ -> false)
    | _ -> false

let head_redex env t =
    match (U.un_uinst t).n with
    | Tm_abs {rc_opt=Some rc} ->
      (* A [residual_comp] carries no specification, so this must test the
         spec-free spellings [Tot]/[GTot] rather than the whole pure/ghost
         class; those two names are stable across the primitive-effect flip. *)
      Const.is_tot_or_gtot_lid rc.residual_effect

    | Tm_uinst({n=Tm_fvar fv}, _)
    | Tm_fvar fv ->
      Env.lookup_definition [Env.Eager_unfolding_only] env.tcenv fv.fv_name |> Some?

    | _ -> false

let norm_with_steps steps env t =
  Profiling.profile
    (fun () -> N.normalize steps env t)
    (Some (Ident.string_of_lid (Env.current_module env)))
    "FStarC.SMTEncoding.EncodeTerm.norm_with_steps"

let normalize_refinement steps env t =
  Profiling.profile
    (fun () -> N.normalize_refinement steps env t)
    (Some (Ident.string_of_lid (Env.current_module env)))
    "FStarC.SMTEncoding.EncodeTerm.normalize_refinement"

let whnf env t =
    if head_normal env t then t
    else norm_with_steps [Env.Beta; Env.Weak; Env.HNF; Env.Exclude Env.Zeta;  //we don't know if it will terminate, so no recursion
                          Env.Eager_unfolding] env.tcenv t
let norm env t = norm_with_steps [Env.Beta; Env.Exclude Env.Zeta;  //we don't know if it will terminate, so no recursion
                                  Env.Eager_unfolding] env.tcenv t

(* `maybe_whnf env t` attempts to reduce t to weak-head normal form.
 *  It is called when `t` is a head redex, e.g., if its head symbol is marked for unfolding.
 *  However, if its head symbol is also marked as `strict_on_arguments`, then if it is applied
 *  to non-constant arguments, then it may actually not be unfolded.
 *  In those cases `maybe_whnf env t` may not reduce `t` at all.
 *  In callers of this code, we need to be careful to check that if `t` was not reduced, then
 *  we do not enter into infinite loops by recursing on `t` itself.
 *)

let maybe_whnf env t =
  let t' = whnf env t in
  let head', _ = U.head_and_args_full t' in
  if head_redex env head' //this wasn't reducible for some reason, e.g., not applied to strict arguments
  then None
  else Some t'

let trivial_post t : ML Syntax.term =
    U.abs [null_binder t]
             (Syntax.fvar Const.true_lid None)
             None

let mk_Apply e (vars:fvs) =
    vars |> List.fold_left (fun out var ->
            match fv_sort var with
            | Fuel_sort -> mk_ApplyTF out (mkFreeV var)
            | s ->
              // let _ = if s <> Term_sort then (printfn "Expected Term_sort; got %A" s; failwith "DIE!") in
              mk_ApplyTT out (mkFreeV var)) e
let mk_Apply_args e args = args |> List.fold_left mk_ApplyTT e
let raise_arity_mismatch head arity n_args rng =
    Errors.raise_error rng Errors.Fatal_SMTEncodingArityMismatch
      (Format.fmt3 "Head symbol %s expects at least %s arguments; got only %s"
              head
              (show arity)
              (show n_args))

//See issue #1750 and tests/bug-reports/Bug1750.fst
let isTotFun_axioms pos head extra_vars vars guards is_pure =
    let maybe_mkForall pat vars body =
        match extra_vars @ vars with
        | [] -> body
        | vs -> mkForall pos (pat, vs, body)
    in
    let rec is_tot_fun_axioms ctx ctx_guard head vars guards : ML term =
        match vars, guards with
        | [], [] ->
          mkTrue

        | [_], _ ->
          //last arrow, the effect label tells us if its pure or not
          if is_pure
          then maybe_mkForall [[head]] ctx (mkImp (ctx_guard, mk_IsTotFun head))
          else mkTrue

        | x::vars, g_x::guards ->
          //curried arrow with more than 1 argument
          //head is definitely Tot
          let is_tot_fun_head =
              maybe_mkForall [[head]] ctx (mkImp (ctx_guard, mk_IsTotFun head))
          in
          let app = mk_Apply head [x] in
          let ctx = ctx @ [x] in
          let ctx_guard = mkAnd (ctx_guard, g_x) in
          let rest = is_tot_fun_axioms ctx ctx_guard app vars guards in
          mkAnd (is_tot_fun_head, rest)

        | _ ->
            failwith "impossible: isTotFun_axioms"
    in
    is_tot_fun_axioms [] mkTrue head vars guards

(* [InFunDomain f x] says that [x] is in the domain of [f]. The domain of [head]
   is given by the type of the first of [vars], i.e. by the first of [guards],
   and likewise for its partial applications. Without this, a function on [int]
   would also have type [nat -> t], and functional extensionality would be
   unsound: see #5239.

   We describe the domain by its elements, rather than as [FunDomain f == t],
   since the solver cannot prove equalities between refinement types. *)
let funDomain_axioms pos head extra_vars vars guards : ML term =
    let rec aux ctx ctx_guards head vars guards : ML (list term) =
        match vars, guards with
        | x::vars, g::guards ->
          let in_dom = mk_InFunDomain head (mkFreeV x) in
          let ax =
            mkForall pos ([[in_dom]], ctx @ [x],
                          (match ctx_guards with
                           | [] -> mkIff (in_dom, g)
                           | _ -> mkImp (mk_and_l ctx_guards, mkIff (in_dom, g))))
          in
          ax :: aux (ctx @ [x]) (ctx_guards @ [g]) (mk_Apply head [x]) vars guards
        | _ -> []
    in
    mk_and_l (aux extra_vars [] head vars guards)

(* [Some g] if [body] is [g bs], and [g] does not mention [bs] *)
let eta_contract (bs:S.binders) (body:S.term) : ML (option S.term) =
    let hd, args = U.head_and_args_full_unmeta body in
    let n = List.length args - List.length bs in
    if n < 0 then None
    else
      let args0, args1 = List.splitAt n args in
      let g = S.mk_Tm_app hd args0 body.pos in
      let fvs = Free.names g in
      if List.forall2 (fun (b:S.binder) (a, _) ->
           not (mem b.binder_bv fvs) &&
           (match (SS.compress (U.unmeta a)).n with
            | Tm_name x -> S.bv_eq x b.binder_bv
            | _ -> false)) bs args1
      then Some g
      else None

let push_free_names (env:env_t) (t:S.term) : ML Env.env =
    let tcenv = Env.push_bvs env.tcenv (elems (Free.names t)) in
    Env.push_univ_vars tcenv (elems (diff (Free.univnames t) (Env.univnames tcenv)))

(* The residual computation of an abstraction [t] that does not have one, or
   [None] if its body is not pure or ghost. *)
let infer_residual_comp (env:env_t) (t:S.term) (bs:S.binders) (body:S.term) : ML (option S.residual_comp) =
    let tcenv = Env.push_binders (push_free_names env t) bs in
    match FStarC.TypeChecker.Core.compute_term_type tcenv body with
    | Inl (eff, ty, _) ->
      let c =
        match eff with
        | FStarC.TypeChecker.Core.E_Total -> S.mk_Total ty
        | FStarC.TypeChecker.Core.E_Ghost -> S.mk_GTotal ty
      in
      Some (U.residual_comp_of_comp c)
    | Inr _ -> None

(* The least [k] such that [fun bs -> g bs] equals [fun bs' -> g bs'] for the
   first [k] binders [bs'] of [bs]: the remaining ones have the same types as
   the corresponding formals of [g], and can be eta-contracted. *)
let n_restricted_binders (env:env_t) (bs:S.binders) (g:S.term) : ML int =
    let tcenv = push_free_names env g in
    let n = List.length bs in
    match FStarC.TypeChecker.Core.compute_term_type tcenv g with
    | Inr _ -> n
    | Inl (_, ty, _) ->
      let formals, _ = U.arrow_formals_comp (N.unfold_whnf tcenv ty) in
      let norm_sort = N.normalize [Env.Beta; Env.Unascribe] tcenv in
      let rec aux i k subst (bs:S.binders) (formals:S.binders) : ML int =
        match bs, formals with
        | [], _ -> k
        | _, [] -> n
        | b::bs, x::formals ->
          let same = U.term_eq (norm_sort b.binder_bv.sort)
                               (norm_sort (SS.subst subst x.binder_bv.sort)) in
          aux (i + 1) (if same then k else i + 1)
              (NT (x.binder_bv, S.bv_to_name b.binder_bv) :: subst) bs formals
      in
      aux 0 0 [] bs formals

let instantiate_pattern_vars (pat_vars:list (bv & fv & term)) (t:term) : ML term =
    if Nil? pat_vars then t
    else inst (pat_vars |> List.map (fun (_, _, t) -> t))
              (abstr (pat_vars |> List.map (fun (_, x, _) -> x)) t)

let maybe_curry_app rng (head:either op term) (arity:int) (args:list term) : ML term =
    let n_args = List.length args in
    match head with
    | Inr head -> //must curry
      mk_Apply_args head args

    | Inl head ->
        if n_args = arity
        then Util.mkApp'(head, args)
        else if n_args > arity
        then let args, rest = BU.first_N arity args in
             let head = Util.mkApp'(head, args) in
             mk_Apply_args head rest
        else raise_arity_mismatch (Term.op_to_string head) arity n_args rng

let maybe_curry_fvb rng fvb args =
    if fvb.fvb_thunked
    then mk_Apply_args (force_thunk fvb) args
    else maybe_curry_app rng (Inl (Var fvb.smt_id)) fvb.smt_arity args

let is_app = function
    | Var "ApplyTT"
    | Var "ApplyTF" -> true
    | _ -> false

let check_pattern_vars env vars body pats =
    let pats =
        pats |> List.map (fun (x, _) ->
        norm_with_steps [Env.Beta] env.tcenv x)
    in
    match pats with
    | [] -> ()
    | hd::tl ->
        let pat_vars = List.fold_left (fun out x -> union out (Free.names x)) (Free.names hd) tl in
        (* A binder that occurs neither in the body nor in the sort of another
           binder is inert: no instantiation of it can matter, so a pattern that
           does not mention it is not ill-formed. Such binders arise from
           closing a guard over an irrelevant binder. *)
        let relevant =
          List.fold_left (fun out ({binder_bv=b}) -> union out (Free.names b.sort))
                         (Free.names body) vars
        in
        match vars |> Option.find (fun ({binder_bv=b}) -> not (mem b pat_vars) && mem b relevant) with
        | None -> ()
        | Some ({binder_bv=x}) ->
        let pos = List.fold_left (fun out t -> Range.union_ranges out t.pos) hd.pos tl in
        Errors.log_issue pos Errors.Warning_SMTPatternIllFormed
          (Format.fmt1 "SMT pattern misses at least one bound variable: %s" (show x))

(*  </Utilities> *)

(**********************************************************************************)
(* The main encoding of terms and formulae: mutually recursive                    *)
(* see fstar-priv/papers/mm/encoding.txt for a semi-formal sketch of the encoding *)
(**********************************************************************************)

(* Abstractly:

      ctx = (bvvdef -> term(Term_sort))
       ex = set (var x term(Bool))        existentially bound variables
    [[e]] : ctx -> term(Term_sort) * ex
    [[f]] : ctx -> term(Bool)
   [[bs]] : ctx -> (vars
                    * term(Bool)  <-- guard on bound vars
                    * ctx)   <-- context extended with bound vars

    Concretely, [[*]] are the encode_* functions, for exp, formula, binders
    ctx is implemented using env_t
    and term( * ) is just term
 *)

type label = (fv & string & Range.t)
type labels = list label
type pattern = {
  pat_vars: list (bv & fv);
  pat_term: unit -> ML (term & decls_t);                   (* the pattern as a term(exp) *)
  guard: term -> ML term;                                  (* the guard condition of the pattern, as applied to a particular scrutinee term(exp) *)
  projections: term -> ML (list (bv & term))                (* bound variables of the pattern, and the corresponding projected components of the scrutinee *)
 }

let as_function_typ env t0 =
    let rec aux norm t : ML _ =
        let t = SS.compress t in
        match t.n with
            | Tm_arrow _ -> t
            | Tm_refine _ -> aux true (U.unrefine t)
            | _ -> if norm
                   then aux false (whnf env t)
                   else failwith (Format.fmt2 "(%s) Expected a function typ; got %s" (Range.string_of_range t0.pos) (show t0))
    in aux true t0

let rec curried_arrow_formals_comp k =
  let k = Subst.compress k in
  match k.n with
  (* Deliberately takes only the outermost arrow *node* (no flattening through
     a user-written Tot) so that the arity here matches the function-type and
     application encodings. *)
  | Tm_arrow _  -> U.arrow_node_formals_comp k
  | Tm_refine {b=bv} ->
    let args, res = curried_arrow_formals_comp bv.sort in
    begin
    match args with
    | [] -> [], Syntax.mk_Total k
    | _ -> args, res
    end
  | _                -> [], Syntax.mk_Total k

let is_arithmetic_primitive head args =
    match head.n, args with
    | Tm_fvar fv, [_;_]->
      S.fv_eq_lid fv Const.op_Plus
      || S.fv_eq_lid fv Const.op_Minus
      || S.fv_eq_lid fv Const.op_Star
      || S.fv_eq_lid fv Const.op_Slash
      || S.fv_eq_lid fv Const.op_Percent
      || S.fv_eq_lid fv Const.real_op_LT
      || S.fv_eq_lid fv Const.real_op_LTE
      || S.fv_eq_lid fv Const.real_op_GT
      || S.fv_eq_lid fv Const.real_op_GTE
      || S.fv_eq_lid fv Const.real_op_Plus
      || S.fv_eq_lid fv Const.real_op_Minus
      || S.fv_eq_lid fv Const.real_op_Star
      || S.fv_eq_lid fv Const.real_op_Slash

    | Tm_fvar fv, [_] ->
      S.fv_eq_lid fv Const.op_Tilde_Minus

    | _ -> false

let isInteger (tm: Syntax.term) : ML bool =
    match (SS.compress tm).n with
    | Tm_constant (Const_int _) -> true
    | _ -> false

let getInteger (tm : Syntax.term) : ML _ =
    match (SS.compress tm).n with
    | Tm_constant (Const_int (n, _)) -> n
    | _ -> failwith "Expected an Integer term"

let is_lid_in (fv:S.fv) (lids:list Ident.lident) : ML bool =
  List.existsb (S.fv_eq_lid fv) lids

let binary_bv_primitives =
  [Const.bv_and_lid;
   Const.bv_xor_lid;
   Const.bv_or_lid;
   Const.bv_add_lid;
   Const.bv_sub_lid;
   Const.bv_shift_left_lid;
   Const.bv_shift_right_lid;
   Const.bv_udiv_lid;
   Const.bv_mod_lid;
   Const.bv_mul_lid;
   Const.bv_shift_left'_lid;
   Const.bv_shift_right'_lid;
   Const.bv_rotate_left_lid;
   Const.bv_rotate_right_lid;
   Const.bv_rotate_left'_lid;
   Const.bv_rotate_right'_lid;
   Const.bv_udiv_unsafe_lid;
   Const.bv_mod_unsafe_lid;
   Const.bv_mul'_lid;
   Const.bv_ult_lid;
   Const.bv_ule_lid;
   Const.bv_ugt_lid;
   Const.bv_uge_lid;
   Const.bv_slt_lid;
   Const.bv_sle_lid;
   Const.bv_sgt_lid;
   Const.bv_sge_lid;
   Const.bv_nand_lid;
   Const.bv_nor_lid;
   Const.bv_xnor_lid;
   Const.bv_comp_lid;
   Const.bv_sdiv_lid;
   Const.bv_srem_lid;
   Const.bv_smod_lid;
   Const.bv_ashr_lid;
   Const.bv_uaddo_lid;
   Const.bv_saddo_lid;
   Const.bv_umulo_lid;
   Const.bv_smulo_lid;
   Const.bv_usubo_lid;
   Const.bv_ssubo_lid;
   Const.bv_sdivo_lid]

let indexed_bv_primitives =
  [Const.bv_uext_lid;
   Const.bv_sext_lid;
   Const.bv_repeat_lid]

let unary_bv_primitives =
  [Const.nat_to_bv_lid;
   Const.bv_not_lid;
   Const.bv_neg_lid;
   Const.bv_nego_lid;
   Const.bv_to_nat_lid;
   Const.sbv_to_int_lid]

(* SMT bitvector widths, indices, and bounds must be concrete integers. *)
let is_BitVector_primitive head args : ML bool =
    match head.n, args with
    | Tm_fvar fv, [(sz_arg, _); (second_arg, _); (i_arg, _); (j_arg, _)] ->
      (S.fv_eq_lid fv Const.bv_extract_lid &&
      isInteger sz_arg &&
      isInteger i_arg &&
      isInteger j_arg)
      ||
      (S.fv_eq_lid fv Const.bv_concat_lid &&
       isInteger sz_arg &&
       isInteger second_arg)
    | Tm_fvar fv, [(sz_arg, _); (index_arg, _); _] ->
      (is_lid_in fv binary_bv_primitives && isInteger sz_arg)
      ||
      (is_lid_in fv indexed_bv_primitives &&
       isInteger sz_arg &&
       isInteger index_arg)
    | Tm_fvar fv, [(sz_arg, _); _] ->
        is_lid_in fv unary_bv_primitives && isInteger sz_arg

    | _ -> false

let encode_univ_name (u:univ_name) = 
    let u = mk_U_name (Ident.string_of_id u) in
    match u with
    | FreeV fv -> fv, u
    | _ -> failwith "Impossible"
    
let rec encode_universe u = 
  match u with
  | U_bvar _ -> failwith "Impossible: Locally nameless universes only"
  | U_zero -> 
    mk_U_zero
  | U_succ u -> 
    mk_U_succ (encode_universe u)
  | U_max (u::us) -> 
    List.fold_right (fun u out -> mk_U_max out (encode_universe u)) us (encode_universe u)
  | U_name univ_name -> 
    mk_U_name (Ident.string_of_id univ_name)
  | U_unif uv ->
    mk_U_unif (mkInteger' (Syntax.Unionfind.univ_uvar_id uv))
  | U_unknown ->
    mk_U_unknown

let rec encode_const c env : ML _ =
  Errors.with_ctx "While encoding a constant to SMT" (fun () ->
    match c with
    | Const_unit -> mk_Term_unit, []
    | Const_bool true -> boxBool mkTrue, []
    | Const_bool false -> boxBool mkFalse, []
    | Const_char c -> mkApp("FStar.Char.__char_of_int", [boxInt (mkInteger' (BU.int_of_char c))]), []
    | Const_int (i, _)  -> boxInt (mkInteger' i), []
    | Const_machine_int (repr, base, sw, w) ->
      let syntax_term = FStarC.ToSyntax.ToSyntax.desugar_machine_integer env.tcenv.dsenv repr base (sw, w) Range.dummyRange in
      encode_term syntax_term env
    | Const_string(s, _) -> Term.boxString <| mk_String_const s, []
    | Const_range r -> mk_Range_const r, []
    | Const_effect -> mkApp("Tm_effect", []), [] (* has type Type0, so it cannot be Type0 itself *)
    | Const_real r -> boxReal (mkReal r), []
    | c -> failwith (Format.fmt1 "Unhandled constant: %s" (show c))
  )
and encode_binders (fuel_opt:option term) (bs:Syntax.binders) (env:env_t) : ML
                            (list fv                       (* translated bound variables *)
                            & list term                    (* guards *)
                            & env_t                         (* extended context *)
                            & decls_t                       (* top-level decls to be emitted *)
                            & list bv)                     (* names *) =

    if Debug.medium () then Format.print1 "Encoding binders %s\n" (show bs);

    let vars, guards, env, decls, names =
      bs |> List.fold_left
      (fun (vars, guards, env, decls, names) b ->
        let v, g, env, decls', n =
            let x = b.binder_bv in
            let xxsym, xx, env' = gen_term_var env x in
            let guard_x_t, decls' =
              encode_term_pred fuel_opt (norm env x.sort) env xx
            in //if we had polarities, we could generate a mkHasTypeZ here in the negative case
            mk_fv (xxsym, Term_sort),
            guard_x_t,
            env',
            decls',
            x
        in
        v::vars, g::guards, env, decls@decls', n::names)
       ([], [], env, [], [])
    in
    List.rev vars,
    List.rev guards,
    env,
    decls,
    List.rev names

and encode_term_pred (fuel_opt:option term) (t:typ) (env:env_t) (e:term) : ML (term & decls_t) =
    let t, decls = encode_term t env in
    mk_HasTypeWithFuel fuel_opt e t, decls

and encode_arith_term env head args_e : ML _ =
    let arg_tms, decls = encode_args args_e env in
    let head_fv =
        match head.n with
        | Tm_fvar fv -> fv
        | _ -> failwith "Impossible"
    in
    let unary (unbox: _ -> ML _) arg_tms =
        unbox (List.hd arg_tms)
    in
    let binary (unbox: _ -> ML _) arg_tms =
        unbox (List.hd arg_tms),
        unbox (List.hd (List.tl arg_tms))
    in
    let mk_default () =
        let fname, fuel_args, arity = lookup_free_var_sym env head_fv.fv_name in
        let args = fuel_args@arg_tms in
        maybe_curry_app head.pos fname arity args
    in
    let mk_l : (term -> ML term) -> ('a -> ML term) -> (list term -> ML 'a) -> list term -> ML term =
      fun box op mk_args ts ->
          if Options.smtencoding_l_arith_native () then
             op (mk_args ts) |> box
          else mk_default ()
    in
    let mk_nl (box: _ -> ML term) unbox nm (op: _ -> ML term) ts : ML term =
      if Options.smtencoding_nl_arith_wrapped () then
          let t1, t2 = binary unbox ts in
          Util.mkApp(nm, [t1;t2]) |> box
      else if Options.smtencoding_nl_arith_native () then
          op (binary unbox ts) |> box
      else mk_default ()
    in
    let add (box: _ -> ML _) (unbox: _ -> ML _) = mk_l box Util.mkAdd (binary unbox)  in
    let sub (box: _ -> ML _) (unbox: _ -> ML _) = mk_l box Util.mkSub (binary unbox) in
    let minus (box: _ -> ML _) (unbox: _ -> ML _) = mk_l box Util.mkMinus (unary unbox) in
    let mul (box: _ -> ML _) (unbox: _ -> ML _) nm = mk_nl box unbox nm Util.mkMul in
    let div (box: _ -> ML _) (unbox: _ -> ML _) nm = mk_nl box unbox nm Util.mkDiv in
    let modulus (box: _ -> ML _) (unbox: _ -> ML _) = mk_nl box unbox "_mod" Util.mkMod in
    let ops : list (Ident.lident & (list term -> ML term)) =
        [(Const.op_Plus,    add Term.boxInt Term.unboxInt);
         (Const.op_Minus, sub Term.boxInt Term.unboxInt);
         (Const.op_Star,        mul Term.boxInt Term.unboxInt "_mul");
         (Const.op_Slash,    div Term.boxInt Term.unboxInt "_div");
         (Const.op_Percent,     modulus Term.boxInt Term.unboxInt);
         (Const.op_Tilde_Minus,       minus Term.boxInt Term.unboxInt);
         (Const.real_op_Plus,    add Term.boxReal Term.unboxReal);
         (Const.real_op_Minus, sub Term.boxReal Term.unboxReal);
         (Const.real_op_Star,    mul Term.boxReal Term.unboxReal "_rmul");
         (Const.real_op_Slash,    mk_nl Term.boxReal Term.unboxReal "_rdiv" Util.mkRealDiv);
         (* Real comparisons are props, and every prop is a BoxProp ([mk_prop]) *)
         (Const.real_op_LT,          mk_l Term.boxProp Util.mkLT  (binary Term.unboxReal));
         (Const.real_op_LTE,         mk_l Term.boxProp Util.mkLTE (binary Term.unboxReal));
         (Const.real_op_GT,          mk_l Term.boxProp Util.mkGT  (binary Term.unboxReal));
         (Const.real_op_GTE,         mk_l Term.boxProp Util.mkGTE (binary Term.unboxReal))]
    in
    let _, op =
        List.tryFind (fun (l, _) -> S.fv_eq_lid head_fv l) ops |>
        Some?.v
    in
    op arg_tms, decls

 and encode_BitVector_term env head args_e : ML _ =
    (*first argument should be the implicit vector size
      we do not want to encode this*)
    let (tm_sz, _) : arg = List.hd args_e in
    let sz = getInteger tm_sz in
    (* Declarations for the boxing/unboxing functions of bitvectors of size n *)
    let bv_size_decls (n:int) : ML decls_t =
      let sz_key = FStarC.Format.fmt1 "BitVector_%s" (show n) in
      let t_decls, constr_name, discriminator_name = mkBvConstructor n in
      //Typing inversion for bv_t n
      let decls, typing_inversion =
        (* forall (x:Term). HasType x (bv_t n) ==> is-BoxVec#n x *)
        let bv_t_n, decls =
          let head = S.lid_as_fv FStarC.Parser.Const.bv_t_lid None in
          let n_tm = S.mk (Tm_constant (FStarC.Const.Const_int (n, Dec))) tm_sz.pos in
          let t = U.mk_app (S.fv_to_tm head) [S.as_arg n_tm] in
          encode_term t env
        in
        let xsym = mk_fv (varops.fresh env.current_module_name "x", Term_sort) in
        let x = mkFreeV xsym in
        let x_has_type_bv_t_n = mk_HasType x bv_t_n in
        let ax = mkForall head.pos ([[x_has_type_bv_t_n]],
                                    [xsym],
                                    mkImp(x_has_type_bv_t_n, mkApp (discriminator_name, [x]))) in
        let name = "typing_inversion_for_" ^constr_name in
        decls, mkAssume(ax, Some name, name)
      in
      decls@mk_decls "" sz_key (t_decls@[typing_inversion]) []
    in
    (* Widths, indexed arguments, and extract bounds are consumed as constants
       rather than encoded as terms. *)
    let arg_tms, result_sz, other_input_sz, indexed_arg, extract_bounds =
        match head.n, args_e with
        | Tm_fvar fv, [_;(sz_arg, _);_] when
            (is_lid_in fv indexed_bv_primitives &&
             isInteger sz_arg) ->
                let index = getInteger sz_arg in
                let result_sz =
                  if S.fv_eq_lid fv Const.bv_repeat_lid then sz * index else sz + index
                in
                (List.tail (List.tail args_e), result_sz, None, Some index, None)
        | Tm_fvar fv, [_; arg; (i_arg, _); (j_arg, _)] when
            S.fv_eq_lid fv Const.bv_extract_lid ->
            let i, j = getInteger i_arg, getInteger j_arg in
            ([arg], i - j + 1, None, None, Some (i, j))
        | Tm_fvar fv, [_;(other_sz, _);a;b] when
            S.fv_eq_lid fv Const.bv_concat_lid ->
            let other_sz = getInteger other_sz in
            ([a;b], sz + other_sz, Some other_sz, None, None)
        | Tm_fvar fv, _ when S.fv_eq_lid fv Const.bv_comp_lid ->
            (List.tail args_e, 1, None, None, None)
        | _  -> (List.tail args_e, sz, None, None, None)
    in
    (* Some operations change the bitvector width, so their result boxing
       functions must be declared too. *)
    let sz_decls =
      bv_size_decls sz
      @ (match other_input_sz with | Some n -> bv_size_decls n | None -> [])
      @ (if result_sz = sz then [] else bv_size_decls result_sz)
    in
    let arg_tms, decls = encode_args arg_tms env in
    let head_fv =
        match head.n with
        | Tm_fvar fv -> fv
        | _ -> failwith "Impossible"
    in
    let unary arg_tms =
        Term.unboxBitVec sz (List.hd arg_tms)
    in
    let unary_arith arg_tms =
        Term.unboxInt (List.hd arg_tms)
    in
    let binary arg_tms =
        Term.unboxBitVec sz (List.hd arg_tms),
        Term.unboxBitVec sz (List.hd (List.tl arg_tms))
    in
    let binary_mixed arg_tms =
        Term.unboxBitVec sz (List.hd arg_tms),
        Term.unboxBitVec (match other_input_sz with | Some n -> n | None -> failwith "impossible")
          (List.hd (List.tl arg_tms))
    in
    let binary_arith arg_tms =
        Term.unboxBitVec sz (List.hd arg_tms),
        Term.unboxInt (List.hd (List.tl arg_tms))
    in
    let mk_bv : ('a -> ML term) -> (list term -> ML 'a) -> (term -> ML term) -> list term -> ML term =
      fun op mk_args resBox ts ->
             op (mk_args ts) |> resBox
    in
    let bv_and  = mk_bv Util.mkBvAnd binary (Term.boxBitVec sz) in
    let bv_xor  = mk_bv Util.mkBvXor binary (Term.boxBitVec sz) in
    let bv_or   = mk_bv Util.mkBvOr binary (Term.boxBitVec sz) in
    let bv_nand = mk_bv Util.mkBvNand binary (Term.boxBitVec sz) in
    let bv_nor  = mk_bv Util.mkBvNor binary (Term.boxBitVec sz) in
    let bv_xnor = mk_bv Util.mkBvXnor binary (Term.boxBitVec sz) in
    let bv_comp = mk_bv Util.mkBvComp binary (Term.boxBitVec 1) in
    let bv_add  = mk_bv Util.mkBvAdd binary (Term.boxBitVec sz) in
    let bv_sub  = mk_bv Util.mkBvSub binary (Term.boxBitVec sz) in
    let bv_shl  = mk_bv (Util.mkBvShl sz) binary_arith (Term.boxBitVec sz) in
    let bv_shr  = mk_bv (Util.mkBvShr sz) binary_arith (Term.boxBitVec sz) in
    let bv_rol  = mk_bv (Util.mkBvRol sz) binary_arith (Term.boxBitVec sz) in
    let bv_ror  = mk_bv (Util.mkBvRor sz) binary_arith (Term.boxBitVec sz) in
    let bv_udiv = mk_bv (Util.mkBvUdiv sz) binary_arith (Term.boxBitVec sz) in
    let bv_mod  = mk_bv (Util.mkBvMod sz) binary_arith (Term.boxBitVec sz) in
    let bv_mul  = mk_bv (Util.mkBvMul sz) binary_arith (Term.boxBitVec sz) in

    // Binary bv_t -> bv_t -> bv_t variants
    let bv_shl' = mk_bv (Util.mkBvShl' sz) binary (Term.boxBitVec sz) in
    let bv_shr' = mk_bv (Util.mkBvShr' sz) binary (Term.boxBitVec sz) in
    let bv_rol' = mk_bv (Util.mkBvRol' sz) binary (Term.boxBitVec sz) in
    let bv_ror' = mk_bv (Util.mkBvRor' sz) binary (Term.boxBitVec sz) in
    let bv_udiv_unsafe = mk_bv (Util.mkBvUdivUnsafe sz) binary (Term.boxBitVec sz) in
    let bv_mod_unsafe  = mk_bv (Util.mkBvModUnsafe sz) binary (Term.boxBitVec sz) in
    let bv_mul' = mk_bv (Util.mkBvMul' sz) binary (Term.boxBitVec sz) in

    let bv_ult  = mk_bv Util.mkBvUlt binary Term.boxBool in
    let bv_ule  = mk_bv Util.mkBvUle binary Term.boxBool in
    let bv_ugt  = mk_bv Util.mkBvUgt binary Term.boxBool in
    let bv_uge  = mk_bv Util.mkBvUge binary Term.boxBool in
    let bv_slt  = mk_bv Util.mkBvSlt binary Term.boxBool in
    let bv_sle  = mk_bv Util.mkBvSle binary Term.boxBool in
    let bv_sgt  = mk_bv Util.mkBvSgt binary Term.boxBool in
    let bv_sge  = mk_bv Util.mkBvSge binary Term.boxBool in
    let bv_sdiv = mk_bv Util.mkBvSdiv binary (Term.boxBitVec sz) in
    let bv_srem = mk_bv Util.mkBvSrem binary (Term.boxBitVec sz) in
    let bv_smod = mk_bv Util.mkBvSmod binary (Term.boxBitVec sz) in
    let bv_ashr = mk_bv Util.mkBvAshr binary (Term.boxBitVec sz) in
    let bv_nego = mk_bv Util.mkBvNego unary Term.boxBool in
    let bv_uaddo = mk_bv Util.mkBvUaddo binary Term.boxBool in
    let bv_saddo = mk_bv Util.mkBvSaddo binary Term.boxBool in
    let bv_umulo = mk_bv Util.mkBvUmulo binary Term.boxBool in
    let bv_smulo = mk_bv Util.mkBvSmulo binary Term.boxBool in
    let bv_usubo = mk_bv Util.mkBvUsubo binary Term.boxBool in
    let bv_ssubo = mk_bv Util.mkBvSsubo binary Term.boxBool in
    let bv_sdivo = mk_bv Util.mkBvSdivo binary Term.boxBool in
    let bv_concat = mk_bv Util.mkBvConcat binary_mixed (Term.boxBitVec result_sz) in
    let indexed_unary op arg_tms =
      let index = match indexed_arg with | Some x -> x | None -> failwith "impossible" in
      mk_bv (op index) unary (Term.boxBitVec result_sz) arg_tms
    in
    let bv_repeat = indexed_unary Util.mkBvRepeat in
    let bv_uext = indexed_unary Util.mkBvUext in
    let bv_sext = indexed_unary Util.mkBvSext in
    let bv_extract arg_tms =
      let i, j = Some?.v extract_bounds in
      mk_bv (Util.mkBvExtract i j) unary (Term.boxBitVec result_sz) arg_tms
    in
    let bv_not  = mk_bv Util.mkBvNot unary (Term.boxBitVec sz) in
    let bv_neg  = mk_bv Util.mkBvNeg unary (Term.boxBitVec sz) in
    let to_int  = mk_bv Util.mkBvToNat unary Term.boxInt in
    let sbv_to_int = mk_bv Util.mkSBvToInt unary Term.boxInt in
    let bv_to   = mk_bv (Util.mkNatToBv sz) unary_arith (Term.boxBitVec sz) in
    let ops : list (Ident.lident & (list term -> ML term)) =
        [(Const.bv_and_lid, bv_and);
         (Const.bv_xor_lid, bv_xor);
         (Const.bv_or_lid, bv_or);
         (Const.bv_nand_lid, bv_nand);
         (Const.bv_nor_lid, bv_nor);
         (Const.bv_xnor_lid, bv_xnor);
         (Const.bv_comp_lid, bv_comp);
         (Const.bv_add_lid, bv_add);
         (Const.bv_sub_lid, bv_sub);
         (Const.bv_shift_left_lid, bv_shl);
         (Const.bv_shift_right_lid, bv_shr);
         (Const.bv_rotate_left_lid, bv_rol);
         (Const.bv_rotate_right_lid, bv_ror);
         (Const.bv_udiv_lid, bv_udiv);
         (Const.bv_mod_lid, bv_mod);
         (Const.bv_mul_lid, bv_mul);
         (Const.bv_shift_left'_lid, bv_shl');
         (Const.bv_shift_right'_lid, bv_shr');
         (Const.bv_rotate_left'_lid, bv_rol');
         (Const.bv_rotate_right'_lid, bv_ror');
         (Const.bv_udiv_unsafe_lid, bv_udiv_unsafe);
         (Const.bv_mod_unsafe_lid, bv_mod_unsafe);
         (Const.bv_mul'_lid, bv_mul');
         (Const.bv_ult_lid, bv_ult);
         (Const.bv_ule_lid, bv_ule);
         (Const.bv_ugt_lid, bv_ugt);
         (Const.bv_uge_lid, bv_uge);
         (Const.bv_slt_lid, bv_slt);
         (Const.bv_sle_lid, bv_sle);
         (Const.bv_sgt_lid, bv_sgt);
         (Const.bv_sge_lid, bv_sge);
         (Const.bv_sdiv_lid, bv_sdiv);
         (Const.bv_srem_lid, bv_srem);
         (Const.bv_smod_lid, bv_smod);
         (Const.bv_ashr_lid, bv_ashr);
         (Const.bv_nego_lid, bv_nego);
         (Const.bv_uaddo_lid, bv_uaddo);
         (Const.bv_saddo_lid, bv_saddo);
         (Const.bv_umulo_lid, bv_umulo);
         (Const.bv_smulo_lid, bv_smulo);
         (Const.bv_usubo_lid, bv_usubo);
         (Const.bv_ssubo_lid, bv_ssubo);
         (Const.bv_sdivo_lid, bv_sdivo);
         (Const.bv_concat_lid, bv_concat);
         (Const.bv_repeat_lid, bv_repeat);
         (Const.bv_not_lid, bv_not);
         (Const.bv_neg_lid, bv_neg);
         (Const.bv_uext_lid, bv_uext);
         (Const.bv_sext_lid, bv_sext);
         (Const.bv_extract_lid, bv_extract);
         (Const.bv_to_nat_lid, to_int);
         (Const.sbv_to_int_lid, sbv_to_int);
         (Const.nat_to_bv_lid, bv_to)]
    in
    let _, op =
        List.tryFind (fun (l, _) -> S.fv_eq_lid head_fv l) ops |>
        Some?.v
    in
    op arg_tms, sz_decls @ decls

and encode_deeply_embedded_quantifier (t:S.term) (env:env_t) : ML (term & decls_t) =
    let env = {env with encoding_quantifier=true} in
    let tm, decls = encode_term t env in
    let vars = Term.free_variables tm in
    let valid_tm = mk_Valid tm in
    let key = mkForall t.pos ([], vars, valid_tm) in
    let tkey_hash = hash_of_term key in
    match tm with
    | App _ [(FreeV _); (FreeV _)] _ ->
      FStarC.Errors.log_issue t Errors.Warning_QuantifierWithoutPattern
        "Not encoding deeply embedded, unguarded quantifier to SMT";
      tm, decls

    | _ ->
      let phi, decls' = encode_formula t env in
      let interp =
              match vars with
              | [] -> mkIff(mk_Valid tm, phi)
              | _ -> mkForall t.pos ([[valid_tm]], vars, mkIff(mk_Valid tm, phi))
      in
      let ax = mkAssume(interp,
                              Some "Interpretation of deeply embedded quantifier",
                              "l_quant_interp_" ^ (BU.digest_of_string tkey_hash)) in
      tm, decls@decls'@(mk_decls "" tkey_hash [ax] (decls@decls'))

(*
 * AR: no hashconsing in this function now
 *     it returns a list of decls blocks that may be duplicate
 *       for example, for two occurrences of x:int{x > 2}
 *     deduplication of these happens in Encode.fs
 *       just before giving the decls to Z3 (see Encode.fs.recover_caching_and_update_env)
 *)
and encode_term (t:typ) (env:env_t) : ML (term         (* encoding of t, expects t to be in normal form already *)
                                     & decls_t)     (* top-level declarations to be emitted (for shared representations of existentially bound terms *) =

    def_check_scoped t.pos "encode_term" env.tcenv t;
    let t = SS.compress t in
    let t0 = t in
    if !dbg_SMTEncoding
    then Format.print2 "(%s)   %s\n" (tag_of t) (show t);
    match t.n with
      | Tm_delayed  _
      | Tm_unknown    ->
        failwith (Format.fmt3 "(%s) Impossible: %s\n%s\n"
                             (Range.string_of_range <| t.pos)
                             (tag_of t)
                             (show t))

      // The unfolding of this value is also the unfolding of other values, so
      // all that we can say about it is its type (#5097).
      | Tm_lazy i when not (lazy_is_complete i.lkind) ->
        let f = varops.fresh env.current_module_name "Tm_lazy" in
        let tm = mkApp (f, []) in
        let ty, decls = encode_term i.ltyp env in
        let typing = Util.mkAssume (mk_HasType tm ty, Some "Embedded value typing", "typing_" ^ f) in
        tm, decls @ mk_decls_trivial [Term.DeclFun f [] Term_sort (Some "Embedded value"); typing]

      | Tm_lazy i ->
        let e = U.unfold_lazy i in
        if !dbg_SMTEncoding then
            Format.print2 ">> Unfolded (%s) ~> (%s)\n" (show t)
                                                   (show e);
        encode_term e env

      | Tm_bvar x ->
        failwith (Format.fmt1 "Impossible: locally nameless; got %s" (show x))

      | Tm_ascribed {tm=t; asc=(k,_,_)} ->
        if (match k with Inl t -> U.is_unit t | _ -> false)
        then Term.mk_Term_unit, []
        else encode_term t env

      | Tm_quoted (qt, qi) ->
        encode_quotation qt qi t.pos env

      | Tm_meta {tm=t; meta=Meta_pattern _} ->
        encode_term t ({env with encoding_quantifier=false})

      | Tm_meta {tm=t} ->
        encode_term t env

      | Tm_name x ->
        let t = lookup_term_var env x in
        t, []

      | Tm_type u ->
        mk_Term_type (encode_universe u), []

      | Tm_uinst({n=Tm_fvar fv}, _)
        when S.fv_eq_lid fv Const.lex_t_lid ->         
        //lex_t is primitive        
        mk_lex_t, []

      | Tm_uinst({n=Tm_fvar fv}, _)
        when S.fv_eq_lid fv Const.lextop_lid ->
        //lex top is primitive
        mk_LexTop, []

      | Tm_fvar v
      | Tm_uinst({n=Tm_fvar v}, _) ->
        let us = 
          match t.n with
          | Tm_fvar _ -> []
          | Tm_uinst(_, us) -> us
        in
        let encode_freev () =
          let us = List.map encode_universe us in
          let fvb = lookup_free_var_name env v.fv_name in
          let tok = lookup_free_var env v.fv_name in
          let is_nullary, tok =
            match tok, us with
            | FreeV _, _::_ -> 
              failwith "Impossible: Universe applications on nullary symbol"
            (* This is a pretty ugly pattern match to rewrite applications of universe-polymorphic 
               fuel-instrumented, partially applied recursive functions.
               
               In particular, if one writes something like

               let rec length (a:Type u#a) : list a -> nat = function
                | [] -> 0
                | _ :: tl -> 1 + length u#a a tl

               Then the "natural" arity of length is taken to be 1 rather than 2
               And the recursive application of (length u#a a tl) is translated as
               an over-application of length.

               It appears in the environment already instrumented by fuel, but it
               needs a universe application first. This hack here permutes that fuel
               and universe application to the right place.

               We should find a better way to do this! *)
            | App (Var "ApplyTF") [(FreeV (FV tok _ _)); fuel] _, us
            | App (Var "ApplyTF") [(App (Var tok) [] _); fuel] _, us -> // when Some? fvb.needs_universe_instantiations -> 
              true, mkApp("ApplyTF", [mkApp (tok, us); fuel])
            | App op (_::_) _, _::_ ->
              failwith (Format.fmt1 "Impossible: Universe applications cannot be curried: head is %s" (show tok))
            | FreeV _, [] -> 
              true, tok
            | App op [] _, us ->
              true, App op us (range_of_term tok)
            | App op ts _, [] -> 
              false, tok
          in
          let tkey_hash = Term.hash_of_term tok in
          let aux_decls, sym_name =
               if fvb.smt_arity > 0 && is_nullary
               then begin
                //kick partial application axioms if arity > 0; see #613
                //and if the head symbol is just a variable
                //rather than maybe a fuel-instrumented name (cf. #1433)
                match kick_partial_app fvb with
                | None -> [], ""
                | Some kpa ->
                  let sym_name = "@kick_partial_app_" ^ (BU.digest_of_string tkey_hash) in  //the '@' retains this for hints
                  [Util.mkAssume(kpa,
                                 Some "kick_partial_app",
                                 sym_name)], sym_name
               end
               else [], "" 
          in
          tok, (if aux_decls = []
                then ([] |> mk_decls_trivial)
                else mk_decls sym_name tkey_hash aux_decls [])
        in
        if head_redex env t
        then match maybe_whnf env t with
             | None -> encode_freev()
             | Some t -> encode_term t env
        else encode_freev ()

      | Tm_constant c ->
        encode_const c env

      | Tm_arrow _ ->
        (* One arrow *node* only: the encoded arity (and the IsTotFun
           partial-application axioms below) must match the arity that
           curried_arrow_formals_comp assigns to the head symbol. *)
        let module_name = env.current_module_name in
        let binders, res = U.arrow_node_formals_comp t in
        if  (env.encode_non_total_function_typ
             && U.is_pure_or_ghost_comp res)
             || U.is_tot_or_gtot_comp res
        then 
             let t0_univ = env.tcenv.universe_of env.tcenv t0 in
             let vars, guards_l, env', decls, bvs = encode_binders None binders env in
             let fsym = mk_fv (varops.fresh module_name "f", Term_sort) in
             let f = mkFreeV  fsym in
             let app = mk_Apply f vars in
             let tcenv_bs = { env'.tcenv with admit=true } in
             let pre_opt, res_t = TcUtil.pure_or_ghost_pre_and_post tcenv_bs res in
             let res_pred, decls' = encode_term_pred None res_t env' app in
             let guards, guard_decls = match pre_opt with
                | None -> mk_and_l guards_l, []
                | Some pre ->
                  let guard, decls0 = encode_formula pre env' in
                  mk_and_l (guard::guards_l), decls0  in
             //AR: promote ghost to pure for non-informative types
             let is_pure = res |> N.maybe_ghost_to_pure env.tcenv |> U.is_pure_comp in
             //cf. Bug #1750
             //We need to distinguish pure and ghost functions in the encoding
             //both in hash consing, producing different type constructors for them.
             //Tot functions get an additional predicate IsTotFun in their interpretation
             let t_interp =
                 mkForall t.pos
                          ([[app]],
                            vars,
                              mkImp(guards, res_pred))
             in

             (*
              * AR/NS: For an arrow like int -> int -> int -> GTot int, t_interp is of the form:
              *     forall x0.
              *           HasType x0 (int -> int -> int -> GTot int)
              *          <==>
              *           (forall (x1:int) (x2:int) (x3:int).
              *             HasType (ApplyTT (ApplyTT (ApplyTT (x0 x1)) x2) x3) int)
              *          /\ IsTotFun x0
              *          /\ (forall x1. IsTotFun (ApplyTT x0 x1)
              *          /\ (forall x1. InFunDomain x0 x1 <==> x1:int) /\ ... (see funDomain_axioms)
              *
              *   I.e, we add IsTotFun axioms for every total partial application.
              *   Importantly, in the example above, the axiom is omitted for
              *   (x0 x1 x2 : int -> GTot int), since this function is not total
              *)


             //finally add the IsTotFun for the function term itself
             let t_interp =
                 let tot_fun_axioms = isTotFun_axioms t.pos f [] vars guards_l is_pure in
                 mkAnd (mkAnd (t_interp, tot_fun_axioms),
                        funDomain_axioms t.pos f [] vars guards_l)
             in
             let tkey_body =
              // The key for hash-consing is t_interp,
              // in a conjunction together with the universes of the binders and the function.
              // We will compute the closure variables cvars as the set of free variables of this formula.
              // To get somewhat stable hashes, we need to make sure that the
              // universe parameters appear in a stable order.
              // The first occurrence (left-to-right) counts, so we start with the universes of the binders
              // and add the function universe at the end (which is a max, with sometimes unpredictable argument order).
              let rec add_bv_sorts bvs acc : ML _ =
                match bvs with
                | bv::bvs ->
                  add_bv_sorts bvs (mkAnd (acc, mk_Term_type (encode_universe (env'.tcenv.universe_of env'.tcenv bv.sort))))
                | _ -> acc
                in
              let tkey_body = t_interp in
              let tkey_body = add_bv_sorts bvs t_interp in
              let tkey_body = mkAnd (tkey_body, mk_Term_type (encode_universe t0_univ)) in
              tkey_body in
             let cvars =
               let cvars = 
                 Term.free_variables tkey_body
                 |> List.filter (fun x -> fv_name x <> fv_name fsym)
               in
               BU.remove_dups fv_eq cvars
             in
             let tkey =
               mkForall t.pos ([], fsym::cvars, t_interp)
             in
             let prefix =
               if is_pure
               then "Tm_arrow_"
               else "Tm_ghost_arrow_"
             in
             let tkey_hash =
               prefix ^ hash_of_term tkey in
             let tsym =
               prefix ^ BU.digest_of_string tkey_hash
             in
             // BU.print4 "%s: Adding univ_vars %s to %s, encoding of %s\n"
             //     ((FStar.Errors.(error_context.get())) |> String.concat ">\n")
             //     (List.map (fun x -> fv_name (fst x)) univ_vars |> String.concat ", ")
             //     (tsym)
             //     (Print.term_to_string t);
             
             let cvar_sorts = List.map fv_sort cvars in
             let caption =
                 if Options.log_queries()
                 then Some (BU.replace_char (N.term_to_string env.tcenv t0) '\n' ' ')
                 else None in

             let tdecl = Term.DeclFun tsym cvar_sorts Term_sort caption in

             let t = mkApp(tsym, List.map mkFreeV cvars) in //arity ok
             let t_has_kind = 
               let u = encode_universe t0_univ in
               mk_HasType t (mk_Term_type u) 
             in //NS: REVIEW! Can we give it a more precise universe

             let k_assumption =
             let a_name = "kinding_"^tsym in
             Util.mkAssume (mkForall t0.pos ([[t_has_kind]], cvars, t_has_kind), Some a_name, a_name) in

             let f_has_t = mk_HasType f t in
             let f_has_t_z = mk_HasTypeZ f t in
             let pre_typing =
               let a_name = "pre_typing_"^tsym in
               Util.mkAssume(mkForall_fuel module_name t0.pos ([[f_has_t]], fsym::cvars,
                             mkImp(f_has_t, mk_tester "Tm_arrow" (mk_PreType f))),
                             Some "pretyping",
                             module_name ^ "_" ^ a_name)
             in
             let t_interp =
                 let a_name = "interpretation_"^tsym in
                 Util.mkAssume(mkForall t0.pos ([[f_has_t_z]],
                                                fsym::cvars,
                                                 mkIff (f_has_t_z, t_interp)),
                               Some a_name,
                               module_name ^ "_" ^ a_name)
             in
             let t_decls = [tdecl; k_assumption; pre_typing; t_interp] in
             t, decls@decls'@guard_decls@(mk_decls tsym tkey_hash t_decls (decls@decls'@guard_decls))

        else
             (*
              * AR: compute a hash for the Non total arrow,
              *       that we will use in the name of the arrow
              *       so that we can get some hashconsing
              *)
             let tkey_hash =
               (*
                * AR: any decls computed here are ignored
                *     we encode terms in this let-scope just to compute a hash
                *)
               let vars, guards_l, env_bs, _, _ = encode_binders None binders env in
               let c = res in
               let ct, _ = encode_term (c |> U.comp_result) env_bs in
               let tkey = mkForall t.pos
                 ([], vars, mk_and_l (guards_l@[ct])) in
               let tkey_hash = "Non_total_Tm_arrow" ^ (hash_of_term tkey) ^ "@Effect=" ^
                 (c |> U.comp_effect_name |> string_of_lid) in
               BU.digest_of_string tkey_hash
             in

             let tsym = "Non_total_Tm_arrow_" ^ tkey_hash in
             (* [tsym] has no universe arguments *)
             let universe =
               let u = env.tcenv.universe_of env.tcenv t0 in
               let ut = U.type_with_u u in
               if is_empty (Free.univnames ut) && is_empty (Free.univs ut)
               then encode_universe u
               else mk_U_unknown
             in
             (* We need to compute all free variables of this arrow
             expression and parametrize the encoding wrt to them. See
             issue #3028 *)
             let env0 = env in
             let fstar_fvs, (env, fv_decls, fv_vars, fv_tms, fv_guards) =
               let fvs = Free.names t0 |> elems in

               let getfreeV (t:term) : ML fv =
                 match t with
                 | FreeV fv -> fv
                 | _ -> failwith "Impossible: getfreeV: gen_term_var should always returns a FreeV"
               in

               fvs,
               List.fold_left (fun (env, decls, vars, tms, guards) bv ->
                   (* Get the sort from the environment, do not trust .sort field *)
                   let (sort, _) = Env.lookup_bv env.tcenv bv in
                   (* Generate a fresh SMT variable for this bv *)
                   let sym, smt_tm, env = gen_term_var env bv in
                   let fv = getfreeV smt_tm in
                   (* Generate typing predicate for it at the sort type *)
                   let guard, decls' = encode_term_pred None (norm env sort) env smt_tm in
                   (env, decls'@decls, fv::vars, smt_tm::tms, guard::guards)
               ) (env, [], [], [], []) fvs
             in
             (* Putting in "correct" order... but does it matter? *)
             let fv_decls = List.rev fv_decls in
             let fv_vars = List.rev fv_vars in
             let fv_tms = List.rev fv_tms in
             let fv_guards = List.rev fv_guards in

             let arg_sorts = List.map (fun _ -> Term_sort) fv_tms in
             let tdecl = Term.DeclFun tsym arg_sorts Term_sort None in
             let tapp = mkApp(tsym, fv_tms) in
             let t_kinding =
                let a_name = "non_total_function_typing_" ^tsym in
                (* We generate:
                   forall v1 .. vn, (v1 hasType t1 /\ ... vn hasType tn) ==> tapp hasType Type *)
                (* NB: we use the conlusion (HasType tapp Type) as the pattern. Though Z3
                will probably pick the same one if left empty. *)
                let concl = mk_HasType tapp (mk_Term_type universe) in
                let body = mkImp (mk_and_l fv_guards, concl) in
                (* We furthermore must close over any variable that is
                still free in the axiom. This can happen since the types
                of the fvs we are closing over above may not be closed
                in the current env.  In particular, the guard of a
                type-valued variable is [HasType v (Tm_type u)], whose
                universe [u] occurs *only* in the guard.

                Such a variable must occur in the trigger as well, or Z3
                instantiates the axiom over the cross product of every term of
                that sort in the E-graph -- for a three-argument non-total
                arrow this was observed to account for 99% of all quantifier
                instantiations of a query.  So the guards join the conclusion
                in a multi-pattern, which determines every bound variable. *)
                let svars = Term.free_variables (mkForall t0.pos ([], fv_vars, body)) in
                let pat = if Cons? svars then concl::fv_guards else [concl] in
                let axiom = mkForall t0.pos ([pat], fv_vars@svars, body) in
                Util.mkAssume (axiom, Some "Typing for non-total arrows", a_name)
             in

             (* The axiom above is generated over a universal quantification of
             the free variables, but the actual encoding of this instance of the
             arrow is applied to (the encoding of) the actual free variables at
             this point. *)

             let tapp_concrete = mkApp(tsym, List.map (lookup_term_var env0) fstar_fvs) in
             tapp_concrete, fv_decls @ mk_decls tsym tkey_hash [tdecl ; t_kinding ] []

      | Tm_refine _ ->
        let x, f, t0_univ =
          let steps = [
            Env.Weak;
            Env.HNF
          ] in
          match normalize_refinement steps env.tcenv t0 with
          | {n=Tm_refine {b=x; phi=f}} ->
            let b, f = SS.open_term [S.mk_binder x] f in
            (List.hd b).binder_bv, f,
            env.tcenv.universe_of env.tcenv t0 
          | _ -> failwith "impossible"
        in

        let base_t, decls = encode_term x.sort env in
        let x, xtm, env' = gen_term_var env x in
        let refinement, decls' = encode_formula f env' in
        let universe = encode_universe t0_univ in
        
        let fsym, fterm = fresh_fvar env.current_module_name "f" Fuel_sort in

        let tm_has_type_with_fuel = mk_HasTypeWithFuel (Some fterm) xtm base_t in

        (* `encoding` includes `x.sort` via `tm_has_type_with_fuel` *)
        let encoding = mkAnd(tm_has_type_with_fuel, refinement) in

        //earlier we used to get cvars from encoding
        //but mkAnd is optimized and when refinement is False, it returns False
        //in that case, cvars was turning out to be empty, resulting in non well-formed encoding (e.g. of hasEq, since free variables of base_t are not captured in cvars)
        //to get around that, computing cvars separately from the components of the encoding variable
        let cvars = BU.remove_dups fv_eq (Term.free_variables refinement @ Term.free_variables tm_has_type_with_fuel) in
        let cvars = cvars |> List.filter (fun y -> fv_name y <> x && fv_name y <> fsym) in
        let cvars = 
          let univ_vars = List.map encode_univ_name (FlatSet.elems (Free.univnames t `FlatSet.union` Free.univnames (U.type_with_u t0_univ))) in
          let cvars = List.map fst univ_vars @ cvars in
          BU.remove_dups fv_eq cvars
        in
        let xfv = mk_fv (x, Term_sort) in
        let ffv = mk_fv (fsym, Fuel_sort) in
        let tkey = mkForall t0.pos ([], ffv::xfv::cvars, encoding) in
        let tkey_hash = Term.hash_of_term tkey in

        if !dbg_SMTEncoding
        then Format.print3 "Encoding Tm_refine %s with tkey_hash %s and digest %s\n"
               (show f) tkey_hash (BU.digest_of_string tkey_hash)
        else ();

        let tsym = "Tm_refine_" ^ (BU.digest_of_string tkey_hash) in
        let cvar_sorts = List.map fv_sort cvars in
        let tdecl = Term.DeclFun tsym cvar_sorts Term_sort None in
        let t = mkApp(tsym, List.map mkFreeV cvars) in

        let x_has_base_t = mk_HasType xtm base_t in
        let x_has_t = mk_HasTypeWithFuel (Some fterm) xtm t in
        let t_has_kind = mk_HasType t (mk_Term_type universe) in

        //add hasEq axiom for this refinement type
        let t_haseq_base = mk_haseq universe base_t in
        let t_haseq_ref = mk_haseq universe t in

        let t_haseq =
          Util.mkAssume(mkForall t0.pos 
                                 ([[t_haseq_ref]], cvars, (mkIff (t_haseq_ref, t_haseq_base))),
                                 Some ("haseq for " ^ tsym),
                                 "haseq" ^ tsym) 
        in
        let t_kinding =
          //TODO: guard by typing of cvars?; not necessary since we have pattern-guarded
          Util.mkAssume(mkForall t0.pos ([[t_has_kind]], cvars, t_has_kind),
                        Some "refinement kinding",
                        "refinement_kinding_" ^tsym)
        in
        let t_interp =
          Util.mkAssume(mkForall t0.pos ([[x_has_t]], ffv::xfv::cvars, mkIff(x_has_t, encoding)),
                        Some "refinement_interpretation",
                        "refinement_interpretation_"^tsym)
        in
        let t_decls = [tdecl;
                       t_kinding;
                       t_interp;
                       t_haseq]
        in
        t, decls@decls'@mk_decls tsym tkey_hash t_decls (decls@decls')

      | Tm_uvar (uv, _) ->
        let ttm = mk_Term_uvar (Unionfind.uvar_id uv.ctx_uvar_head) in
        let t_has_k, decls = encode_term_pred None (U.ctx_uvar_typ uv) env ttm in //TODO: skip encoding this if it has already been encoded before
        let d =
            Util.mkAssume(t_has_k,
                          Some "Uvar typing",
                          varops.mk_unique
                            (Format.fmt1 "uvar_typing_%s"
                                        (show
                                            (Unionfind.uvar_id uv.ctx_uvar_head))))
        in
        ttm, decls@([d] |> mk_decls_trivial)

      | Tm_app _ ->
        let head, args_e = U.head_and_args_full t0 in
        let head, args_e =
          if head_redex env head
          then match maybe_whnf env t0 with
               | None -> head, args_e
               | Some t -> U.head_and_args_full t
          else head, args_e
        in
        begin
        match (SS.compress head).n, args_e with
        | _ when is_arithmetic_primitive head args_e ->
            encode_arith_term env head args_e

        | _ when is_BitVector_primitive head args_e ->
            encode_BitVector_term env head args_e

        | Tm_fvar fv, [(arg, _)]
            when
             S.fv_eq_lid fv Const.squash_lid
              && Some? (Syntax.Formula.destruct_typ_as_formula arg) ->
          let dummy = S.new_bv None t_unit in
          let t = U.refine dummy arg in (* so that `squash f`, when f is a formula, benefits from shallow embedding *)
          encode_term t env

        | Tm_fvar fv, [(_r, _); (_msg, _); (phi, _)]
        | Tm_uinst({n=Tm_fvar fv}, _), [(_r, _); (_msg, _); (phi, _)]
            when S.fv_eq_lid fv Const.labeled_lid ->
          (* [labeled r msg phi] is definitionally [phi]; the label only means
             anything in goal position, where encode_formula turns it into a
             Labeled node. Encode it transparently here, so that a hypothesis of
             type [squash (labeled r msg phi)] -- which is what a [requires]
             carrying a label desugars to -- is still usable: [labeled] is
             irreducible, so the solver has no equation for it. *)
          encode_term phi env

        | Tm_fvar fv, _
        | Tm_uinst({n=Tm_fvar fv}, _), _
            when (not env.encoding_quantifier)
              && (S.fv_eq_lid fv Const.forall_lid
              ||  S.fv_eq_lid fv Const.exists_lid) ->
          encode_deeply_embedded_quantifier t0 env

        | Tm_uinst({n=Tm_fvar fv}, _), [(v0, _) ; (v1, _); (v2, _)]
        | Tm_fvar fv,  [(v0, _); (v1, _); (v2, _)]
            when S.fv_eq_lid fv Const.lexcons_lid ->
            //lex cons is primitive
            let v0, decls0 = encode_term v0 env in
            let v1, decls1 = encode_term v1 env in
            let v2, decls2 = encode_term v2 env in
            mk_LexCons v0 v1 v2, decls0@decls1@decls2

        | Tm_constant Const_range_of, [(arg, _)] ->
            encode_const (Const_range arg.pos) env

        | Tm_constant Const_set_range_of, [(arg, _); (rng, _)] ->
            encode_term arg env

        | Tm_constant (Const_reify lopt), _ ->
          let fallback () =
            let fvs = Free.names t0 |> elems in
            let univ_fvs, univ_terms = Free.univnames t0 |> elems |> List.map encode_univ_name |> List.unzip in
            let f = varops.fresh env.current_module_name "Tm_reify" in
            let decl =
              Term.DeclFun f (List.map fv_sort univ_fvs @ List.map (fun _ -> Term_sort) fvs) Term_sort (Some "Imprecise reify") in
            mkApp (f, univ_terms @ List.map (lookup_term_var env) fvs), [decl] |> mk_decls_trivial in

          fallback ()

        | Tm_constant (Const_reflect _), [(arg, _)] ->
            encode_term arg env

        | Tm_fvar fv, [_; (phi, _)]
        | Tm_uinst ({n=Tm_fvar fv}, _), [_; (phi, _)]
          when S.fv_eq_lid fv Const.by_tactic_lid ->
          encode_term phi env

        | Tm_fvar fv, [_; _; (phi, _)]
        | Tm_uinst ({n=Tm_fvar fv}, _), [_; _; (phi, _)]
          when S.fv_eq_lid fv Const.rewrite_by_tactic_lid ->
          encode_term phi env

        | _ ->
            let args, decls = encode_args args_e env in

            let encode_partial_app (ht_opt:option (S.typ & S.binders & S.comp)) =
                let smt_head, decls' = encode_term head env in
                let app_tm = mk_Apply_args smt_head args in
                match ht_opt with
                | _ when 1=1 -> app_tm, decls@decls' //NS: Intentionally using a default case here to disable the axiom below
                | Some (head_type, formals, c) ->
                    if !dbg_PartialApp
                    then Format.print5 "Encoding partial application:\n\thead=%s\n\thead_type=%s\n\tformals=%s\n\tcomp=%s\n\tactual args=%s\n"
                             (show head)
                             (show head_type)
                             (show formals)
                             (show c)
                             (show args_e);
                    let formals, rest = BU.first_N (List.length args_e) formals in
                    let subst = List.map2 (fun ({binder_bv=bv}) (a, _) -> Syntax.NT(bv, a)) formals args_e in
                    let ty = U.arrow rest c |> SS.subst subst in
                    if !dbg_PartialApp
                    then Format.print1 "Encoding partial application, after subst:\n\tty=%s\n"
                            (show ty);
                    let vars, pattern, has_type, decls'' =
                      let t_hyps, decls =
                        List.fold_left2 (fun (t_hyps, decls) ({binder_bv=bv}) e ->
                          let t = SS.subst subst bv.sort in
                          let t_hyp, decls' = encode_term_pred None t env e in
                          if !dbg_PartialApp
                          then Format.print2 "Encoded typing hypothesis for %s ... got %s\n"
                                         (show t)
                                         (Term.print_smt_term t_hyp);
                          t_hyp::t_hyps, decls@decls')
                        ([], [])
                        formals
                        args
                      in
                      let t_head_hyp, decls' =
                        match smt_head with
                        | FreeV _ ->
                          encode_term_pred None head_type env smt_head
                        | _ ->
                          mkTrue, []
                      in
                      let hyp = Term.mk_and_l (t_head_hyp::t_hyps) in
                      let has_type_conclusion, decls'' =
                          encode_term_pred None ty env app_tm
                      in
                      let has_type = mkImp (hyp, has_type_conclusion) in
                      let cvars = Term.free_variables has_type in
                      let app_tm_vars = Term.free_variables app_tm in
                      let pattern, vars =
                        if Term.fvs_subset_of cvars app_tm_vars
                        then [app_tm], app_tm_vars
                        else if Term.fvs_subset_of cvars (Term.free_variables has_type_conclusion)
                        then [has_type_conclusion], cvars
                        else begin
                          Errors.log_issue t0 Errors.Warning_SMTPatternIllFormed
                             (Format.fmt1 "No SMT pattern for partial application %s" (show t0));
                          [], cvars //no pattern!
                        end
                      in
                      vars,
                      pattern,
                      has_type,
                      decls@decls'@decls''
                    in
                    if !dbg_PartialApp
                    then Format.print1 "Encoding partial application, after SMT encoded predicate:\n\t=%s\n"
                            (Term.print_smt_term has_type);
                    let tkey_hash = Term.hash_of_term app_tm in
                    let e_typing = Util.mkAssume(mkForall t0.pos ([pattern], vars, has_type),
                                                Some "Partial app typing",
                                                ("partial_app_typing_" ^
                                                 (BU.digest_of_string (Term.hash_of_term app_tm)))) in
                    app_tm, decls@decls'@decls''@(mk_decls "" tkey_hash [e_typing] (decls@decls'@decls''))
                | None -> failwith "impossible"
            in

            let encode_full_app fv univs =
                let fname, fuel_args, arity = lookup_free_var_sym env fv in
                // BU.print5 "Encoding %s with arity %s applied to %s fuel args, %s univs, and %s args\n"
                //           (match fname with
                //            | Inl (Var s) -> s
                //            | Inr tm -> Term.print_smt_term tm)
                //           (string_of_int arity)
                //           (string_of_int (List.length fuel_args))
                //           (string_of_int (List.length univs))
                //           (string_of_int (List.length args));
                let arity = arity + List.length univs in
                let all_args = fuel_args@univs@args in
                if List.length all_args < arity
                then
                  (* The head's declared SMT arity comes from the arrow spine
                     of its fully normalized type, or from an [smt_arity]
                     attribute, so an application can legitimately present
                     fewer arguments than that arity. Fall back to a curried
                     application through the token, which is sound (if less
                     complete) rather than crashing. *)
                  encode_partial_app None
                else
                  let tm = maybe_curry_app t0.pos fname arity all_args in
                  tm, decls
            in

            let head = SS.compress head in

            let head_type =
                match head.n with
                | Tm_uinst({n=Tm_name x}, _)
                | Tm_name x -> Some x.sort
                | Tm_uinst({n=Tm_fvar fv}, _)
                | Tm_fvar fv -> Some (Env.lookup_lid env.tcenv fv.fv_name |> fst |> snd)
                | Tm_ascribed {asc=(Inl t, _, _)} -> Some t
                | Tm_ascribed {asc=(Inr c, _, _)} -> Some (U.comp_result c)
                | _ -> None
            in

            match head_type with
            | None -> encode_partial_app None
            | Some head_type ->
                let head_type, formals, c =
                  let head_type = U.unrefine <| normalize_refinement [Env.Weak; Env.HNF] env.tcenv head_type in
                  let formals, c = curried_arrow_formals_comp head_type in
                  if List.length formals < List.length args
                  then let head_type =
                           U.unrefine
                           <| normalize_refinement
                                    [Env.Weak; Env.HNF; Env.UnfoldUntil delta_constant]
                                    env.tcenv
                                    head_type
                       in
                       let formals, c = curried_arrow_formals_comp head_type in
                       head_type, formals, c
                  else head_type, formals, c
                in
                if !dbg_PartialApp
                then Format.print3 "Encoding partial application, head_type = %s, formals = %s, args = %s\n"
                            (show head_type)
                            (show formals)
                            (show args_e);

                begin
                (* [formals] is derived from the head's type, whose arrow spine need
                   not match the arity the symbol was declared with (a projector of
                   a function-typed field, say).  The declared arity is what the
                   symbol's axioms are stated at, so accept it too.  Given more
                   arguments than that, apply the symbol to the first ones and
                   curry the rest: going through the token instead would require
                   proving that the arguments are well-typed, see
                   [name_tok_corr_formula] in FStarC.SMTEncoding.Encode. *)
                let saturates_declared_arity (l:lident) =
                  match FStarC.SMTEncoding.Env.lookup_fvar_binding env l with
                  | Some fvb ->
                    fvb.smt_arity = List.length args
                    || (0 < fvb.smt_arity && fvb.smt_arity < List.length args)
                  | None -> false
                in
                match head.n with
                | Tm_uinst({n=Tm_fvar fv}, us)
                    when (List.length formals = List.length args
                          || saturates_declared_arity fv.fv_name) ->
                  encode_full_app fv.fv_name (List.map encode_universe us)
                | Tm_fvar fv when (List.length formals = List.length args
                                   || saturates_declared_arity fv.fv_name) ->
                  encode_full_app fv.fv_name []
                | _ ->
                    if List.length formals > List.length args
                    then encode_partial_app (Some (head_type, formals, c))
                    else encode_partial_app None
                end

        end

      | Tm_abs _ ->
          let bs, body, lopt = U.abs_formals_maybe_unascribe_body false t in
          let fallback () =
            let arg_sorts, arg_terms =
              (* We need to compute all free variables of this lambda
              expression and parametrize the encoding wrt to them. See
              issue #3028 *)
              let fvs = Free.names t0 |> elems in
              let tms = List.map (lookup_term_var env) fvs in
              (List.map (fun _ -> Term_sort) fvs <: list sort),
              tms
            in
            let f = varops.fresh env.current_module_name "Tm_abs" in
            let decl = Term.DeclFun f arg_sorts Term_sort (Some "Imprecise function encoding") in
            let fv : term = mkFreeV <| mk_fv (f, Term_sort) in
            let fapp = mkApp (f, arg_terms) in
            fapp, [decl] |> mk_decls_trivial
          in

          let is_impure (rc:S.residual_comp) =
            U.is_pure_or_ghost_effect rc.residual_effect |> not
          in

          let codomain_eff rc =
              let res_typ =
                match rc.residual_typ with
                | None ->
                  let t, _, _ =
                      FStarC.TypeChecker.Util.new_implicit_var
                                              "SMTEncoding codomain"
                                              (Env.get_range env.tcenv)
                                              env.tcenv
                                              U.ktype0
                                              false
                                              in
                  t
                | Some t -> t
              in
              if Const.is_tot_lid rc.residual_effect
              then Some (S.mk_Total res_typ)
              else if Const.is_gtot_lid rc.residual_effect
              then Some (S.mk_GTotal res_typ)
              else None
          in

          (* Abstractions built by metaprograms have no residual computation *)
          let lopt =
            match lopt with
            | Some _ -> lopt
            | None -> infer_residual_comp env t bs body
          in

          begin match lopt with
            | None ->
              let open FStarC.Class.PP in
              let open FStarC.Pprint in
              let open FStarC.Errors.Msg in
              //we don't even know if this is a pure function, so give up
              Errors.log_issue t0 Errors.Warning_FunctionLiteralPrecisionLoss [
                prefix 2 1 (text "Losing precision when encoding a function literal:")
                  (pp t0);
                text "Unannotated abstraction in the compiler?"
              ];
              fallback ()

            | Some rc ->
              if is_impure rc && not (is_smt_reifiable_rc env.tcenv rc)
              then fallback() //we know it's not pure; so don't encode it precisely
              else
                let vars, guards, envbody, decls, _ = encode_binders None bs env in
                let body = if is_smt_reifiable_rc env.tcenv rc
                           then TcUtil.norm_reify envbody.tcenv []
                                  (U.mk_reify body (Some rc.residual_effect))
                           else body
                in
                let body_t = body in
                let body, decls' = encode_term body envbody in
                let is_pure = U.is_pure_effect rc.residual_effect in
                let arrow_t_opt, decls'' =
                  match codomain_eff rc with
                  | None   -> None, []
                  | Some c ->
                    let tfun = U.arrow bs c in
                    let t, decls = encode_term tfun env in
                    Some t, decls
                in
                let key_body = mkForall t0.pos ([], vars, mkImp(mk_and_l guards, body)) in
                let cvars = Term.free_variables key_body in
                //adding free variables of the return type also to cvars
                let cvars, key_body =
                  match arrow_t_opt with
                  | None   -> cvars, key_body
                  | Some t ->
                    BU.remove_dups fv_eq (Term.free_variables t @ cvars),
                    mkAnd (key_body, t) (* we make the encoding depend on the type of the abstraction, see #1595 *)
                in
                let tkey = mkForall t0.pos ([], cvars, key_body) in
                let tkey_hash = Term.hash_of_term tkey in
                if !dbg_PartialApp
                then Format.print2 "Checking eta expansion of\n\tvars={%s}\n\tbody=%s\n"
                       (List.map fv_name vars |> String.concat ", ")
                       (print_smt_term body);
                let cvar_sorts = List.map fv_sort cvars in
                let fsym = "Tm_abs_" ^ (BU.digest_of_string tkey_hash) in
                let fdecl = Term.DeclFun fsym cvar_sorts Term_sort None in
                let f = mkApp(fsym, List.map mkFreeV cvars) in //arity ok, since introduced at cvar_sorts (#1383)
                let app = mk_Apply f vars in
                let typing_f =
                  match arrow_t_opt with
                  | None ->
                    let tot_fun_ax =
                      let ax = (isTotFun_axioms t0.pos f [] vars (vars |> List.map (fun _ -> mkTrue)) is_pure) in
                      match cvars with
                      | [] -> ax
                      | _ -> mkForall t0.pos ([[f]], cvars, ax)
                    in
                    let a_name = "tot_fun_"^fsym in
                    [Util.mkAssume(tot_fun_ax, Some a_name, a_name)]
                    //no typing axiom for this lambda, because we don't have enough info
                    //but we at least mark its partial applications as total (cf. #1750)
                  | Some t ->
                    let f_has_t = mk_HasTypeWithFuel None f t in
                    let a_name = "typing_"^fsym in
                    [Util.mkAssume(mkForall t0.pos ([[f]], cvars, f_has_t), Some a_name, a_name)]
                in
                (* Two lambdas are equal when their bodies agree on the domain,
                   so the equation may only be used there. *)
                let interp_f =
                  let a_name = "interpretation_" ^fsym in
                  Util.mkAssume(mkForall t0.pos ([[app]], vars@cvars, mkImp(mk_and_l guards, mkEq(app, body))), Some a_name, a_name)
                in
                (* The elaborator inserts lambdas [fun xs -> g xs] when it
                   cannot tell that two domains are equal. They are
                   restrictions of [g] to another domain, and functions are
                   determined by their domain and their values there. See
                   [restriction_axioms] in the prelude. *)
                let eta_f, decls''' =
                  match eta_contract bs body_t with
                  | None -> [], []
                  | Some g ->
                    let k = n_restricted_binders env bs g in
                    let g, decls''' = encode_term g env in
                    (* The free variables may have any value here, also one
                       outside of their type. Then [g] may be anything, e.g.
                       an integer, while [f] is always a function. So even if
                       [k = 0] we cannot equate them unconditionally. There is
                       no typing axiom for curried partial applications. *)
                    let is_curried_app =
                      match g with
                      | App (Var "ApplyTT") _ _ -> true
                      | _ -> false
                    in
                    let fact =
                      match arrow_t_opt with
                      | Some t when k = 0 && not is_curried_app ->
                        mkImp (mk_HasTypeWithFuel None g t, mkEq (f, g))
                      | _ ->
                        let k = if k = 0 then List.length bs else k in
                        if k <= max_restriction_arity then mk_IsRestriction k f g
                        else mkImp (funDomain_axioms t0.pos g [] vars guards, mkEq (f, g))
                    in
                    let a_name = "eta_"^fsym in
                    [Util.mkAssume(mkForall t0.pos ([[f]], cvars, fact), Some a_name, a_name)],
                    decls'''
                in
                let f_decls = (fdecl::typing_f)@[interp_f]@eta_f in
                let decls = decls@decls'@decls''@decls''' in
                f, decls@(mk_decls fsym tkey_hash f_decls decls)
          end

      // Inr means a top-level name
      | Tm_let {lbs=(_, {lbname=Inr _}::_)} ->
        failwith "Impossible: already handled by encoding of Sig_let"

      // A single non-recursive local let
      | Tm_let {lbs=(false, [{lbname=Inl x; lbtyp=t1; lbdef=e1}]); body=e2} ->
        encode_let x t1 e1 e2 env encode_term

      | Tm_let {lbs=(false, _::_)} ->
        failwith "Impossible: non-recursive let with multiple bindings"

      // A recursive local let. We encode this imprecisely, using an
      // uninterpreted function applied to the free universe and term variables
      // of the term. The symbol is keyed on the term, so that two occurrences
      // of the same inner let rec share a symbol, but can depend on different
      // values of their free variables in the current environment. The key must
      // tell any two distinct terms apart: a hash code would not do (#4562).
      | Tm_let {lbs=(true, _)} ->
        let fvs = Free.names t0 |> elems in
        let univ_fvs, univ_terms = Free.univnames t0 |> elems |> List.map encode_univ_name |> List.unzip in
        let arg_sorts = List.map fv_sort univ_fvs @ List.map (fun _ -> Term_sort) fvs in
        let arg_terms = univ_terms @ List.map (lookup_term_var env) fvs in
        let f, tkey_hash =
          match FStarC.Syntax.TermKey.term_key t0 with
          | Some k ->
            let key = "Tm_inner_let_rec:" ^ k in
            "Tm_inner_let_rec_" ^ BU.digest_of_string key, key
          | None ->
            let f = varops.fresh env.current_module_name "Tm_inner_let_rec" in
            f, f
        in
        let decl = Term.DeclFun f arg_sorts Term_sort (Some "Inner let rec") in
        mkApp (f, arg_terms), mk_decls f tkey_hash [decl] []

      | Tm_let _ ->
        failwith "Impossible: all cases handled above (encode_term)."

      | Tm_match {scrutinee=e; brs=pats} ->
        encode_match e pats mk_Term_unit env encode_term

(* A quotation is encoded as an uninterpreted function applied to its
   antiquotations. The symbol is keyed on the contents, so that we can prove two
   quotations equal only if they are the same down to the source positions, which
   are not part of the view but can be observed with [range_of_term]. In
   particular, the encoding must not be a function of the view alone (#5097). *)
and encode_quotation (qt:S.term) (qi:quoteinfo) (rng:Range.t) (env:env_t) : ML (term & decls_t) =
  let shift, aqs = qi.antiquotations in
  let aqs, decls_aqs = List.map (fun aq -> encode_term aq env) aqs |> List.unzip in
  let decls_aqs = List.flatten decls_aqs in
  let f, key =
    match FStarC.Syntax.TermKey.quoted_term_key qt with
    | Some k ->
      let key = Format.fmt3 "Tm_quoted:%s:%s:%s" (show (List.length aqs)) (show shift) k in
      "Tm_quoted_" ^ BU.digest_of_string key, key
    | None ->
      let f = varops.fresh env.current_module_name "Tm_quoted" in
      f, f
  in
  let decl = Term.DeclFun f (List.map (fun _ -> Term_sort) aqs) Term_sort (Some "Quotation") in
  let ty, decls_ty = encode_term S.t_term env in
  let xs = List.map (fun _ -> fst (fresh_fvar env.current_module_name "x" Term_sort)) aqs
           |> List.map (fun x -> mk_fv (x, Term_sort)) in
  let fxs = mkApp (f, List.map mkFreeV xs) in
  let typing =
    Util.mkAssume (mkForall rng ([[fxs]], xs, mk_HasType fxs ty), Some "Quotation typing", "typing_" ^ f) in
  let view, decls_view =
    (* The view of a quotation with antiquotations is computed by the
       normalizer only. *)
    if Cons? aqs then [], [] else
    let tv = EMB.embed (R.inspect_ln qt) rng None EMB.id_norm_cb in
    let tv, decls_tv = encode_term tv env in
    let x = S.new_bv (Some rng) S.t_term in
    let inspect =
      U.mk_app (RC.refl_constant_term RC.fstar_refl_inspect_ln) [S.as_arg (S.bv_to_name x)] in
    let inspect, decls_inspect = encode_term inspect (push_term_var env x fxs) in
    [Util.mkAssume (mkEq (inspect, tv), Some "Quotation view", "view_" ^ f)], decls_tv @ decls_inspect
  in
  let decls = decls_ty @ decls_view in
  mkApp (f, aqs), decls_aqs @ decls @ mk_decls f key (decl :: typing :: view) decls

and encode_let
    : bv -> typ -> S.term -> S.term -> env_t -> (S.term -> env_t -> ML (term & decls_t))
    -> ML (term & decls_t)
    =
    fun x t1 e1 e2 env encode_body ->
        //setting the use_eq ascription flag to false,
        //  doesn't matter since the flag is irrelevant outside the typechecker
        let ee1, decls1 = encode_term (U.ascribe e1 (Inl t1, None, false)) env in
        let xs, e2 = SS.open_term [S.mk_binder x] e2 in
        let x = (List.hd xs).binder_bv in
        let env' = push_term_var env x ee1 in
        let ee2, decls2 = encode_body e2 env' in
        ee2, decls1@decls2

(* The pattern variables are encoded as variables, returned together with the
   projections of the scrutinee [scr] they stand for. If they were encoded as
   projections, a lambda or a refinement in the branch which mentions a pattern
   variable would have a projection in its body, and would be unrelated to
   the same lambda over any other variable: cf. [Term.free_variables] in the
   encoding of lambdas. *)
and encode_branch_pattern (env:env_t) (scr:term) (b:S.branch)
    : ML (term & S.pat & S.term & env_t & list (bv & fv & term) & decls_t)
    =
    let p, w, br = SS.open_branch b in
    let _, pattern = encode_pat env p in
    let guard = pattern.guard scr in
    let projections = pattern.projections scr in
    let env, pat_vars =
      projections |> List.fold_left (fun (env, pat_vars) (x, t) ->
        let xx, _, env = gen_term_var env x in
        env, (x, mk_fv (xx, Term_sort), t)::pat_vars) (env, [])
    in
    let guard, decls =
        match w with
        | None -> guard, []
        | Some w ->
          let w, decls = encode_term w env in
          mkAnd(guard, instantiate_pattern_vars pat_vars (mkEq(w, Term.boxBool mkTrue))), decls
    in
    guard, p, br, env, pat_vars, decls

and encode_match (e:S.term) (pats:list S.branch) (default_case:term) (env:env_t)
                 (encode_br:S.term -> env_t -> ML (term & decls_t)) : ML (term & decls_t) =
    let scrsym, scr', env = gen_term_var env (S.null_bv (S.mk S.Tm_unknown Range.dummyRange)) in
    let scr, decls = encode_term e env in
    let match_tm, decls =
      let encode_branch b (else_case, decls) =
       let guard, _, br, env, pat_vars, decls2 = encode_branch_pattern env scr' b in
       let br, decls3 = encode_br br env in
       let br = instantiate_pattern_vars pat_vars br in
       mkITE(guard, br, else_case), decls@decls2@decls3
      in
      List.fold_right encode_branch pats (default_case (* default; should be unreachable *), decls)
    in
    mkLet' ([mk_fv (scrsym,Term_sort), scr], match_tm), decls

and encode_pat (env:env_t) (pat:S.pat) : ML (env_t & pattern) =
    if Debug.medium () then Format.print1 "Encoding pattern %s\n" (show pat);
    let vars, pat_term = FStarC.TypeChecker.Util.decorated_pattern_as_term pat in

    let env, vars = vars |> List.fold_left (fun (env, vars) v ->
            let xx, _, env = gen_term_var env v in
            env, (v, mk_fv (xx, Term_sort))::vars) (env, []) in

    let rec mk_guard pat (scrutinee:term) : ML term =
        match pat.v with
        | Pat_var _
        | Pat_dot_term _ -> mkTrue
        | Pat_constant c ->
            let tm, decls = encode_const c env in
            let _ = match decls with _::_ -> failwith "Unexpected encoding of constant pattern" | _ -> () in
            mkEq(scrutinee, tm)
        | Pat_cons(f, _, args) ->
            let is_f =
                let tc_name = Env.typ_of_datacon env.tcenv f.fv_name in
                match Env.datacons_of_typ env.tcenv tc_name with
                | _, [_] -> mkTrue //single constructor type; no need for a test
                | _ -> mk_data_tester env f.fv_name scrutinee
            in
            let sub_term_guards = args |> List.mapi (fun i (arg, _) ->
                let proj = primitive_projector_by_pos env.tcenv f.fv_name i in
                mk_guard arg (mkApp(proj, [scrutinee]))) in //arity ok, primitive projector (#1383)
            mk_and_l (is_f::sub_term_guards)
    in

    let rec mk_projections pat (scrutinee:term) : ML (list (bv & term)) =
        match pat.v with
        | Pat_dot_term _ -> []
        | Pat_var x -> [x, scrutinee]

        | Pat_constant _ -> []

        | Pat_cons(f, _, args) ->
            args
            |> List.mapi (fun i (arg, _) ->
                let proj = primitive_projector_by_pos env.tcenv f.fv_name i in
                mk_projections arg (mkApp(proj, [scrutinee]))) //arity ok, primitive projector (#1383)
            |> List.flatten
    in

    let pat_term () = encode_term pat_term env in

    let pattern = {
            pat_vars=vars;
            pat_term=pat_term;
            guard=mk_guard pat;
            projections=mk_projections pat;
        }  in

    env, pattern

and encode_args (l:args) (env:env_t) : ML (list term & decls_t)  =
    let l, decls = l |> List.fold_left
        (fun (tms, decls) (t, _) -> let t, decls' = encode_term t env in t::tms, decls@decls')
        ([], []) in
    List.rev l, decls

and encode_smt_patterns (pats_l:list (list S.arg)) env : ML (list (list term) & decls_t) =
    let env = {env with use_zfuel_name=true} in
    let encode_smt_pattern t =
        let head, args = U.head_and_args_full t in
        let head = U.un_uinst head in
        match head.n, args with
        | Tm_fvar fv, [_; (x, _); (t, _)]
            when S.fv_eq_lid fv Const.has_type_lid -> //interpret Prims.has_type as HasType
          let x, decls = encode_term x env in
          let t, decls' = encode_term t env in
          mk_HasType x t, decls@decls'

        | _ ->
          encode_term t env
    in
    List.fold_right (fun pats (pats_l, decls) ->
        let pats, decls =
            List.fold_right
                (fun (p, _) (pats, decls) ->
                    let t, d = encode_smt_pattern p in
                    match check_pattern_ok t with
                    | None ->
                      t::pats, d@decls
                    | Some illegal_subterm ->
                      Errors.log_issue p Errors.Warning_SMTPatternIllFormed
                        (Format.fmt2 "Pattern %s contains illegal sub-term (%s); dropping it"
                                        (show p)
                                        (show illegal_subterm));
                         pats, d@decls)
                pats ([], decls)
        in
        pats::pats_l, decls)
    pats_l ([], [])

and encode_formula (phi:typ) (env:env_t) : ML (term & decls_t)  = (* expects phi to be normalized; the existential variables are all labels *)
    let debug phi =
       if !dbg_SMTEncoding
       then Format.print2 "Formula (%s)  %s\n"
                     (tag_of phi)
                     (show phi) in
    let enc (f:list term -> ML term) r l : ML (term & decls_t) =
        let decls, args = BU.fold_map (fun decls x -> let t, decls' = encode_term (fst x) env in decls@decls', t) [] l in
        (set_range (f args) r, decls) in

    let const_op (f: term) (r: Range.range) _ : ML (term & decls_t) = (set_range f r, []) in
    let un_op (f: term -> ML term) l : ML term = f <| List.hd l in
    let bin_op : ((term & term) -> ML term) -> list term -> ML term = fun f -> function
        | [t1;t2] -> f(t1,t2)
        | _ -> failwith "Impossible" in

    let enc_prop_c (f: list term -> ML term) r l : ML (term & decls_t) =
        let decls, phis =
            BU.fold_map (fun decls (t, _) ->
                let phi, decls' = encode_formula t env in
                decls@decls', phi)
            [] l in
        (set_range (f phis) r, decls) in

    // This gets called for
    // eq2 : #a:Type -> a -> a -> Type
    // equals: #a:Type -> a -> a -> Type
    let eq_op r args : ML (term & decls_t) =
        let rf = List.filter (fun (a,q) -> match q with | Q_Implicit -> false | _ -> true) args in
        if List.length rf <> 2
        then failwith (Format.fmt1 "eq_op: got %s non-implicit arguments instead of 2?" (show (List.length rf)))
        else enc (bin_op mkEq) r rf
    in

    let mk_imp r = function
        | [(lhs, _); (rhs, _)] ->
          let l1, decls1 = encode_formula rhs env in
          begin match l1 with
            | App TrueOp _ _ -> (l1, decls1) (* Optimization: don't bother encoding the LHS of a trivial implication *)
            | _ ->
             let l2, decls2 = encode_formula lhs env in
             (set_range (Term.mkImp(l2, l1)) r, decls1@decls2)
          end
         | _ -> failwith "impossible" in

    let mk_ite r = function
        | [(guard, _); (_then, _); (_else, _)] ->
          let (g, decls1) = encode_formula guard env in
          let (t, decls2) = encode_formula _then env in
          let (e, decls3) = encode_formula _else env in

          let res = set_range (Term.mkITE(g, t, e)) r in
          res, decls1@decls2@decls3
        | _ -> failwith "impossible" in


    let unboxInt_l (f: list term -> ML term) l : ML term = f (List.map Term.unboxInt l) in
    let connectives : list (Ident.lident & (Range.range -> args -> ML (term & decls_t))) = [
        (Const.and_lid,   enc_prop_c (bin_op mkAnd));
        (Const.or_lid,    enc_prop_c (bin_op mkOr));
        (Const.imp_lid,   mk_imp);
        (Const.iff_lid,   enc_prop_c (bin_op mkIff));
        (Const.ite_lid,   mk_ite);
        (Const.not_lid,   enc_prop_c (un_op mkNot));
        (Const.eq2_lid,   eq_op);
        (Const.c_eq2_lid, eq_op);
        (Const.true_lid,  const_op Term.mkTrue);
        (Const.false_lid, const_op Term.mkFalse);
    ] in

    let rec fallback phi : ML (term & decls_t) =  match phi.n with
        | Tm_meta {tm=phi'; meta=Meta_labeled(msg, r, b)} ->
          let phi, decls = encode_formula phi' env in
          Term.Labeled phi msg r, decls

        | Tm_meta _ ->
          encode_formula (U.unmeta phi) env

        | Tm_match {scrutinee=e;brs=pats} ->
           let t, decls = encode_match e pats mkUnreachable env encode_formula in
           t, decls

        | Tm_let {lbs=(false, [{lbname=Inl x; lbtyp=t1; lbdef=e1}]); body=e2} ->
           let t, decls = encode_let x t1 e1 e2 env encode_formula in
           t, decls

        | Tm_app _ ->
          let head, args = U.head_and_args_full phi in
          //it's okay to do (un_uinst head) in this context
          //since we are encoding primitives like has_type, labeled, and squash
          begin match (U.un_uinst head).n, args with
            | Tm_fvar fv, [_; (x, _); (t, _)] when S.fv_eq_lid fv Const.has_type_lid -> //interpret Prims.has_type as HasType
              let x, decls = encode_term x env in
              let t, decls' = encode_term t env in
              mk_HasType x t, decls@decls'

            | Tm_fvar fv, [_; (phi, _)]
            | Tm_uinst ({n=Tm_fvar fv}, _), [_; (phi, _)]
              when S.fv_eq_lid fv Const.by_tactic_lid ->
              encode_formula phi env

            | Tm_fvar fv, [_; _; (phi, _)]
            | Tm_uinst ({n=Tm_fvar fv}, _), [_; _; (phi, _)]
              when S.fv_eq_lid fv Const.rewrite_by_tactic_lid ->
              encode_formula phi env

            | Tm_fvar fv, [(r, _); (msg, _); (phi, _)] when S.fv_eq_lid fv Const.labeled_lid -> //interpret (labeled r msg t) as Tm_meta(t, Meta_labeled(msg, r, false)
              (* NB: below we use Errors.mkmsg since FStar.Range.labeled takes a string, but
                 the Meta_labeled node needs a list of docs (Errors.error_message). *)
              begin match SE.try_unembed r SE.id_norm_cb,
                          SE.try_unembed msg SE.id_norm_cb with
              | Some r, Some s ->
                let phi = S.mk (Tm_meta {tm=phi; meta=Meta_labeled(Errors.mkmsg s, r, false)}) r in
                fallback phi

              (* If we could not unembed the position, still use the string *)
              | None, Some s ->
                let phi = S.mk (Tm_meta {tm=phi; meta=Meta_labeled(Errors.mkmsg s, phi.pos, false)}) phi.pos in
                fallback phi

              | _ ->
                fallback phi
              end

            | Tm_fvar fv, [(t, _)]
              when S.fv_eq_lid fv Const.squash_lid ->
              encode_formula t env

            | _ ->
              let encode_valid () =
                debug phi;
                let tt, decls = encode_term phi env in
                mk_valid_at phi.pos tt, decls
              in
              if head_redex env head
              then match maybe_whnf env head with
                   | None -> encode_valid()
                   | Some phi -> encode_formula phi env
              else encode_valid()
          end

        | _ ->
            let tt, decls = encode_term phi env in
            mk_valid_at phi.pos tt, decls in

    let encode_q_body env (bs:Syntax.binders) (ps:list args) body =
        let vars, guards, env, decls, _ = encode_binders None bs env in
        let pats, decls' = encode_smt_patterns ps env in
        let body, decls'' = encode_formula body env in
        let guards = match pats with
          | [[(App (Var gf) [p] _)]] when Ident.string_of_lid Const.guard_free = gf -> []
          | _ -> guards in
        vars, pats, mk_and_l guards, body, decls@decls'@decls'' in

    debug phi;

    let phi = U.unascribe phi in
    let open FStarC.Syntax.Formula in
    match destruct_typ_as_formula phi with
        | None -> fallback phi

        | Some (BaseConn(op, arms)) ->
          (match connectives |> List.tryFind (fun (l, _) -> lid_equals op l) with
             | None -> fallback phi
             | Some (_, f) -> f phi.pos arms)

        | Some (QAll(vars, pats, body)) ->
          pats |> List.iter (check_pattern_vars env vars body);
          let vars, pats, guard, body, decls = encode_q_body env vars pats body in
          let tm = mkForall phi.pos (pats, vars, mkImp(guard, body)) in
          tm, decls

        | Some (QEx(vars, pats, body)) ->
          pats |> List.iter (check_pattern_vars env vars body);
          let vars, pats, guard, body, decls = encode_q_body env vars pats body in
          mkExists phi.pos (pats, vars, mkAnd(guard, body)), decls

(* this assumes t is a Lemma *)
let encode_function_type_as_formula (t:typ) (env:env_t) : ML (term & decls_t) =
    let universe_of_binders binders = List.map (fun _ -> U_zero) binders in
    let quant = U.smt_lemma_as_forall t universe_of_binders in
    let env = {env with use_zfuel_name=true} in //see #1028; SMT lemmas should not violate the fuel instrumentation
    encode_formula quant env

(***************************************************************************************************)
(* end main encoding of kinds/types/exps/formulae *)
(***************************************************************************************************)
