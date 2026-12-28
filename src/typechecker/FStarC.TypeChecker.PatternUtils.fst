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

module FStarC.TypeChecker.PatternUtils

open FStarC.Effect
open FStarC
open FStarC.Errors
open FStarC.TypeChecker
open FStarC.Syntax
open FStarC.TypeChecker.Env
open FStarC.Syntax.Syntax
open FStarC.Ident
open FStarC.Syntax.Subst
open FStarC.TypeChecker.Common

module SS = FStarC.Syntax.Subst
module S = FStarC.Syntax.Syntax
module BU = FStarC.Util
module U = FStarC.Syntax.Util

open FStarC.Class.Show
open FStarC.Syntax.Print {}

let dbg_Patterns = Debug.get_toggle "Patterns"

(************************************************************************)
(* Utilities on patterns  *)
(************************************************************************)

let rec elaborate_pat env p : ML pat = //Adds missing implicit patterns to constructor patterns
    let maybe_dot inaccessible a r =
        if inaccessible
        then withinfo (Pat_dot_term None) r
        else withinfo (Pat_var a) r
    in
    match p.v with
    | Pat_cons({fv_qual=Some (Unresolved_constructor _)}, _, _) ->
      (* Unresolved constructors cannot be elaborated yet.
         tc_pat has to resolve it first. *)
      p

    | Pat_cons(fv, us_opt, pats) ->
        let pats = List.map (fun (p, imp) -> elaborate_pat env p, imp) pats in
        let _, t = Env.lookup_datacon env fv.fv_name in
        let f, _ = U.arrow_formals t in
        (* The first arguments of a constructor are the parameters of its type.
           They are determined by the type of the scrutinee, so a pattern cannot
           bind them: they are inaccessible, and become dot patterns. *)
        let n_params = Option.dflt 0 (Env.num_datacon_ty_params env fv.fv_name) in
        (* [n]: how many of the [formals] are still parameters *)
        let rec aux (n:int) formals pats : ML (list (pat & bool)) =
            let inaccessible = n > 0 in
            match formals, pats with
            | [], [] -> []
            | [], _::_ ->
                raise_error fv.fv_name Errors.Fatal_TooManyPatternArguments "Too many pattern arguments"
            | _::_, [] -> //fill the rest with dot patterns, if all the remaining formals are implicit
            formals |>
            List.mapi
                (fun i fml ->
                    let t, imp = fml.binder_bv, fml.binder_qual in
                    match imp with
                    | Some Implicit ->
                    let a = Syntax.new_bv (Some (Syntax.range_of_bv t)) tun in
                    let r = range_of_lid fv.fv_name in
                    maybe_dot (i < n) a r, true

                    | _ ->
                    raise_error fv.fv_name Errors.Fatal_InsufficientPatternArguments
                                (Format.fmt1 "Insufficient pattern arguments (%s)"
                                            (show p)))

            | f::formals', (p, p_imp)::pats' ->
            begin
            match f.binder_bv, f.binder_qual with
            | (_, Some Implicit)
                when inaccessible && p_imp -> //we have an inaccessible pattern but the user wrote a pattern there explicitly
              begin
              match p.v with
              | Pat_dot_term _ ->
                (p, true)::aux (n - 1) formals' pats'

              // Only allow it if it won't be bound
              | Pat_var v when string_of_id (v.ppname) = Ident.reserved_prefix ->
                let a = Syntax.new_bv (Some p.p) tun in
                let p = maybe_dot inaccessible a (range_of_lid fv.fv_name) in
                (p, true)::aux (n - 1) formals' pats'

              | _ ->
                raise_error p.p Errors.Fatal_InsufficientPatternArguments
                             (Format.fmt1 "This pattern (%s) binds an inaccesible argument; use a wildcard ('_') pattern"
                                         (show p))
              end

            | (_, Some Implicit)
            | (_, Some TcArg)
            | (_, Some (Meta _)) when p_imp ->
                (p, true)::aux (n - 1) formals' pats'

            | (_, Some Implicit) ->
                let a = Syntax.new_bv (Some p.p) tun in
                let p = maybe_dot inaccessible a (range_of_lid fv.fv_name) in
                (p, true)::aux (n - 1) formals' pats

            | (_, Some TcArg)
            | (_, Some (Meta _)) ->
                let a = Syntax.new_bv (Some p.p) tun in
                let p = maybe_dot false a (range_of_lid fv.fv_name) in
                (p, true)::aux (n - 1) formals' pats

            | (_, imp) ->
                (p, S.is_bqual_implicit_or_meta imp)::aux (n - 1) formals' pats'
            end
        in
        {p with v=Pat_cons(fv, us_opt, aux n_params f pats)}
    | _ -> p

exception Raw_pat_cannot_be_translated
let raw_pat_as_exp (env:Env.env) (p:pat)
  : ML (option (term & list bv))
  = let rec aux bs p : ML (term & list bv) = 
        match p.v with
        | Pat_constant c ->
          let e =
              match c with
              | FStarC.Const.Const_machine_int(repr, base, sw, w) ->
                FStarC.ToSyntax.ToSyntax.desugar_machine_integer env.dsenv repr base (sw, w) p.p
              | _ ->
                mk (Tm_constant c) p.p
          in
          e, bs

        | Pat_dot_term eopt ->
          begin
            match eopt with
            | None -> raise Raw_pat_cannot_be_translated
            | Some e -> SS.compress e, bs
          end

        | Pat_var x ->
          mk (Tm_name x) p.p, x::bs

        | Pat_cons(fv, us_opt, pats) ->
          let args, bs = 
            List.fold_right
              (fun (p, i) (args, bs) ->
                let ep, bs = aux bs p in
                ((ep, as_aqual_implicit i) :: args), bs)
              pats
              ([], bs)
          in
          let hd = Syntax.fv_to_tm fv in
          let hd = 
            match us_opt with
            | None -> hd
            | Some us -> S.mk_Tm_uinst hd us 
          in
          let e = mk_Tm_app hd args p.p in
          e, bs
    in
    try Some (aux [] p)
    with Raw_pat_cannot_be_translated -> None

(*
  pat_as_exps allow_implicits env p:
    Turns a pattern p into a triple:
*)
let pat_as_exp (introduce_bv_uvars:bool)
               (inst_pat_cons_univs:bool)
               (env:Env.env)
               (p:pat)
    : ML (list bv          (* pattern-bound variables (which may appear in the branch of match) *)
       & term              (* expressions corresponding to the pattern *)
       & guard_t           (* guard with just the implicit variables introduced in the pattern *)
       & pat)   =          (* decorated pattern, with all the missing implicit args in p filled in *)
    let intro_bv (env:Env.env) (x:bv) : ML (bv & guard_t & Env.env) =
        if not introduce_bv_uvars
        then {x with sort=S.tun}, Env.trivial_guard, env
        else let t, _ = U.type_u() in
             let t_x, _, guard = new_implicit_var_aux "pattern bv type" (S.range_of_bv x) env t (Allow_untyped "pattern bv type") None false in
             let x = {x with sort=t_x} in
             x, guard, Env.push_bv env x
    in
    // TODO: remove wildcards
    let rec pat_as_arg_with_env env (p:pat) :
                                    ML (list bv    //all pattern-bound vars including wild-cards, in proper order
                                    & list bv   //just the accessible vars, for the disjunctive pattern test
                                    & list bv   //just the wildcards
                                    & Env.env    //env extending with the pattern-bound variables
                                    & term       //the pattern as a term/typ
                                    & guard_t    //guard with all new implicits
                                    & pat) =     //the elaborated pattern itself
        match p.v with
           | Pat_constant c ->
             let e =
                match c with
                | FStarC.Const.Const_machine_int(repr, base, sw, w) ->
                  FStarC.ToSyntax.ToSyntax.desugar_machine_integer env.dsenv repr base (sw, w) p.p
                | _ ->
                  mk (Tm_constant c) p.p
             in
             ([], [], [], env, e, trivial_guard, p)

           | Pat_dot_term eopt ->
             (match eopt with
              | None ->
                let k, _ = U.type_u () in
                let t, _, g = new_implicit_var_aux "pat_dot_term type" p.p env k (Allow_ghost "pat dot term type") None false in
                let e, _,  g' = new_implicit_var_aux "pat_dot_term" p.p env t (Allow_ghost "pat dot term") None false in
                let p = {p with v=Pat_dot_term (Some e)} in
                [], [], [], env, e, conj_guard g g', p
              | Some e -> [], [], [], env, e, Env.trivial_guard, p)

           | Pat_var x ->
             let x, g, env = intro_bv env x in
             let e = mk (Tm_name x) p.p in
             ([x], [x], [], env, e, g, p)

           | Pat_cons(fv, us_opt, pats) -> 
             let (b, a, w, env, args, guard, pats) =
               pats |>
               List.fold_left
                 (fun (b, a, w, env, args, guard, pats) (p, imp) ->
                    let (b', a', w', env, te, guard', pat) = pat_as_arg_with_env env p in
                    let arg = if imp then iarg te else as_arg te in
                    (b'::b, a'::a, w'::w, env, arg::args, conj_guard guard guard', (pat, imp)::pats))
               ([], [], [], env, [], trivial_guard, [])
             in
             let inst_head hd us_opt = 
               match us_opt with
               | None -> hd
               | Some us -> Syntax.mk_Tm_uinst hd us
             in
             let hd, us_opt =
               let hd = Syntax.fv_to_tm fv in
               if not inst_pat_cons_univs
               || Some? us_opt
               then inst_head hd us_opt, us_opt
               else let us, _ = Env.lookup_datacon env (Syntax.lid_of_fv fv) in
                    if Nil? us then hd, Some []
                    else Syntax.mk_Tm_uinst hd us, Some us
             in
             let e = mk_Tm_app hd (args |> List.rev) p.p in
             (List.rev b |> List.flatten,
              List.rev a |> List.flatten,
              List.rev w |> List.flatten,
              env,
              e,
              guard,
              {p with v=Pat_cons(fv, us_opt, List.rev pats)})
    in
    let one_pat env p : ML (list bv & list bv & list bv & term & guard_t & pat) =
        let p = elaborate_pat env p in
        let b, a, w, env, arg, guard, p = pat_as_arg_with_env env p in
        match b |> BU.find_dup bv_eq with
            | Some x ->
              let m = show x in
              raise_error p.p Errors.Fatal_NonLinearPatternVars (Format.fmt1 "The pattern variable \"%s\" was used more than once" m)
            | _ -> b, a, w, arg, guard, p
    in
    let b, _, _, tm, guard, p = one_pat env p in
    b, tm, guard, p
