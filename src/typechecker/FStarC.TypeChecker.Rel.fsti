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

module FStarC.TypeChecker.Rel
open FStarC.Effect

open FStarC
open FStarC.TypeChecker
open FStarC.Syntax
open FStarC.TypeChecker.Env
open FStarC.Syntax.Syntax
open FStarC.TypeChecker.Common
open FStarC.Range
open FStarC.Class.Show

type match_result =
  | MisMatch of option delta_depth & option delta_depth
  | HeadMatch of bool // true iff the heads MAY match after further unification, false if already the same
  | FullMatch

type implicit_checking_status =
  | Implicit_unresolved
  | Implicit_checking_defers_univ_constraint
  | Implicit_has_typing_guard of term & typ

instance val showable_implicit_checking_status : showable implicit_checking_status

type tagged_implicits = list (implicit & implicit_checking_status)

val is_base_type : env -> typ -> ML bool
val prob_to_string: env -> prob -> ML string
val base_and_refinement_maybe_delta : bool -> env -> term -> ML (term & option (bv & term))
val base_and_refinement       : env -> term -> ML (term & option (bv & term))
val unrefine   : env -> typ -> ML typ
val may_relate_by_smt (env:env) (is_equality:bool) (head:typ) : ML bool
(* Restrict the unsolved metavariables of a type that leaves the scope of
   the given variables so that they cannot depend on them. *)
val restrict_escaping_uvars : env -> list bv -> term -> ML guard_t
val head_matches_delta (env:env) (logical:bool) (smt_ok:bool) (t1 t2:typ) : ML (match_result & option (typ & typ))
val flex_prob_closing         : env -> binders -> prob -> ML bool
val simplify_vc               : full_norm_allowed:bool -> env -> term -> ML term (* the inner simplification of simplify_guard. *)
val simplify_guard            : env -> guard_t -> ML guard_t
(* The argument positions of a typeclass that are functional dependencies,
   from its [@@Tactics.Typeclasses.fundeps [...]] attribute. *)
val class_fundeps (env:env) (cls:Ident.lident) : ML (list int)

(* Whether a typeclass goal has free uvars outside of the functional
   dependencies of its class. *)
val typeclass_goal_is_open (env:env) (typ:typ) : ML bool

(* Were any [Meta_coerce_domains] ever produced? *)
val any_pending_coercion : ref bool
(* [pending_domain_coercion e t1 t2] marks [e : t1] as used at type [t2], to be
   eta-expanded if their domains differ, see [Util.maybe_coerce_domains]. *)
val pending_domain_coercion (e:term) (t1 t2:typ) : ML term

val print_pending_implicits: guard_t -> ML string
val guard_to_string           : env -> guard_t -> ML string
(* Rel is an elaborator: it solves unification variables, but it computes
   no logical guard.  The guards it returns are trivial, carrying only
   deferred problems, universe constraints and implicits.  Where relating two
   terms needs a proof (e.g. [x:int{x > 0} <: nat], or [f x == g x] for
   distinct [f] and [g]), Rel succeeds when [smt_ok] (the default, except in
   the [_nosmt] functions) or when verification is disabled ([env.admit]),
   relying on Core, which re-checks every term Rel helps elaborate, to generate
   that proof obligation.  Without SMT, Rel only succeeds if the obligation
   simplifies to [True].  Rel does not decide relations: a client that does
   not have its terms re-checked by Core must use [CoreRel], in which Core
   decides the relation once Rel has solved the unification variables. *)
val try_teq    : smt_ok:bool -> env -> typ -> typ -> ML (option guard_t)
val teq        : env -> typ -> typ -> ML guard_t
val subtype_fail: env -> term -> typ -> typ -> ML unit
val sub_comp   : env -> comp -> comp -> ML (option guard_t)
val eq_comp : env -> comp -> comp -> ML (option guard_t)
val solve_deferred_constraints: env -> guard_t -> ML guard_t
val solve_non_tactic_deferred_constraints: maybe_defer_flex_flex:bool -> env -> guard_t -> ML guard_t

(* These functions attempt to discharge the logical part of a guard
by simplifying it and calling the SMT if needed (except the _no_smt one,
which will fail raising an error if SMT is needed). The first may *log*
an error if SMT fails to prove the guard.

Also, before that, they will try to solve all deferred constraints
in the guard, raising an error if one cannot be solved just like
solve_deferred_constraints does.

In any case, if these functions return, they return a guard with guard_f = Trivial. *)
val discharge_guard           : env -> guard_t -> ML guard_t
val discharge_guard_no_smt    : env -> guard_t -> ML guard_t
val teq_nosmt        : env -> typ -> typ -> ML (option guard_t)

val subtype_nosmt       : env -> typ -> typ -> ML (option guard_t)
val try_subtype : env -> typ -> typ -> ML (option guard_t)
(* Solve the implicits whose type has a single inhabitant (e.g. unit,
   squash); returns the implicits and whether any was solved. *)
val try_solve_single_valued_implicits : env -> is_tac:bool -> Env.implicits -> ML (Env.implicits & bool)
(* Run typeclass resolution now on the pending [tcresolve] implicits of the
   guard whose goals are closed except at the functional dependencies of their
   class, so that the fundeps are known when checking subsequent arguments.
   An input of the class that is an unsolved uvar is first solved to the bound
   given by [bound_of], if any (e.g. from a deferred subtyping constraint).
   [bound_of true] only returns ground bounds; [bound_of false] may return a
   bound with uvars, whose own uvars are then pinned in turn.
   Goals that fail are kept for [resolve_implicits], which reports the error.
   Disabled by [--ext compat:no_eager_tcresolve]. *)
val resolve_closed_typeclass_implicits : env -> bound_of:(bool -> term -> ML (option term)) -> guard_t -> ML guard_t
val resolve_implicits         : env -> guard_t -> ML guard_t
val resolve_generalization_implicits : env -> guard_t -> ML guard_t
val resolve_implicits_tac     : env -> guard_t -> ML tagged_implicits
val force_trivial_guard       : env -> guard_t -> ML unit
val subtype_nosmt_force : env -> typ -> typ -> ML bool
val teq_force  : env -> typ -> typ -> ML unit
val teq_nosmt_force  : env -> typ -> typ -> ML bool
val layered_effect_teq : env -> typ -> typ -> reason:option string -> ML guard_t
val universe_inequality : universe -> universe -> ML guard_t
