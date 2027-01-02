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
open FStarC.Effect

open FStarC
open FStarC.TypeChecker
open FStarC.Syntax
open FStarC.TypeChecker.Env
open FStarC.Syntax.Syntax
open FStarC.Ident
open FStarC.TypeChecker.Common

type comp_with_binder = option bv & comp & guard_t

//unification variables
val new_implicit_var : string -> Range.t -> env -> typ -> unrefine:bool -> ML (term & (ctx_uvar & Range.t) & guard_t)

//caller can set the boolean to true if they want to solve the deferred constraints involving this binder now (best case)
val close_guard_implicits: env -> bool -> binders -> guard_t -> ML guard_t

val check_uvars: Range.t -> typ -> ML unit

//extracting annotations from a term
val extract_let_rec_annotation: env -> letbinding -> ML (univ_names & typ & term & bool)

//pattern utilities
val decorated_pattern_as_term: pat -> ML (list bv & term)

//operations on computation types

//misc.
val label: list Pprint.document -> Range.t -> typ -> ML typ
val label_guard: Range.t -> list Pprint.document -> guard_t -> ML guard_t

val join_effects: env -> lident -> lident -> ML lident

val close_comp_and_guard: env -> list bv -> comp -> guard_t -> ML (comp & guard_t)
val close_layered_comp_with_combinator: env -> list bv -> comp -> guard_t -> ML (comp & guard_t)
val close_layered_comp_with_substitutions: env -> list bv -> list term -> comp -> guard_t -> ML (comp & guard_t)

val simplify_and_label_guard
      (reason:option (unit -> ML (list Pprint.document)))
      (_:env) (g0:guard_t)
: ML guard_t 

(* Why the variables handed to [check_no_escape] are going out of scope. *)
type escape_cause =
  (* the head of an application whose arguments had to be let-bound *)
  | Escapes_application of term
  (* a variable bound by a [let] or a [let rec] *)
  | Escapes_let

(* Get [fvs] out of [t].  This is the authority on the question: a variable
   that is about to go out of scope may not appear in a type that outlives it.
   Facts mentioning one are closed existentially where that says something and
   dropped conjunct by conjunct where it does not, so the result never mentions
   [fvs]; if nothing sound is available, this raises.  [env] must not contain
   [fvs] in its gamma. *)
val check_no_escape : escape_cause -> env -> list bv -> term -> ML (term & guard_t)

val bind: Range.t -> is_let_binding:bool -> env -> option term -> (comp & guard_t) -> comp_with_binder -> ML (comp & guard_t)

val weaken_guard: guard_formula -> guard_formula -> ML guard_formula

val maybe_assume_result_eq_pure_term: env -> term -> comp -> ML comp

val maybe_return_e2_and_bind: Range.t -> is_let_binding:bool -> env -> option term -> (comp & guard_t) -> e2:term -> comp_with_binder -> ML (comp & guard_t)

val fvar_env: env -> lident -> ML term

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
val get_neg_branch_conds: list formula -> ML (list formula & formula)

//the bv is the scrutinee binder, that bind_cases uses to close the guard (from lifting the computations)
(* Is [t]'s head an unsolved unification variable?  Such a type says nothing
   at all, so it must never be used to coarsen a more precise one. *)
val is_bare_flex: typ -> ML bool
val combine_branch_res_typs: env -> bv -> typ -> list (formula & typ) -> ML typ
val bind_cases: env -> typ -> list (typ & lident & list cflag & (bool -> ML (comp & guard_t))) -> bv -> ML (comp & guard_t)

//
// Setting the boolean flag to true, clients may say if they want to use equality
//   instead of subtyping
//
val check_comp: env -> use_eq:bool -> term -> comp -> comp -> ML (term & comp & guard_t)

val universe_of_comp: env -> universe -> comp -> ML universe

(*
 * return value: formula for input comp to have trivial wp * guard for that formula
 *)
val check_trivial_precondition_wp : env -> comp -> ML (comp_typ & formula & guard_t)

//decorating terms with monadic operators

(* The bare result type to record in a [Meta_monadic]/[Meta_monadic_lift]
   annotation: such an annotation is a hint for reification and extraction, and
   must not carry a specification.  See the definition for why. *)
val monadic_annot_typ: typ -> ML typ

val maybe_lift: env -> term -> lident -> lident -> typ -> ML term
val maybe_monadic: env -> term -> lident -> typ -> ML term

val maybe_coerce_lc : env -> term -> comp -> typ -> ML (term & comp & guard_t)

(* The type [t] a computation [lc] is checked against, refined, when [lc] is
   effectful, with what [lc]'s more precise (refined) result type says, e.g.
   [x:unit{False}] for [fail ""] against [unit]: the continuation of the
   computation, e.g. the [n >= 0] after [if n < 0 then fail ""], may need it.
   Its own result is all an effectful computation's continuation knows of it. *)
val effectful_res_typ_at (env:env) (lc:comp) (t:typ) : ML typ

val has_uvars : term -> ML bool
(* Apply a term, which may be a lambda, to arguments. Arguments that are names are
   substituted rather than leaving a beta-redex. *)
val apply_atoms (f:term) (args:args) (r:Range.range) : ML term

(* [e], to be coerced from [t1] to [t2] by [resolve_coercions]. *)
val pending_domain_coercion (e:term) (t1 t2:typ) : ML term
(* Turn the pending coercions between functions with different domains (see
   [Meta_coerce_domains]) into eta-expansions, if they are needed at all. To be
   called once the unification variables of the term are solved, before Core
   checks it. *)
val resolve_coercions : env -> term -> ML term
(* [resolve_coercions], followed by [N.remove_uvar_solutions]. *)
val finalize_elaboration : env -> term -> ML term

(*
 * weaken_result_type env e lc t use_eq
 *   precondition: env |- e : lc
 * 
 * tries to weaken the result type of lc to t
 *
 * roughly checking that lc.result_typ <: t
 *
 * but if either (a) use_eq argument is true, or
 *               (b) env.use_eq is true, or
 *               (c) env.use_eq_strict is true, then checking that lc.result_typ = t
 *
 *)
val weaken_result_typ: env -> term -> (comp & guard_t) -> typ -> bool -> ML (term & comp & guard_t)

val pure_or_ghost_pre_and_post: env -> comp -> ML (option typ & typ)

val norm_reify: env -> steps -> term -> ML term
val remove_reify: term -> ML term

//instantiation of implicits
val maybe_implicit_with_meta_or_attr: bqual -> list attribute -> ML bool

val instantiate_one_binder (env:env_t) (r:Range.t) (b:binder) : ML (term & typ & aqual & guard_t)
val maybe_instantiate : env -> term -> typ -> ML (term & typ & guard_t)

//
//checking that e:t is convertible to t'
//
//set the boolan flag to true if you want to check for type equality
//
val check_has_type : env -> term -> t:typ -> t':typ -> use_eq:bool -> ML guard_t
val check_has_type_maybe_coerce : env -> term -> comp -> typ -> bool -> ML (term & comp & guard_t)

(* What to do with the effect of a top-level let binding. *)
type top_level_effect_action =
  (* The computation is pure: keep it as-is. *)
  | Keep_effect
  (* The computation always terminates, so it really does denote a value of
     its result type, but it is not a function of its definition: mask the
     effect, but do not warn and do not demand that the type be inhabited. *)
  | Mask_effect_silently
  (* The effect is explicitly allowed at the top level, but the computation may
     diverge: as below, without the warning. *)
  | Mask_effect_and_check
  (* The computation may diverge: mask the effect, warn, and demand a proof
     that the result type is inhabited. *)
  | Mask_effect_and_warn

val check_top_level: env -> guard_t -> comp -> ML (top_level_effect_action & comp)

val short_circuit: term -> args -> ML guard_formula
val short_circuit_head: term -> ML bool

val maybe_add_implicit_binders: env -> binders -> ML binders

val must_erase_for_extraction: env -> term -> ML bool

//layered effect utilities

val effect_extraction_mode : env -> lident -> ML eff_extraction_mode

(*
 * This function returns ed.repr<u> a ?u1 ... ?un (note that u must be the universe of a)
 *   where ?u1 ... ?un are unification variables, one for each index of the layered effect
 *
 * The unification variables are resolved in the input env
 *)
val fresh_effect_repr: env -> Range.t -> lident -> signature:tscheme -> repr:option tscheme -> u:universe -> a:term -> ML (term & guard_t)

(*
 * A wrapper over fresh_layered_effect_repr that looks up signature and repr from env
 *
 * If the effect does not have a repr (e.g. primitive effects), then we return a `unit -> M a ?u` term
 *)
val fresh_effect_repr_en: env -> Range.t -> lident -> universe -> term -> ML (term & guard_t)

(*
 * Return binders for the layered effect indices with signature
 * In the binder types, a is substituted with a_tm (u is universe of a)
 *)
val layered_effect_indices_as_binders:env -> Range.t -> eff_name:lident -> signature:tscheme -> u:universe -> a_tm:term -> ML binders

val get_field_projector_name : env -> datacon:lident -> index:int -> ML lident

(* update the env functions *)
val update_env_sub_eff : env -> sub_eff -> Range.t -> ML env

val try_lookup_record_type : env -> lident -> ML (option DsEnv.record_or_dc)
val head_fv_of_typ (_:env) (t:typ) : ML (option fv)
val find_record_or_dc_from_head_fv : env -> option fv -> unresolved_constructor -> Range.t -> ML (DsEnv.record_or_dc & lident & fv)
val field_name_matches : lident -> DsEnv.record_or_dc -> ident -> ML bool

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
val make_record_fields_in_order
       (env : Env.env)
       (uc : unresolved_constructor)
       (topt : option (either typ typ))
       (rdc : DsEnv.record_or_dc)
       (fas : list (lident & 'a))
       (not_found : (ident -> is_imp:bool -> ML (option 'a)))
       (rng : Range.t)
  : ML (list ('a & bool))

(* Whether elaboration is to run [synth_by_tactic], and if so, whether the
   tactics are to run with [admit] set (in a lax module). Set by
   [TcLet.tc_sig_let] around the elaboration of a top-level definition: other
   callers of TcTerm leave the synthesis to their caller, as the goals may
   still mention unification variables that are only solved later. *)
val synth_mode : unit -> ML (option bool)
val with_synth : admit:bool -> (unit -> ML 'a) -> ML 'a
