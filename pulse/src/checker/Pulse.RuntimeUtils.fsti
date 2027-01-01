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

module Pulse.RuntimeUtils
open FStar.Tactics.V2
module T = FStar.Tactics.V2
module R = FStar.Reflection.V2

include Pulse.RuntimeUtils.Types

val extend_context (tag:string) (r:option range) (ctx:context) : context
val with_context (c:context) (f:unit -> T.Tac 'a) : T.Tac 'a
val with_error_bound (r:range) (f:unit -> T.Tac 'a) : T.Tac 'a
(* Run [f], returning [None] -- with the proof state and unifier rolled back
   and every issue it raised or logged discarded -- if it fails or reports an
   error. On success, the warnings it logged are kept. For trying one of
   several candidates whose failure is expected. *)
val try_quietly (f:unit -> T.Tac 'a) : T.Tac (option 'a)
val get_error_bound (_:unit) : T.Tac (option range)
val with_extv (k v : string) (f:unit -> T.Tac 'a) : T.Tac 'a
val print_context (c:context) : T.Tac string
val debug_at_level_no_module (s:string) : bool
val debug_at_level (g:env) (s:string) : bool
val print_exn (e:exn) : string
val next_id () : Dv nat
val binder_set_range (x:R.binder) (r:range) : b:R.binder{b==x}
val binder_range (x:R.binder) : range
val range_of_term (t:T.term) : range
val start_of_range (r:range) : range
val set_range (t:T.term) (r:range) : t':T.term{t == t'}
val set_use_range (t:T.term) (r:range) : t':T.term{t == t'}
val error_code_uninstantiated_variable (_:unit) : int
val is_range_zero (r:range) : Dv bool
val union_ranges (r0 r1:range) : range
val env_get_range (g:env) : range
val env_set_range (g:env) (r:range) : g':env{g==g'}
val env_set_context (g:env) (ctx:context) : g':env{g==g'}
val embed_st_term_for_extraction (d:'a) (r:option range): T.term
val unembed_st_term_for_extraction (#a:Type0) (d:T.term) : a
val unembed_pulse_decl (#a:Type) (#b:Type0) (d:a) : b
module R = FStar.Reflection.V2
val push_univ_vars (g: env) (us: list R.univ_name) : g':env { g' == g }
val debug_subst (s:list R.subst_elt) (t:T.term) (r1 r2:T.term): y:T.term{ y == r1 }
val deep_compress (t:T.term) : r:T.term { t == r }
val deep_compress_safe (t:T.term) : r:T.term { t == r } // does not bail on uvars
(* [deep_compress_safe], after resolving the coercions between functions with
   different domains that the elaborator left pending, since they depended on
   unification variables. They are resolved as soon as those are solved. *)
val resolve_coercions (g:env) (t:T.term) : r:T.term { t == r }
(* Whether [t] is a coercion that [resolve_coercions] has yet to insert. *)
val is_pending_coercion (t:T.term) : bool
val no_uvars_in_term (t:T.term) : Dv bool
(* The uniques of the free variables of [t]. For terms the reflected syntax
   has no view of, e.g. a match with [when] clauses. *)
val free_vars (t:T.term) : list nat
(* ***WARNING*** *)
(* This function is natively implemented against the F* compiler libraries
   to transform terms to use unary applications.

   Unfortunately, F* type inference differs in how it handles unary vs n-ary
   applications, notably in typeclass inference with refinement types, 
   and also coercion insertion.

   Pulse programs, to date, seem to rely on this unary application behavior.
   So, before calling back to the F* typechecker in Pulse.Checker.Pure
   we call this function to put terms in unary form.

   Ideally, the F* typechecker should not be sensitive to the arity of application
   nodes. If and when that is fixed, we should remove this function *)
val deep_transform_to_unary_applications (t:T.term) : r:T.term { t == r }
val map_seal (s:FStar.Sealed.sealed 't) (f: 't -> 'u) : FStar.Sealed.sealed 'u
val float_one : FStar.Float64.float64
val lax_check_term_with_unknown_universes (g:env) (t:T.term) : Dv (option T.term)
(* Is [t] the head of a field projection [e.f] that ToSyntax left
   unresolved?  Such a head only has a meaningful type once applied to [e]. *)
val is_unresolved_projector (t:T.term) : bool
val new_implicit_var : reason:string -> range -> env -> typ -> unrefine:bool -> Dv term
val try_solve_single_valued_implicits : env -> list term -> Dv unit
module T = FStar.Tactics.V2
val tc_term_elab (g:env) (t:T.term) (instantiate_imps:bool) : Dv (option (T.term & T.term & T.tot_or_ghost) & T.issues)
val teq_nosmt_force (g:env) (ty1 ty2:T.term) : Dv bool
val teq_nosmt_force_elab (g:env) (ty1 ty2:T.term) : Dv bool
val teq_nosmt_elab (g:env) (ty1 ty2:T.term) : Dv bool
val whnf_lax (g:env) (t:T.term) : T.term
val hnf_lax (g:env) (t:T.term) : T.term
val beta_lax (g:env) (t:T.term) : T.term
module RT = FStar.Reflection.Typing
module RTS = FStar.Reflection.TermSpec
val norm_well_typed_term
      (#g:T.env)
      (#t:R.term)
      (#eff:T.tot_or_ghost)
      (#k:Ghost.erased R.term)
      (_:Ghost.erased (RT.typing g (RTS.denote_term t) (eff, RTS.denote_term (Ghost.reveal k))))
      (_:list norm_step)
  : T.Tac (
      t':R.term &
      Ghost.erased (RT.typing g (RTS.denote_term t') (eff, RTS.denote_term (Ghost.reveal k))) &
      Ghost.erased (RT.related g (RTS.denote_term t) RT.R_Eq (RTS.denote_term t'))
    )
val add_attribute (x:T.sigelt) (_:R.term) : (y:T.sigelt { x == y })
val get_attributes (x:T.sigelt) : T.Tac (list R.term) 

val add_noextract_qual (x:T.sigelt) : (y:T.sigelt { x == y })

val must_erase_for_extraction (g:env) (ty:T.term) : bool

val magic : #a: Type -> unit -> GTot a
(* magic with a string, to at least report an error message if it is hit at runtime *)
val magic_s: #a: Type -> string -> Tot a

val profile (f:(unit -> Tac 'b)) (module_name:name) (component_name:string)
: Tac 'b

val mk_app_flat (head:T.term) (args:list T.argv) (r:range)
: T.term

val record_stats (key : string) (f : unit -> Tac 'a)
  : Tac 'a

val stack_dump : unit -> Dv string

val push_options () : Dv unit
val pop_options () : Dv unit
val set_options (opts: string) : Dv unit
val universe_of_well_typed_term (g:T.env) (t:T.term) : Tac (option (u:T.universe{T.typing_token g (RTS.denote_term t) (T.E_Total, RTS.Ts_Type (RTS.denote_universe u))}))

val try_lookup_lid : T.env -> R.name -> option ((universes & typ) & range)