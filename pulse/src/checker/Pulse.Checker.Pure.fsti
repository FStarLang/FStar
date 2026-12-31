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

module Pulse.Checker.Pure
module T = FStar.Tactics.V2
module RTS = FStar.Reflection.TermSpec
open FStar.List.Tot
open Pulse.Syntax
open Pulse.Elaborate.Pure
open Pulse.Typing
open Pulse.Readback

let push_context (ctx:string) (r:range) (g:env) : (g':env { g == g' })
  = push_context g ctx r

val instantiate_term_implicits
  (g:env) (t:term) (expected: option typ)
  (inst_extra : bool) (* Should this instantiate implicits at the end of t? *)
  : T.Tac (term & term)

val instantiate_term_implicits_uvs (g:env) (t:term)
    (inst_extra : bool) (* Should this instantiate implicits at the end of t? *)
  : T.Tac (uvs:env { disjoint g uvs } & term & term)  // uvs

val universe_of_well_typed_term (g:env) (t:term)
  : T.Tac universe

val check_universe (g:env) (t:term)
  : T.Tac universe

val compute_term_type (g:env) (t:term)
  : T.Tac (t:term &
           eff:T.tot_or_ghost &
           ty:term)

val compute_term_type_and_u (g:env) (t:term)
  : T.Tac (t:term  &
           eff:T.tot_or_ghost &
           ty:term &
           universe)

val check_term (g:env) (e:term) (eff:T.tot_or_ghost) (t:term)
  : T.Tac term

val check_term_at_type (g:env) (e:term) (t:term)
  : T.Tac (e:term & eff:T.tot_or_ghost)

val tc_term_elab (g:env) (t:term) : T.Tac (term & term & T.tot_or_ghost)
val tc_term_elab_with_type (g: env) (t:term) (expected_typ: term) : T.Tac (term & T.tot_or_ghost)
val tc_type_elab (g: env) (t: term) : T.Tac (term & universe)

val core_compute_term_type (g:env) (t:term)
  : T.Tac (eff:T.tot_or_ghost &
           ty:term)

val core_check_term' (g:env) (e:term) (eff:T.tot_or_ghost) (t:term)
    (extra_msg: unit -> T.Tac (list Pprint.document))
  : T.Tac unit

val core_check_term (g:env) (e:term) (eff:T.tot_or_ghost) (t:term)
  : T.Tac unit

val core_check_term_at_type (g:env) (e:term) (t:term)
  : T.Tac T.tot_or_ghost

val check_slprop (g:env)
                (t:term)
  : T.Tac term

val check_slprop_with_core (g:env)
                          (t:term)
  : T.Tac unit

val try_get_non_informative_witness (g:env) (u:universe) (t:term)
  : T.Tac (option (non_informative_t g u t))

val get_non_informative_witness (g:env) (u:universe) (t:term)
  : T.Tac (non_informative_t g u t)

val try_check_prop_validity (g:env) (p:term)
  : T.Tac (option (Pulse.Typing.prop_validity g p))

val check_prop_validity (g:env) (p:term)
  : T.Tac (Pulse.Typing.prop_validity g p)

val compute_tot_term_type (g:env) (t:term)
  : T.Tac (t:term & ty:typ)

val unrefine (t:term) : T.Tac term

val compute_tot_term_type_and_u (g:env) (t:term)
  : T.Tac (t:term &
           u:universe &
           ty:typ)

val check_tot_term (g:env) (e:term) (t:term)
  : T.Tac term

val core_compute_tot_term_type (g:env) (t:term)
  : T.Tac typ

val core_check_tot_term (g:env) (e:term) (t:typ)
  : T.Tac unit

val is_non_informative (g:env) (c:comp)
  : T.Tac (option (squash (T.non_informative_token (elab_env g) (RTS.denote_term (elab_comp c)))))

val check_subtyping (g:env) (t1 t2 : term)
  : T.Tac (squash (subtyping_token g t1 t2))


val norm_well_typed_term
  (g:T.env) (steps : list norm_step) (t:term)
: T.Tac (t':term{T.equiv_token g (RTS.denote_term t) (RTS.denote_term t')})
module RT = FStar.Reflection.Typing
module PRU = Pulse.Reflection.Util

val norm_well_typed_term_alt
      (#g:T.env)
      (#t:T.term)
      (#eff:T.tot_or_ghost)
      (#k:Ghost.erased T.term)
      (ty:Ghost.erased (PRU.rt_typing g t (eff, Ghost.reveal k)))
      (steps:list norm_step)
: T.Tac (
      t':T.term &
      Ghost.erased (PRU.rt_typing g t' (eff, Ghost.reveal k)) &
      Ghost.erased (PRU.rt_related g t RT.R_Eq t')
    )