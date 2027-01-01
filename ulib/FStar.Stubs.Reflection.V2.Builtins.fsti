(*
   Copyright 2008-2018 Microsoft Research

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
module FStar.Stubs.Reflection.V2.Builtins

open FStar.Order
open FStar.Stubs.Syntax.Syntax
open FStar.VConfig
open FStar.Stubs.Reflection.Types
open FStar.Stubs.Reflection.V2.Data

(*** Views ***)

(* NOTE: You probably want inspect/pack from FStar.Tactics, which work
 * over a fully named representation. If you use these, you have to
 * work with de Bruijn indices (using Tv_BVar). The only reason these
 * two exists is that they can be made Tot, and hence can be used in
 * specifications. *)

(** "Inspecting" a term: reveal one level of its syntax via the type
term_view.

Crucially, this function guarantees that the result "precedes" the
argument, since it is morally exposing the subterms of [t] in the view.
This can be justified by this model of [term] and [term_view]:

  type term = | Pack of term_view
  let pack_ln = Pack
  let inspect_ln (Pack tv) = tv

Where inspect_ln would give exactly this guarantee on its result. Of
course, the [term] type is actually implemented via internal F* terms,
but the inspect and pack should be consistent with this model.
*)

(* Views *)
val inspect_ln     : (t:term) -> tv:term_view{tv << t}
val pack_ln        : term_view -> term

val inspect_comp   : (c:comp) -> cv:comp_view{cv << c}
val pack_comp      : comp_view -> comp

val inspect_sigelt : sigelt -> sigelt_view
val pack_sigelt    : sv:sigelt_view{~(Unk? sv)} -> sigelt

val inspect_fv     : fv -> name
val pack_fv        : name -> fv

val inspect_namedv : v:namedv -> nv:namedv_view {nv << v}
val pack_namedv    : namedv_view -> namedv

val inspect_bv     : v:bv -> bvv:bv_view {bvv << v}
val pack_bv        : bv_view -> bv

val inspect_lb     : lb:letbinding -> lbv:lb_view {lbv << lb}
val pack_lb        : lb_view -> letbinding

val inspect_binder : b:binder -> bv:binder_view {bv << b}
val pack_binder    : binder_view -> binder

val inspect_universe : u:universe -> uv:universe_view{uv << u}
val pack_universe    : universe_view -> universe

val inspect_ident : i:ident -> iv:ident_view{iv << i}
val pack_ident    : ident_view -> ident

(* Inspecting a packed view gives back the view.

   There are no lemmas for the other direction. Packing the view of a term does
   not give back the same term: views omit ranges and other data that is
   visible to pure code, e.g. via [range_of_term]. State properties of terms
   using their denotation instead, see [denote_term] in
   FStar.Reflection.TermSpec. *)

(* The views that [pack_ln] represents exactly. It turns [Tv_UInst fv []] into
   [Tv_FVar fv], and [Tv_Unsupp] into [Tv_Unknown]. The number in [Tv_Uvar] is
   ignored, since it is already determined by the other argument. *)
let packable (tv:term_view) : bool =
  match tv with
  | Tv_UInst _ [] -> false
  | Tv_Uvar _ _ -> false
  | Tv_Unsupp -> false
  | _ -> true

val inspect_pack_inv : (tv:term_view{packable tv}) -> Lemma (inspect_ln (pack_ln tv) == tv)

(* [comp_view] mirrors [comp_typ] field for field, so this holds
   unconditionally. *)
val inspect_pack_comp_inv (cv:comp_view) : Lemma (inspect_comp (pack_comp cv) == cv)

val inspect_pack_namedv (xv:namedv_view) : Lemma (inspect_namedv (pack_namedv xv) == xv)

val inspect_pack_bv (xv:bv_view) : Lemma (inspect_bv (pack_bv xv) == xv)

val inspect_pack_binder (bview:binder_view) : Lemma (inspect_binder (pack_binder bview) == bview)

val inspect_pack_fv (nm:name) : Lemma (ensures inspect_fv (pack_fv nm) == nm)

val inspect_pack_universe (uv:universe_view) : Lemma (inspect_universe (pack_universe uv) == uv)

val inspect_pack_ident (uv:ident_view) : Lemma (inspect_ident (pack_ident uv) == uv)

val inspect_pack_lb (lbv:lb_view) : Lemma (inspect_lb (pack_lb lbv) == lbv)

(* This does not hold for [Sg_Inductive], which is packed into a bundle
   containing the type and its constructors. Inspecting that gives [Unk]. *)
val inspect_pack_sigelt (sev:sigelt_view { ~ (Unk? sev) /\ ~ (Sg_Inductive? sev) })
  : Lemma (inspect_sigelt (pack_sigelt sev) == sev)

val simple_binder_defn (b:binder) :
  Lemma (binder_is_simple b <==>
          BQ_Explicit? (inspect_binder b).qual /\ Nil? (inspect_binder b).attrs)
        [SMTPat (binder_is_simple b)]

(** These are equivalent to [String.concat "."], [String.split ['.']]
 * and [String.compare]. We're only taking them as primitives to break
 * the dependency of Reflection/Tactics into FStar.String, which
 * pulls a LOT of modules. *)
val implode_qn     : list string -> string
val explode_qn     : string -> list string
val compare_string : s1:string -> s2:string -> x:int{x == 0 <==> s1 == s2}

(** Lookup a top-level definition in the environment (not necessarily
a type) *)
val lookup_typ            : env -> name -> option sigelt

(** Compare two bvs by their index. This should really not be a
primitive, and just use inspect to compare the index field. *)
[@@(deprecated "Use FStar.Reflection.V2.Derived.compare_bv")]
val compare_bv            : bv -> bv -> order

(** (As above.) Compare two namedv by their uniq. This should really not
be a primitive, and just use inspect to compare the uniq field. *)
[@@(deprecated "Use FStar.Reflection.V2.Derived.compare_namedv")]
val compare_namedv        : namedv -> namedv -> order

(** Returns all bindings in an environment *)
val vars_of_env           : env -> list binding

(** Returns the current module of an environment. *)
val moduleof              : env -> name

(** Returns all top-level sigelts marked with a given attribute. The
criterion used is that the [attr] attribute MUST be a top-level name
(Tv_FVar) and any sigelt that has an attribute with [attr] (possibly
applied) is returned. The sigelt can then be inspect to find the
arguments to the attribute, if needed.

Used e.g. to find all typeclass instances, and read their functional
dependencies. *)
val lookup_attr_ses       : attr:term -> env -> list sigelt

(** As [lookup_attr_ses], but just returns the name associated
to the sigelts. *)
val lookup_attr           : term -> env -> list fv

(** Returns all top-level names in an environment. *)
val all_defs_in_env       : env -> list fv

(** Returns all top-level names in a given module. *)
val defs_in_module        : env -> name -> list fv

(** Return all module names which are opened in the given scope. *)
val env_open_modules      : env -> list name

(** [push_binding] extends the environment with a single binding.
This is useful as one traverses the syntax of a term,
pushing bindings as one traverses (and opens) a binder in a lambda,
match, etc. *)
val push_binding          : env -> binding -> env
val push_namedv           : env -> namedv -> env

(** Attributes are terms, not to be confused with Prims.attribute. *)
val sigelt_attrs     : sigelt -> list term
val set_sigelt_attrs : list term -> sigelt -> sigelt

(** Setting and reading qualifiers from sigelts *)
val sigelt_quals     : sigelt -> list qualifier
val set_sigelt_quals : list qualifier -> sigelt -> sigelt

(** Obtains the vconfig under which a particular sigelt was typechecked.
    This function returns None if "--record_options" was not on when
    typechecking the sigelt. *)
val sigelt_opts : sigelt -> option vconfig

(** Embed a vconfig as a term, for instance to use it with the check_with attribute *)
val embed_vconfig : vconfig -> term

(** Apply a substitution on a term *)
val subst_term : subst_t -> term -> term

(** Apply a substitution on a computation. TODO: userspace? *)
val subst_comp : subst_t -> comp -> comp

(** Get the range of a term, i.e., the source location where it was defined. *)
val range_of_term : term -> range

(** Get the range of a sigelt, i.e., the source location where it was defined. *)
val range_of_sigelt : sigelt -> range
