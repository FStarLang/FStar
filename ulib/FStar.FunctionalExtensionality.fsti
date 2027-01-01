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

module FStar.FunctionalExtensionality

/// Functional extensionality: functions that are pointwise equal are equal.
///
/// A function in F* has exactly one domain, the one in its type: there is no
/// subtyping on the domains of arrows, e.g., [int -> int] is not a subtype of
/// [nat -> int]. Where an [f : int -> int] is used as a [nat -> int], F*
/// elaborates it to its restriction [fun (x:nat) -> f x], a different function.
/// So, [f] and [g] of type [x:a -> b x] being equal on [a] is all there is to
/// [f == g], and extensionality holds for all functions.
///
/// It is not an axiom of this module: it is proven by rewriting under the
/// binder in [fun x -> f x], using that [f == (fun x -> f x)].
///
/// This module used to provide extensionality only for functions explicitly
/// restricted to their domain, as subtyping allowed a function to be defined
/// outside the domain given by its type (see issues #1542 and #5239). The
/// names it used for that purpose are kept at the end of this file, for
/// compatibility.

(** The type of total, dependent functions *)
unfold
let arrow (a: Type) (b: (a -> Type)) = x: a -> Tot (b x)

(** [feq f g]: pointwise equality of [f] and [g] *)
let feq (#a: Type) (#b: (a -> Type)) (f g: arrow a b) = forall x. {:pattern (f x)\/(g x)} f x == g x

(** Functional extensionality. Mentioning [feq f g], e.g., in an [assert],
    triggers it. *)
val extensionality (a: Type) (b: (a -> Type)) (f g: arrow a b)
    : Lemma (feq f g <==> f == g) [SMTPat (feq #a #b f g)]

(** The type of ghost, total, dependent functions *)
unfold
let arrow_g (a: Type) (b: (a -> Type)) = x: a -> GTot (b x)

(** [feq_g f g]: pointwise equality of the ghost functions [f] and [g] *)
let feq_g (#a: Type) (#b: (a -> Type)) (f g: arrow_g a b) =
  forall x. {:pattern (f x)\/(g x)} f x == g x

(** Functional extensionality for ghost functions *)
val extensionality_g (a: Type) (b: (a -> Type)) (f g: arrow_g a b)
    : Lemma (feq_g f g <==> f == g) [SMTPat (feq_g #a #b f g)]

(**** Compatibility

  Every function is restricted to its domain, so restricting a function is the
  identity, and the type of restricted functions is just the type of functions.
  New code does not need any of these. *)

[@@ (deprecated "Use arrow instead")]
let efun (a: Type) (b: (a -> Type)) = arrow a b

[@@ (deprecated "Use arrow_g instead")]
let efun_g (a: Type) (b: (a -> Type)) = arrow_g a b

unfold
let on_domain (a: Type) (#b: (a -> Type)) (f: arrow a b) : Tot (arrow a b) = f

unfold
let on_dom (a: Type) (#b: (a -> Type)) (f: arrow a b) : Tot (arrow a b) = f

unfold
let on (a #b: Type) (f: (a -> Tot b)) : Tot (a -> Tot b) = f

unfold
let is_restricted (a: Type) (#b: (a -> Type)) (f: arrow a b) : prop = True

unfold
let restricted_t (a: Type) (b: (a -> Type)) = arrow a b

unfold
let ( ^-> ) (a b: Type) = a -> Tot b

unfold
let on_domain_g (a: Type) (#b: (a -> Type)) (f: arrow_g a b) : Tot (arrow_g a b) = f

unfold
let on_dom_g (a: Type) (#b: (a -> Type)) (f: arrow_g a b) : Tot (arrow_g a b) = f

unfold
let on_g (a #b: Type) (f: (a -> GTot b)) : Tot (a -> GTot b) = f

unfold
let is_restricted_g (a: Type) (#b: (a -> Type)) (f: arrow_g a b) : prop = True

unfold
let restricted_g_t (a: Type) (b: (a -> Type)) = arrow_g a b

unfold
let ( ^->> ) (a b: Type) = a -> GTot b
