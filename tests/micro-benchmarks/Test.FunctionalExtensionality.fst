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
module Test.FunctionalExtensionality
open FStar.FunctionalExtensionality
module F = FStar.FunctionalExtensionality

#set-options "--warn_error -288" // has_type

(* Functions are equal to their eta-expansions *)
let eta_is_eq #a (#b:a -> Type) (f: (x:a -> b x)) = assert (f == (fun (x:a) -> f x))
let eta_is_eq_2 (#a #b #c:Type) (f: a -> b -> c) = assert (f == (fun x y -> f x y))

(* ... and to any function that is pointwise equal. [F.feq] triggers the lemma,
   and it can also be called. *)
let ext_assert (#a #b:Type) (f g: a -> b)
  : Lemma (requires forall x. f x == g x) (ensures f == g)
  = assert (F.feq f g)

let ext_call (#a:Type) (#b:a -> Type) (f g: (x:a -> b x))
  : Lemma (requires forall x. f x == g x) (ensures f == g)
  = F.extensionality a b f g

let ext_ghost (#a:Type) (#b:a -> Type) (f g: (x:a -> GTot (b x)))
  : Lemma (requires forall x. f x == g x) (ensures f == g)
  = F.extensionality_g a b f g

let ext_2 (#a #b #c:Type) (f g: a -> b -> c)
  : Lemma (requires forall x y. f x y == g x y) (ensures f == g)
  = introduce forall x. f x == g x with F.extensionality _ _ (f x) (g x);
    F.extensionality _ _ f g

(* Using a function at a smaller domain restricts it. The restriction is equal
   to the eta-expansion at the smaller domain, and not to the function. *)
assume val f1 : int -> int
assume val g1 : nat -> int

let restriction = assert (eq2 #(nat -> int) f1 (fun (x:nat) -> f1 x))

[@@expect_failure [19]]
let restriction_is_different = assert (has_type f1 (nat -> int))

[@@expect_failure [19]]
let unable_to_extend_equality_to_larger_domains (x:int) =
  assume (eq2 #(nat -> int) f1 g1);
  assume (forall (y:nat). g1 y == 0);
  assert (f1 x == 0)

let equality_on_smaller_domain (x:nat) =
  assume (eq2 #(nat -> int) f1 g1);
  assert ((f1 <: (nat -> int)) x == g1 x);
  assert (f1 x == g1 x)

let shrinking_domains =
  assume (eq2 #(nat -> int) f1 g1);
  introduce forall (x:pos). f1 x == g1 x
  with assert ((f1 <: (nat -> int)) x == g1 x);
  F.extensionality pos (fun _ -> int) f1 g1

(* Two functions on [int] that agree on [nat] have equal restrictions. This
   used to be unsound in combination with extensionality (#1542). *)
let f2 (x:int) : int = x
let g2 (x:int) : int = if x < 0 then 0 else x

let restrictions_equal =
  F.extensionality nat (fun _ -> int) (fun x -> f2 x) (fun x -> g2 x)

[@@expect_failure [19]]
let functions_equal = restrictions_equal; assert (f2 == g2)

(* Functions are covariant in their codomain. *)
let sub_codomain (f: int -> nat) : (int -> int) = f
let sub_codomain_is_identity (f: int -> nat) = assert (has_type f (int -> int))

(* The names for restricted functions are kept for compatibility. *)
let compat_sub (f: int ^-> int) : (nat ^-> int) = f
let compat_on (#a #b:Type) (f: a -> b) = assert (on a f == f)
let compat_on_dom (#a:Type) (#b:a -> Type) (f: (x:a -> b x)) = assert (on_dom a f == f)
let compat_codomain (f: int ^-> nat) : (int ^-> int) = f

[@@"opaque_to_smt"]
let f_1542 (x:int) :int = x + 1
let test_1542 () =
  assert_norm ((on int f_1542) 1 == 2);
  assert_norm (F.on_domain int f_1542 3 == 4)
