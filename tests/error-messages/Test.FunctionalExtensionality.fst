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
module F = FStar.FunctionalExtensionality

assume val f1 : int -> int
assume val g1 : nat -> int

(* Pointwise equal functions are equal, but only on their domain. *)
[@@expect_failure [19]]
let unable_to_extend_equality_to_larger_domains (x:int) =
  assume (eq2 #(nat -> int) f1 g1);
  assume (forall (y:nat). g1 y == 0);
  assert (f1 x == 0)

[@@expect_failure [19]]
let not_pointwise_equal (f g: int -> int) =
  assume (forall (x:nat). f x == g x);
  assert (F.feq f g)
