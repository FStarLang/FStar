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
module RangeOf

open FStar.Range
open FStar.Tactics.V2

(* This is very basic, but we cannot really test that we assign
 * proper ranges because we keep them completely opaque to 
 * guarantee soundness. *)

let x : int = 42
let y : int = 43

let r1 : range = range_of x
let r2 : range = range_of y

(* Both of these should fail, ranges are opaque *)
(* let _ = assert (r1 == r2) *)
(* let _ = assert (r1 =!= r2) *)

let z = set_range_of y (range_of x)

let r3 = set_range_of r1 r2

(* Setting ranges has no observable behaviour *)
let _ = assert (z == y)
let _ = assert (z =!= x)
let _ = assert (r1 == r3) // Succeeds, even if opaque they are definitionally equal.

(* These two fail since they are only typeable if fully applied *)
(* let r = range_of *)
(* let s = set_range_of *)

(* [set_range_of] only sets the use range of a term, in NBE as in the
   normalizer, so [explode] (which reads the def range) gives the same
   answer in both. NBE used to replace the whole range, proving False. *)
let r0 : range = mk_range "x" 100 1 100 2
let r4 : range = range_of (set_range_of 1 r0)
let line (r:range) : int = let (_, l, _, _, _) = explode r in l

[@@expect_failure [19]]
let nbe_set_range_of_differs () : Lemma False =
  norm_spec [delta; primops; iota; zeta] (line r4);
  norm_spec [nbe; delta; primops; iota; zeta] (line r4);
  assert (norm [delta; primops; iota; zeta] (line r4) <> norm [nbe; delta; primops; iota; zeta] (line r4))

let nbe_set_range_of_agrees ()
  : Lemma (norm [delta; primops; iota; zeta] (line r4) == norm [nbe; delta; primops; iota; zeta] (line r4)) =
  norm_spec [delta; primops; iota; zeta] (line r4);
  norm_spec [nbe; delta; primops; iota; zeta] (line r4)

(* Ranges are observable through [explode], so [range_of e] must reduce to the
   same range whatever reduction strategy is used: the range of the [range_of]
   application itself, not that of the value [e] reduces to. NBE used to give
   the range of the argument at each call site of [f], although [f 1 == f 2]. *)
let f (x:int) : range = range_of x

let f_const () = assert (f 1 == f 2)

[@@expect_failure [19]]
let nbe_differ () =
  assert (line (f 1) <>
          line (f 2)) by (FStar.Tactics.V2.norm [nbe; delta; zeta; iota; primops])

let nbe_same () =
  assert (line (f 1) ==
          line (f 2)) by (FStar.Tactics.V2.norm [nbe; delta; zeta; iota; primops])

let norm_same () =
  assert (line (f 1) ==
          line (f 2)) by (FStar.Tactics.V2.compute ())

let nbe_norm_agree () =
  assert (line (f 1) == 70) by (FStar.Tactics.V2.norm [nbe; delta; zeta; iota; primops]);
  assert (line (f 1) == 70) by (FStar.Tactics.V2.compute ())

(* The value of [range_of e] is the position of [e], so equal arguments
 * are not enough for the ranges to be equal. *)
let q4 : range = range_of 1
let q5 : range = range_of 1

let _ = assert (q4 == q4) by (norm [delta; simplify]; trivial ())
[@@expect_failure [228]]
let _ = assert (q4 == q5) by (norm [delta; simplify]; trivial ())
