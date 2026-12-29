module RangeConstB

open FStar.Range

(* Range constants used to be numbered in the SMT encoding, by a counter that
   started over for every module. So one of these was equal to RangeConstA.a. *)
let b0 : range = range_of 1
let b1 : range = range_of 1
let b2 : range = range_of 1

[@@expect_failure [19]]
let bug0 () : Lemma (RangeConstA.a == b0) = ()
[@@expect_failure [19]]
let bug1 () : Lemma (RangeConstA.a == b1) = ()
[@@expect_failure [19]]
let bug2 () : Lemma (RangeConstA.a == b2) = ()

(* All range constants are well-typed. *)
let typed (x:int) : Lemma (let r : range = range_of x in r == r) = ()
