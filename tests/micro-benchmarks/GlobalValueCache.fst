module GlobalValueCache

(* The normalizer computes the value of a top-level definition once per
   normalization context, see FStar.Stubs.Tactics.V2.Builtins.new_norm_ctx. *)

open FStar.Tactics.V2

let rec sum (n:nat) : Tot nat =
  if n = 0 then 0 else n + sum (n - 1)

let a = sum 2000
let b = [a; a; a; a]
let identity (#a:Type) (x:a) = x
let increment (x:int) = x + 1
let choose (b:bool) (x:int) (y:int) =
  if b then (fun (z:int) -> x + z) else (fun (z:int) -> y + z)
let add_seven = (choose true 7 11 <: int -> int)
noeq type pair = | Pair : int -> int -> pair
let partial = Pair 1
let constructor = Pair
let values : list int = [a; a]
let booleans : list bool = [true; false]
let list_alias = list
let low : list_alias int = [1; 2]
let high : list_alias Type0 = [int; bool]
let arithmetic = 5 + 1
let annotated = (5 + 1 <: int)
let captured = (fun (x:int) -> x + 1) 6
let nested = norm [delta; iota; zeta; unascribe] arithmetic
let functions : list (int -> int) = [(fun (x:int) -> x + a)]
let functions_value : list (int -> int) = [(fun (x:int) -> x + 2001000)]

let compute (#a:Type) (x:a) =
  norm [primops; iota; delta; zeta] x

(* Without sharing, [node20] takes 2^20 steps. *)
let node0 : int = 1
let node1 = node0 + node0
let node2 = node1 + node1
let node3 = node2 + node2
let node4 = node3 + node3
let node5 = node4 + node4
let node6 = node5 + node5
let node7 = node6 + node6
let node8 = node7 + node7
let node9 = node8 + node8
let node10 = node9 + node9
let node11 = node10 + node10
let node12 = node11 + node11
let node13 = node12 + node12
let node14 = node13 + node13
let node15 = node14 + node14
let node16 = node15 + node15
let node17 = node16 + node16
let node18 = node17 + node17
let node19 = node18 + node18
let node20 = node19 + node19

(* Definitions whose values are functions: without sharing, [step20] takes
   2^20 steps. *)
let pick (f g : int -> int) : int -> int = if f 0 = g 0 then f else g
let step0 : int -> int = fun (x:int) -> x + 1
let step1 = pick step0 step0
let step2 = pick step1 step1
let step3 = pick step2 step2
let step4 = pick step3 step3
let step5 = pick step4 step4
let step6 = pick step5 step5
let step7 = pick step6 step6
let step8 = pick step7 step7
let step9 = pick step8 step8
let step10 = pick step9 step9
let step11 = pick step10 step10
let step12 = pick step11 step11
let step13 = pick step12 step12
let step14 = pick step13 step13
let step15 = pick step14 step14
let step16 = pick step15 step15
let step17 = pick step16 step16
let step18 = pick step17 step17
let step19 = pick step18 step18
let step20 = pick step19 step19

#push-options "--no_smt"
let _ = assert_norm (compute (step20 5) == 6)
let _ = assert_norm (compute node20 == 1048576)
let _ = assert_norm
  (norm [primops; iota; delta; zeta; weak] node20 == 1048576)
let _ = assert_norm (compute a == 2001000)
let _ = assert_norm (compute b == [2001000; 2001000; 2001000; 2001000])
let _ = assert_norm (compute (increment 5 + increment 99) == 106)
let _ = assert_norm (compute (identity 7) == 7)
let _ = assert_norm (compute (identity true) == true)
let _ = assert_norm (compute add_seven 5 + compute add_seven 99 == 118)
let _ = assert_norm (compute add_seven 0 == 7)
let _ = assert_norm (Pair?._1 (compute partial 5) + Pair?._1 (compute partial 99) == 104)
let _ = assert_norm (Pair?._0 (compute partial 5) + Pair?._0 (compute partial 99) == 2)
let _ = assert_norm (Pair?._1 (compute constructor 2 5) + Pair?._1 (compute constructor 3 99) == 104)
let _ = assert_norm (compute values == [2001000; 2001000])
let _ = assert_norm (compute booleans == [true; false])
let _ = assert_norm (compute low == [1; 2])
let _ = assert_norm (compute high == [int; bool])
let _ = assert (a == 2001000) by (FStar.Tactics.V2.compute (); trefl ())

(* A value is only reused under the same steps. *)
let _ = assert True by (
  let t = norm_term [delta; iota; zeta; primops; unascribe] (`arithmetic) in
  guard (term_eq t (`6));
  let t = norm_term [delta; iota; zeta; unascribe] (`arithmetic) in
  guard (term_eq t (`(5 + 1))))

let _ = assert True by (
  let t = norm_term [delta; iota; zeta; primops; unascribe] (`annotated) in
  guard (term_eq t (`6));
  let t = norm_term [delta; iota; zeta; primops] (`annotated) in
  guard (not (term_eq t (`6))))

(* Exposing a constructor through a projector does not cache a partial value. *)
let _ = assert_norm
  (norm [delta; iota; zeta] (Pair?._1 (Pair 0 captured)) == 7)
let _ = assert True by (
  let t = norm_term [delta; iota; zeta; unascribe] (`captured) in
  guard (term_eq t (`(6 + 1))))

(* A nested request with other steps neither uses nor fills the outer table. *)
let _ = assert_norm (compute (nested + arithmetic) == 12)
let _ = assert_norm (compute arithmetic == 6)

(* A context is reused across normalizations. *)
let _ = assert True by (
  let ctx = new_norm_ctx [delta; iota; zeta; primops; unascribe] in
  let t = norm_term_with_ctx ctx (`node20) in
  guard (term_eq t (`1048576));
  let t = norm_term_with_ctx ctx (`(node20 + a)) in
  guard (term_eq t (`3049576));
  let t = norm_term_with_ctx ctx (`(identity node19)) in
  guard (term_eq t (`524288)))

(* Values are recorded weakly: a strong normalization continues from the
   value that a match scrutinee recorded, under the lambda. *)
let _ = assert True by (
  let ctx = new_norm_ctx [delta; iota; zeta; primops] in
  let t = norm_term_with_ctx ctx (`(match functions with | [] -> 0 | _ :: _ -> 1)) in
  guard (term_eq t (`1));
  let t = norm_term_with_ctx ctx (`functions) in
  let expected = norm_term [delta; iota; zeta; primops] (`functions_value) in
  guard (term_eq t expected))

let _ = assert (node20 == 1048576) by (
  let ctx = new_norm_ctx [delta; iota; zeta; primops] in
  norm_with_ctx ctx;
  trefl ())
#pop-options
