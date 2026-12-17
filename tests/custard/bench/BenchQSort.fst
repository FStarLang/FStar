module BenchQSort
(* Lean's qsort benchmark (tests/bench/qsort.lean, from "Counting Immutable
   Beans"), on 32-bit elements: for every size below n, an array built by
   pushes, sorted by swaps that update it in place while it is unique.
   Cherry stores the elements unboxed in the array, and returns the pair of
   partition point and array by value. *)
module U32 = FStar.UInt32
module IA = FStar.ImmutableArray
open FStar.UInt32

type arr = IA.t U32.t

let bad_rand (seed: U32.t) : U32.t = seed *%^ 1664525ul +%^ 1013904223ul

let rec mk_random (i: nat) (seed: U32.t) (a: arr) : Tot arr (decreases i) =
  if i = 0 then a else mk_random (i - 1) (bad_rand seed) (IA.push a (seed >>^ 1ul))

let swap (a: arr) (i j: nat{i < IA.length a /\ j < IA.length a})
  : b:arr{IA.length b == IA.length a} =
  let vi = IA.index a i in
  let vj = IA.index a j in
  IA.upd (IA.upd a i vj) j vi

let rec partition_aux (lo hi: nat) (pivot: U32.t) (a: arr{hi < IA.length a})
                      (i: nat{lo <= i}) (j: nat{i <= j /\ j <= hi})
  : Tot (r:(nat & arr){lo <= fst r /\ fst r <= hi /\ IA.length (snd r) == IA.length a})
        (decreases hi - j) =
  if j < hi then
    if IA.index a j < pivot then partition_aux lo hi pivot (swap a i j) (i + 1) (j + 1)
    else partition_aux lo hi pivot a i (j + 1)
  else (i, swap a i hi)

let partition (a: arr) (lo hi: nat{lo < hi /\ hi < IA.length a})
  : r:(nat & arr){lo <= fst r /\ fst r <= hi /\ IA.length (snd r) == IA.length a} =
  let mid = (lo + hi) / 2 in
  let a = if IA.index a mid < IA.index a lo then swap a lo mid else a in
  let a = if IA.index a hi < IA.index a lo then swap a lo hi else a in
  let a = if IA.index a mid < IA.index a hi then swap a mid hi else a in
  partition_aux lo hi (IA.index a hi) a lo lo

let rec qsort_aux (lo hi: nat) (a: arr{hi < IA.length a})
  : Tot (b:arr{IA.length b == IA.length a}) (decreases hi - lo) =
  if lo < hi then
    let (mid, a) = partition a lo hi in
    if mid >= hi then a
    else
      let a = qsort_aux lo mid a in
      qsort_aux (mid + 1) hi a
  else a

let qsort (a: arr) : arr =
  if IA.length a = 0 then a else qsort_aux 0 (IA.length a - 1) a

let rec sorted (a: arr) (i: nat{i < IA.length a}) : Tot bool (decreases IA.length a - i) =
  if i + 1 >= IA.length a then true
  else not (IA.index a (i + 1) < IA.index a i) && sorted a (i + 1)

let rec sizes (n i: nat) (seed acc: U32.t) : Tot U32.t (decreases n - i) =
  if i >= n then acc
  else
    let a = qsort (mk_random i seed (IA.of_list [])) in
    if IA.length a = 0 then sizes n (i + 1) (seed +%^ 1ul) acc
    else if sorted a 0 then
      sizes n (i + 1) (seed +%^ 1ul) ((acc *%^ 31ul) +%^ IA.index a (IA.length a / 2))
    else 0ul

let rec reps (r: nat) (n: nat) (k acc: U32.t) : Tot U32.t (decreases r) =
  if r = 0 then acc else reps (r - 1) n (k +%^ 1ul) ((acc *%^ 31ul) +%^ sizes n 0 k 0ul)

let main () : U32.t =
  if reps 150 400 0ul 0ul = 2538356074ul then 0ul else 1ul
