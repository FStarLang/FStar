-- Lean port of BenchQSort.fst, after Lean's tests/bench/qsort.lean.

abbrev Elem := UInt64

def badRand (seed : Elem) : Elem := seed * 1664525 + 1013904223

def mkRandom : Nat → Elem → Array Elem → Array Elem
  | 0, _, a => a
  | i + 1, seed, a => mkRandom i (badRand seed) (a.push (seed >>> 33))

partial def partitionAux (hi : Nat) (pivot : Elem) (a : Array Elem) (i j : Nat) : Nat × Array Elem :=
  if j < hi then
    if a[j]! < pivot then partitionAux hi pivot (a.swapIfInBounds i j) (i + 1) (j + 1)
    else partitionAux hi pivot a i (j + 1)
  else (i, a.swapIfInBounds i hi)

def partition (a : Array Elem) (lo hi : Nat) : Nat × Array Elem :=
  let mid := (lo + hi) / 2
  let a := if a[mid]! < a[lo]! then a.swapIfInBounds lo mid else a
  let a := if a[hi]! < a[lo]! then a.swapIfInBounds lo hi else a
  let a := if a[mid]! < a[hi]! then a.swapIfInBounds mid hi else a
  partitionAux hi a[hi]! a lo lo

partial def qsortAux (lo hi : Nat) (a : Array Elem) : Array Elem :=
  if lo < hi then
    let (mid, a) := partition a lo hi
    if mid >= hi then a
    else
      let a := qsortAux lo mid a
      qsortAux (mid + 1) hi a
  else a

def qsort (a : Array Elem) : Array Elem :=
  if a.size = 0 then a else qsortAux 0 (a.size - 1) a

partial def sorted (a : Array Elem) (i : Nat) : Bool :=
  if i + 1 >= a.size then true
  else !(a[i + 1]! < a[i]!) && sorted a (i + 1)

partial def sizes (n i : Nat) (seed acc : UInt64) : UInt64 :=
  if i >= n then acc
  else
    let a := qsort (mkRandom i seed #[])
    if a.size = 0 then sizes n (i + 1) (seed + 1) acc
    else if sorted a 0 then sizes n (i + 1) (seed + 1) (acc * 31 + a[a.size / 2]!)
    else 0

def reps : Nat → Nat → UInt64 → UInt64 → UInt64
  | 0, _, _, acc => acc
  | r + 1, n, k, acc => reps r n (k + 1) (acc * 31 + sizes n 0 k 0)

def main : IO UInt32 :=
  return if reps 150 400 0 0 = 10937164134212601806 then 0 else 1
