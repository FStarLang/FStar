// Koka port of BenchQSort.fst, in the style of Lean's qsort.lean.  Koka's
// vectors have no push, so the array is allocated at its size and filled;
// swap updates the vector in place when it is unique.
import std/num/int32

fun bad-rand(seed : int32) : int32
  seed * 1664525.int32 + 1013904223.int32

fun mk-random(n : int, seed0 : int32) : exn vector<int32>
  var a := vector(n, 0.int32)
  var seed := seed0
  for(0, n - 1) fn(i)
    a[i] := shr(seed, 1)
    seed := bad-rand(seed)
  a

fun swap(v : vector<int32>, i : int, j : int) : exn vector<int32>
  val vi = v[i]
  val vj = v[j]
  var a := v
  a[i] := vj
  a[j] := vi
  a

fun partition-aux(hi : int, pivot : int32, a : vector<int32>, i : int, j : int) : <exn,div> (int, vector<int32>)
  if j < hi then
    if a[j] < pivot then partition-aux(hi, pivot, swap(a, i, j), i + 1, j + 1)
    else partition-aux(hi, pivot, a, i, j + 1)
  else (i, swap(a, i, hi))

fun partition(a0 : vector<int32>, lo : int, hi : int) : <exn,div> (int, vector<int32>)
  val mid = (lo + hi) / 2
  val a1 = if a0[mid] < a0[lo] then swap(a0, lo, mid) else a0
  val a2 = if a1[hi] < a1[lo] then swap(a1, lo, hi) else a1
  val a3 = if a2[mid] < a2[hi] then swap(a2, mid, hi) else a2
  partition-aux(hi, a3[hi], a3, lo, lo)

fun qsort-aux(lo : int, hi : int, a : vector<int32>) : <exn,div> vector<int32>
  if lo < hi then
    val (mid, a1) = partition(a, lo, hi)
    if mid >= hi then a1
    else qsort-aux(mid + 1, hi, qsort-aux(lo, mid, a1))
  else a

fun qsort(a : vector<int32>) : <exn,div> vector<int32>
  if a.length == 0 then a else qsort-aux(0, a.length - 1, a)

fun sorted(a : vector<int32>, i : int) : <exn,div> bool
  if i + 1 >= a.length then True
  else !(a[i + 1] < a[i]) && sorted(a, i + 1)

fun sizes(n : int, i : int, seed : int32, acc : int32) : <exn,div> int32
  if i >= n then acc
  else
    val a = qsort(mk-random(i, seed))
    if a.length == 0 then sizes(n, i + 1, seed + 1.int32, acc)
    elif sorted(a, 0) then sizes(n, i + 1, seed + 1.int32, acc * 31.int32 + a[a.length / 2])
    else 0.int32

fun reps(r : int, n : int, k : int32, acc : int32) : <exn,div> int32
  if r == 0 then acc
  else reps(r - 1, n, k + 1.int32, acc * 31.int32 + sizes(n, 0, k, 0.int32))

extern exit-failure() : io ()
  c inline "exit(1)"

fun main() : io ()
  // 2538356074 as a signed 32-bit integer
  if reps(150, 400, 0.int32, 0.int32) == -1756611222.int32 then ()
  else exit-failure()
