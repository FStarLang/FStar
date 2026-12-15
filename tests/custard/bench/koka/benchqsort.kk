// Koka port of BenchQSort.fst, in the style of Lean's qsort.lean.  Koka's
// vectors have no push, so the array is allocated at its size and filled;
// swap updates the vector in place when it is unique.
import std/num/int64

fun bad-rand(seed : int64) : int64
  seed * 1664525.int64 + 1013904223.int64

fun mk-random(n : int, seed0 : int64) : exn vector<int64>
  var a := vector(n, 0.int64)
  var seed := seed0
  for(0, n - 1) fn(i)
    a[i] := shr(seed, 33)
    seed := bad-rand(seed)
  a

fun swap(v : vector<int64>, i : int, j : int) : exn vector<int64>
  val vi = v[i]
  val vj = v[j]
  var a := v
  a[i] := vj
  a[j] := vi
  a

fun partition-aux(hi : int, pivot : int64, a : vector<int64>, i : int, j : int) : <exn,div> (int, vector<int64>)
  if j < hi then
    if a[j] < pivot then partition-aux(hi, pivot, swap(a, i, j), i + 1, j + 1)
    else partition-aux(hi, pivot, a, i, j + 1)
  else (i, swap(a, i, hi))

fun partition(a0 : vector<int64>, lo : int, hi : int) : <exn,div> (int, vector<int64>)
  val mid = (lo + hi) / 2
  val a1 = if a0[mid] < a0[lo] then swap(a0, lo, mid) else a0
  val a2 = if a1[hi] < a1[lo] then swap(a1, lo, hi) else a1
  val a3 = if a2[mid] < a2[hi] then swap(a2, mid, hi) else a2
  partition-aux(hi, a3[hi], a3, lo, lo)

fun qsort-aux(lo : int, hi : int, a : vector<int64>) : <exn,div> vector<int64>
  if lo < hi then
    val (mid, a1) = partition(a, lo, hi)
    if mid >= hi then a1
    else qsort-aux(mid + 1, hi, qsort-aux(lo, mid, a1))
  else a

fun qsort(a : vector<int64>) : <exn,div> vector<int64>
  if a.length == 0 then a else qsort-aux(0, a.length - 1, a)

fun sorted(a : vector<int64>, i : int) : <exn,div> bool
  if i + 1 >= a.length then True
  else !(a[i + 1] < a[i]) && sorted(a, i + 1)

fun sizes(n : int, i : int, seed : int64, acc : int64) : <exn,div> int64
  if i >= n then acc
  else
    val a = qsort(mk-random(i, seed))
    if a.length == 0 then sizes(n, i + 1, seed + 1.int64, acc)
    elif sorted(a, 0) then sizes(n, i + 1, seed + 1.int64, acc * 31.int64 + a[a.length / 2])
    else 0.int64

fun reps(r : int, n : int, k : int64, acc : int64) : <exn,div> int64
  if r == 0 then acc
  else reps(r - 1, n, k + 1.int64, acc * 31.int64 + sizes(n, 0, k, 0.int64))

extern exit-failure() : io ()
  c inline "exit(1)"

fun main() : io ()
  // 10937164134212601806 as a signed 64-bit integer
  if reps(150, 400, 0.int64, 0.int64) == -7509579939496949810.int64 then ()
  else exit-failure()
