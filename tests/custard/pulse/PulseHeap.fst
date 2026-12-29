(* Sorting and heaps written once for any [indexable] container and any
   [total_order]: insertion sort on an array, a slice and a vector, heap sort in
   place, and a priority queue. [main] checks each result. *)
module PulseHeap
#lang-pulse
open Pulse
open Pulse.Lib.TotalOrder
open FStar.Order
module A = Pulse.Lib.Array
module S = Pulse.Lib.Slice
module V = Pulse.Lib.Vec
module SZ = FStar.SizeT
module U32 = FStar.UInt32
module IS = Pulse.Lib.InsertionSort
module BH = Pulse.Lib.BinaryHeap
module PQ = Pulse.Lib.PriorityQueue
open Pulse.Lib.Indexable { indexable, indexable_array, indexable_slice, indexable_vec }

let compare_u32 (x y: U32.t) : order =
  if U32.lt x y then Lt else if x = y then Eq else Gt

instance total_order_u32 : total_order U32.t = {
  compare = compare_u32;
  properties = ();
}

let empty_is_heap (s: Seq.seq U32.t)
  : Lemma (BH.is_heap (Seq.slice s 0 0)) = ()

(* Builds a heap, then pops everything: each minimum lands after the rest. *)
fn heap_sort (#c: Type0) {| indexable c U32.t |} (a: c) (len: SZ.t)
  (#s: erased (Seq.seq U32.t) { Seq.length s == SZ.v len })
  requires a |-> s
  ensures exists* s'. (a |-> s') ** pure (Seq.length s' == Seq.length s)
{
  empty_is_heap s;
  let mut n = 0sz;
  while (SZ.lt !n len)
    invariant exists* vn s'. n |-> vn ** (a |-> s') ** pure (
      SZ.v vn <= SZ.v len /\ Seq.length s' == SZ.v len /\
      BH.is_heap (Seq.slice s' 0 (SZ.v vn)))
    decreases (SZ.v len - SZ.v !n)
  {
    let m = SZ.add !n 1sz;
    BH.push a m;
    n := m;
  };
  while (SZ.gt !n 0sz)
    invariant exists* vn s'. n |-> vn ** (a |-> s') ** pure (
      SZ.v vn <= SZ.v len /\ Seq.length s' == SZ.v len /\
      BH.is_heap (Seq.slice s' 0 (SZ.v vn)))
    decreases (SZ.v !n)
  {
    let m = !n;
    let _ = BH.pop a m;
    n := SZ.sub m 1sz;
  };
}

fn fill (a: A.array U32.t)
  requires exists* s. pts_to a s ** pure (Seq.length s == 6)
  ensures exists* s. pts_to a s ** pure (Seq.length s == 6)
{
  a.(0sz) <- 4ul;
  a.(1sz) <- 1ul;
  a.(2sz) <- 6ul;
  a.(3sz) <- 2ul;
  a.(4sz) <- 5ul;
  a.(5sz) <- 3ul;
}

(* Whether [a] holds x0, x0 + d, .., with 32-bit wraparound. *)
fn is_progression (a: A.array U32.t) (x0 d: U32.t)
  requires exists* s. pts_to a s ** pure (Seq.length s == 6)
  returns b: bool
  ensures exists* s. pts_to a s ** pure (Seq.length s == 6)
{
  let y0 = a.(0sz);
  let y1 = a.(1sz);
  let y2 = a.(2sz);
  let y3 = a.(3sz);
  let y4 = a.(4sz);
  let y5 = a.(5sz);
  (y0 = x0 && y1 = U32.add_mod y0 d && y2 = U32.add_mod y1 d &&
   y3 = U32.add_mod y2 d && y4 = U32.add_mod y3 d && y5 = U32.add_mod y4 d)
}

(* Pops the least element, and reports whether it is [k]. *)
fn min_is (pq: PQ.pqueue U32.t) (k: U32.t) (#cap: erased nat)
  requires PQ.is_pqueue pq 's cap
  returns b: bool
  ensures exists* s'. PQ.is_pqueue pq s' cap
{
  let empty = PQ.is_empty pq;
  if (empty) { false }
  else {
    let top = PQ.peek_min pq;
    let x = PQ.extract_min pq;
    (x = k && top = k)
  }
}

fn queue ()
  returns b: bool
{
  let pq = PQ.create #U32.t 4sz;
  PQ.insert pq 3ul;
  with s. assert (PQ.is_pqueue pq s 4);
  let n = PQ.size pq;
  if (SZ.lt n 4sz) { PQ.insert pq 1ul; };
  let n = PQ.size pq;
  if (SZ.lt n 4sz) { PQ.insert pq 2ul; };
  let b1 = min_is pq 1ul;
  let b2 = min_is pq 2ul;
  let b3 = min_is pq 3ul;
  let b4 = PQ.is_empty pq;
  PQ.free pq;
  (b1 && b2 && b3 && b4)
}

fn main ()
  returns r: SZ.t
{
  let mut a = [| 0ul; 6sz |];
  fill a;
  A.pts_to_len a;
  IS.insertion_sort a 6sz;
  let b1 = is_progression a 1ul 1ul;

  fill a;
  A.pts_to_len a;
  let sl = S.from_array a 6sz;
  S.pts_to_len sl;
  IS.insertion_sort sl 6sz;
  S.to_array sl;
  let b2 = is_progression a 1ul 1ul;

  let v = V.alloc 0ul 6sz;
  V.to_array_pts_to v;
  fill (V.vec_to_array v);
  V.to_vec_pts_to v;
  V.pts_to_len v;
  IS.insertion_sort v 6sz;
  V.to_array_pts_to v;
  let b3 = is_progression (V.vec_to_array v) 1ul 1ul;
  V.to_vec_pts_to v;
  V.free v;

  fill a;
  heap_sort a 6sz;
  let b4 = is_progression a 6ul 0xfffffffful;

  let b5 = queue ();
  if (b1 && b2 && b3 && b4 && b5) { 0sz } else { 1sz }
}
