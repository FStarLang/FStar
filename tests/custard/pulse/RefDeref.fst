module RefDeref

(* A reference is dereferenced with [*]; an array, even at index 0, is
   subscripted. *)
#lang-pulse
open Pulse
module U32 = FStar.UInt32
module I32 = FStar.Int32
module R = Pulse.Lib.Reference
module A = Pulse.Lib.Array
module Seq = FStar.Seq

fn bump (x: R.ref U32.t) (arr: A.array U32.t) (#vx: erased U32.t { U32.v vx < 100 }) (#s: erased (Seq.seq U32.t) { Seq.length s == 2 /\ U32.v (Seq.index s 0) < 100 })
  requires R.pts_to x vx ** A.pts_to arr s
  ensures exists* vx' s'. R.pts_to x vx' ** A.pts_to arr s' ** pure (Seq.length s' == 2)
{
  A.pts_to_len arr;
  let a0 = arr.(0sz);
  arr.(0sz) <- U32.add a0 1ul;
  let b = !x;
  x := U32.add b 1ul;
}

fn main ()
  returns r:I32.t
{
  let mut x = 3ul;
  let mut arr = [| 5ul; 2sz |];
  bump x arr;
  let c = arr.(0sz);
  let d = !x;
  if (U32.eq c 6ul && U32.eq d 4ul) { 0l } else { 1l }
}
