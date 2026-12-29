(* [Pulse.Lib.Swap.Array.array_swap] exchanges two adjacent blocks inside an
   array through a [Pulse.Lib.ArrayPtr] to that part of it. On C the pointer is
   raw; on OCaml and F#, which have no interior pointers, it is an array and an
   offset. *)
module PulseSubarray
#lang-pulse
open Pulse
module A = Pulse.Lib.Array
module AP = Pulse.Lib.ArrayPtr
module AS = Pulse.Lib.Swap.Array
module SZ = FStar.SizeT
module U32 = FStar.UInt32

fn swap_middle (a: A.array U32.t) (#s: erased (Seq.seq U32.t) { Seq.length s == 6 })
  requires pts_to a s
  ensures exists* s'. pts_to a s' ** pure (
    Seq.equal s' seq![Seq.index s 0; Seq.index s 2; Seq.index s 3;
                      Seq.index s 4; Seq.index s 1; Seq.index s 5])
{
  A.pts_to_len a;
  A.pts_to_range_intro a 1.0R s;
  A.pts_to_range_split a 0 1 (A.length a);
  A.pts_to_range_split a 1 2 (A.length a);
  A.pts_to_range_split a 2 5 (A.length a);
  let mb = AS.array_swap a 1sz 5sz 2sz;
  A.pts_to_range_join a 1 (SZ.v mb) 5;
  A.pts_to_range_join a 0 1 5;
  A.pts_to_range_join a 0 5 (A.length a);
  A.pts_to_range_elim a 1.0R _;
}

(* A pointer split off another one, read and written. *)
fn bump_last (a: A.array U32.t) (#s: erased (Seq.seq U32.t) { Seq.length s == 6 })
  requires pts_to a s
  ensures exists* s'. pts_to a s' ** pure (Seq.equal s' (Seq.upd s 5 9ul))
{
  A.pts_to_len a;
  let p = AP.from_array a;
  let q = AP.split p 4sz;
  AP.op_Dot_Lparen_Rparen_Less_Minus q 1sz 9ul;
  AP.join p q;
  with s'. assert (AP.pts_to p s');
  assert pure (Seq.equal s' (Seq.upd s 5 9ul));
  AP.to_array p a;
}

fn main ()
  returns r: SZ.t
{
  let mut a = [| 0ul; 6sz |];
  a.(0sz) <- 0ul;
  a.(1sz) <- 1ul;
  a.(2sz) <- 2ul;
  a.(3sz) <- 3ul;
  a.(4sz) <- 4ul;
  a.(5sz) <- 5ul;
  swap_middle a;
  bump_last a;
  let x0 = a.(0sz);
  let x1 = a.(1sz);
  let x2 = a.(2sz);
  let x3 = a.(3sz);
  let x4 = a.(4sz);
  let x5 = a.(5sz);
  if (x0 = 0ul && x1 = 2ul && x2 = 3ul && x3 = 4ul && x4 = 1ul && x5 = 9ul)
  { 0sz } else { 1sz }
}
