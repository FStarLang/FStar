module AnfNames
#lang-pulse
open Pulse.Lib.Pervasives
open Pulse.Lib.Array
module SZ = FStar.SizeT
module S = Pulse.Lib.Slice

(* Bindings the programmer did not write, i.e. the stateful subexpressions
   Pulse hoists and the scrutinee of [let (x, y) = e], are named in the
   extracted code after what they are bound to. *)

fn next (r: ref UInt32.t)
  requires r |-> 'v
  returns x: UInt32.t
  ensures r |-> UInt32.add_mod 'v 1ul
{
  let v = !r;
  r := UInt32.add_mod v 1ul;
  v
}

fn swap (a: array UInt32.t) (i j: SZ.t) (#s: erased (Seq.seq UInt32.t))
  requires a |-> s
  requires pure (SZ.v i < Seq.length s /\ SZ.v j < Seq.length s)
  ensures exists* s'. a |-> s'
{
  let t = a.(i);
  a.(i) <- a.(j);
  a.(j) <- t;
}

fn slice_copy (s: S.slice UInt32.t) (i j: SZ.t) (#v: erased (Seq.seq UInt32.t))
  requires s |-> v
  requires pure (SZ.v i < Seq.length v /\ SZ.v j < Seq.length v)
  ensures exists* v'. s |-> v'
{
  let x = S.(s.(i));
  S.(s.(i) <- s.(j));
  S.(s.(j) <- x);
}

fn swap_next (a: array UInt32.t) (i: ref SZ.t) (#s: erased (Seq.seq UInt32.t))
  requires a |-> s
  requires i |-> 'i
  requires pure (SZ.v 'i + 1 < Seq.length s /\ SZ.fits (SZ.v 'i + 1))
  ensures exists* s'. a |-> s'
  ensures i |-> 'i
{
  let t = a.(0sz);
  a.(0sz) <- a.(!i);
  a.(!i) <- a.(SZ.add !i 1sz);
  a.(SZ.add !i 1sz) <- t;
}

fn calls (r: ref UInt32.t)
  requires r |-> 'v
  returns x: UInt32.t
  ensures exists* w. r |-> w
{
  UInt32.sub_mod (next r) (next r)
}

fn next_with_a_name_that_is_rather_long (r: ref UInt32.t)
  requires r |-> 'v
  returns x: UInt32.t
  ensures exists* w. r |-> w
{
  next r
}

(* Too long for [f_result]: [f] is truncated. *)
fn long_calls (r: ref UInt32.t)
  requires r |-> 'v
  returns x: UInt32.t
  ensures exists* w. r |-> w
{
  UInt32.sub_mod (next_with_a_name_that_is_rather_long r) (next_with_a_name_that_is_rather_long r)
}

(* The derived name is already taken. *)
fn clash (a: array UInt32.t) (i j: SZ.t) (a_j: UInt32.t) (#s: erased (Seq.seq UInt32.t))
  requires a |-> s
  requires pure (SZ.v i < Seq.length s /\ SZ.v j < Seq.length s)
  ensures exists* s'. a |-> s'
{
  a.(i) <- a.(j);
  a.(j) <- a_j;
}

fn pair (r: ref UInt32.t)
  requires r |-> 'v
  returns p: (UInt32.t & UInt32.t)
  ensures r |-> 'v
{
  let v = !r;
  (v, v)
}

fn pattern (r: ref UInt32.t)
  requires r |-> 'v
  returns x: UInt32.t
  ensures r |-> 'v
{
  let (x, y) = pair r;
  UInt32.add_mod x y
}

(* An explicit name still wins. *)
fn renamed_pattern (r: ref UInt32.t)
  requires r |-> 'v
  returns x: UInt32.t
  ensures r |-> 'v
{
  let [@@@FStar.Attributes.rename_let "both"] (x, y) = pair r;
  UInt32.add_mod x y
}
