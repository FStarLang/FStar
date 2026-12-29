(* [Pulse.Lib.Sort.Merge.sort] is written once, for any [indexable] container.
   Here it sorts the same data in an array, a slice and a vector, and [main]
   checks each result, so that the compiled program is run. *)
module PulseSort
#lang-pulse
open Pulse
module A = Pulse.Lib.Array
module S = Pulse.Lib.Slice
module V = Pulse.Lib.Vec
module SZ = FStar.SizeT
module U32 = FStar.UInt32
module I16 = FStar.Int16
module SM = Pulse.Lib.SeqMatch
module Trade = Pulse.Lib.Trade
module Sort = Pulse.Lib.Sort.Merge
open Pulse.Lib.Sort.Base
open Pulse.Lib.Indexable { indexable_array, indexable_slice, indexable_vec }

let same (x y: U32.t) : slprop = pure (x == y)

let compare (x y: U32.t) : int = U32.v x - U32.v y

fn impl_compare (x1 x2: U32.t) (#y1 #y2: erased U32.t)
  preserves same x1 y1
  preserves same x2 y2
  returns res: I16.t
  ensures pure (
    let v = compare y1 y2 in
    (v < 0 <==> I16.v res < 0) /\
    (v > 0 <==> I16.v res > 0)
  )
{
  unfold (same x1 y1);
  unfold (same x2 y2);
  fold (same x1 y1);
  fold (same x2 y2);
  if (U32.lt x1 x2) { -1s }
  else if (U32.gt x1 x2) { 1s }
  else { 0s }
}

ghost
fn rec intro_same (s: Seq.seq U32.t)
  ensures SM.seq_list_match s (Seq.seq_to_list s) same
  decreases (Seq.length s)
{
  if (Seq.length s = 0) {
    SM.seq_list_match_nil_intro s (Seq.seq_to_list s) same;
  } else {
    let hd = Seq.head s;
    let tl = Seq.tail s;
    intro_same tl;
    fold (same hd hd);
    SM.seq_list_match_cons_intro hd hd tl (Seq.seq_to_list tl) same;
    Seq.cons_head_tail s;
    rewrite (SM.seq_list_match (Seq.cons hd tl) (hd :: Seq.seq_to_list tl) same)
         as (SM.seq_list_match s (Seq.seq_to_list s) same);
  }
}

fn sort_array (a: A.array U32.t) (len: SZ.t) (#s: erased (Seq.seq U32.t))
  requires pts_to a s ** pure (Seq.length s == SZ.v len)
  returns ok: bool
  ensures exists* s'. pts_to a s' ** pure (Seq.length s' == Seq.length s)
{
  intro_same s;
  let ok = Sort.sort same compare impl_compare a len;
  Trade.elim_trade _ _;
  drop_ (SM.seq_list_match s _ same);
  ok
}

fn sort_slice (a: S.slice U32.t) (#s: erased (Seq.seq U32.t))
  requires pts_to a s
  returns ok: bool
  ensures exists* s'. pts_to a s' ** pure (Seq.length s' == Seq.length s)
{
  S.pts_to_len a;
  intro_same s;
  let ok = Sort.sort same compare impl_compare a (S.len a);
  Trade.elim_trade _ _;
  drop_ (SM.seq_list_match s _ same);
  ok
}

fn sort_vec (a: V.vec U32.t) (len: SZ.t) (#s: erased (Seq.seq U32.t))
  requires pts_to a s ** pure (Seq.length s == SZ.v len)
  returns ok: bool
  ensures exists* s'. pts_to a s' ** pure (Seq.length s' == Seq.length s)
{
  intro_same s;
  let ok = Sort.sort same compare impl_compare a len;
  Trade.elim_trade _ _;
  drop_ (SM.seq_list_match s _ same);
  ok
}

fn fill (a: A.array U32.t)
  requires exists* s. pts_to a s ** pure (Seq.length s == 5)
  ensures exists* s. pts_to a s ** pure (Seq.length s == 5)
{
  a.(0sz) <- 4ul;
  a.(1sz) <- 1ul;
  a.(2sz) <- 5ul;
  a.(3sz) <- 2ul;
  a.(4sz) <- 3ul;
}

fn sorted (a: A.array U32.t)
  requires exists* s. pts_to a s ** pure (Seq.length s == 5)
  returns b: bool
  ensures exists* s. pts_to a s ** pure (Seq.length s == 5)
{
  let x0 = a.(0sz);
  let x1 = a.(1sz);
  let x2 = a.(2sz);
  let x3 = a.(3sz);
  let x4 = a.(4sz);
  (x0 = 1ul && x1 = 2ul && x2 = 3ul && x3 = 4ul && x4 = 5ul)
}

fn main ()
  returns r: SZ.t
{
  let mut a = [| 0ul; 5sz |];
  fill a;
  let ok1 = sort_array a 5sz;
  let b1 = sorted a;

  fill a;
  A.pts_to_len a;
  let sl = S.from_array a 5sz;
  let ok2 = sort_slice sl;
  S.pts_to_len sl;
  S.to_array sl;
  let b2 = sorted a;

  let v = V.alloc 0ul 5sz;
  V.to_array_pts_to v;
  fill (V.vec_to_array v);
  V.to_vec_pts_to v;
  let ok3 = sort_vec v 5sz;
  V.to_array_pts_to v;
  let b3 = sorted (V.vec_to_array v);
  V.to_vec_pts_to v;
  V.free v;

  if (ok1 && b1 && ok2 && b2 && ok3 && b3) { 0sz } else { 1sz }
}
