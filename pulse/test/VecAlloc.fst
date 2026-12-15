module VecAlloc

#lang-pulse

open Pulse
module V = Pulse.Lib.Vec
module SZ = FStar.SizeT

fn hf ()
{
  let v = V.alloc 1ul 100sz;
  V.free v;
  ()
}

fn hf_uninit ()
{
  let v = V.alloc_uninit #UInt32.t 100sz;
  V.free v;
  ()
}

fn hf_uninit_partial ()
  returns r: UInt32.t
  ensures pure (r == 42ul)
{
  let v = V.alloc_uninit #UInt32.t 4sz;
  V.mask_write v 2sz 42ul;
  let r = V.mask_read v 2sz;
  V.free v;
  r
}

fn hf_uninit_full ()
  returns r: UInt32.t
  ensures pure (r == 3ul)
{
  let v = V.alloc_uninit #UInt32.t 2sz;
  V.mask_write v 0sz 1ul;
  V.mask_write v 1sz 2ul;
  V.from_mask v;
  let a = V.(v.(0sz));
  let b = V.(v.(1sz));
  V.free v;
  UInt32.add a b
}

fn hf_uninit_dyn (n: SZ.t)
{
  let v = V.alloc_uninit #UInt32.t n;
  V.free v;
  ()
}
