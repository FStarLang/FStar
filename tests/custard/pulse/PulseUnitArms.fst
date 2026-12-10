(* An [if] or a [match] whose arms are only ghost calls is empty once they are
   erased, and Simplify removes it, keeping the condition's or scrutinee's
   effect -- here a call that bumps a counter, which [main] checks.  The C
   printer no longer has to hide an [if] with two empty arms. *)
module PulseUnitArms
#lang-pulse
open Pulse
module U32 = FStar.UInt32
module I32 = FStar.Int32

ghost
fn noop ()
  requires emp
  ensures emp
{
  ()
}

type t = | A | B of U32.t | C of bool & U32.t

fn bump (r: ref U32.t)
  requires pts_to r 'n
  returns b: bool
  ensures pts_to r (U32.add_mod 'n 1ul)
{
  r := U32.add_mod !r 1ul;
  true
}

fn pure_cond (b: bool)
  requires emp
  ensures emp
{
  if (b) { noop () }
}

fn eff_cond (r: ref U32.t)
  requires pts_to r 'n
  ensures pts_to r (U32.add_mod 'n 1ul)
{
  let b = bump r;
  if (b) { noop () } else { noop () }
}

fn pure_match (x: t)
  requires emp
  ensures emp
{
  match x {
    A -> { noop () }
    B n -> { noop () }
    C p -> { noop () }
  }
}

fn eff_match (r: ref U32.t)
  requires pts_to r 'n
  ensures pts_to r (U32.add_mod 'n 1ul)
{
  let b = bump r;
  let x = (if b then C (b, 2ul) else A);
  match x {
    A -> { noop () }
    B n -> { noop () }
    C p -> { noop () }
  }
}

fn main () requires emp returns c: I32.t ensures emp
{
  pure_cond true;
  pure_match (B 1ul);
  let mut r = 0ul;
  eff_cond r;
  eff_match r;
  let n = !r;
  if (U32.eq n 2ul) { 0l } else { 1l }
}
