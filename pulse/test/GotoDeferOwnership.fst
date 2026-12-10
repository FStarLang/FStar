module GotoDeferOwnership
#lang-pulse
open Pulse
module Box = Pulse.Lib.Box

(* Regression tests for exact ownership transfer at nonlocal exits and for the
   cleanup boundary of defer handlers. *)

// An early return must hand over exactly the function's postcondition. The
// box is still owned at the return, so it cannot be silently dropped.
[@@expect_failure]
fn early_return_leaks_box (b:bool)
{
  let bx = Box.alloc 0;
  if (b) {
    return;
  };
  Box.free bx;
}

fn early_return_frees_box (b:bool)
{
  let bx = Box.alloc 0;
  if (b) {
    Box.free bx;
    return;
  };
  Box.free bx;
}

// A break inside a loop must transfer exactly the loop's exit protocol.
[@@expect_failure]
divergent fn break_leaks_box ()
{
  let mut k = true;
  while (!k)
    invariant live k
    ensures true
  {
    let bx = Box.alloc 0;
    break;
  }
}

// The handler of a defer consumes the deferred resource while an exit of the
// body is pending. It may not itself exit to an outer scope.
[@@expect_failure]
fn return_from_defer_handler (r:ref int)
  preserves live r
{
  let bx = Box.alloc 0;
  defer live bx { Box.free bx; return };
  r := 1;
}

// Exits whose destination is inside the handler remain allowed.
divergent fn loop_inside_defer_handler (r:ref int)
  preserves live r
{
  let bx = Box.alloc 0;
  defer live bx {
    Box.free bx;
    let mut k = true;
    while (!k)
      invariant live k
      ensures true
    {
      break;
    }
  };
  r := 1;
}

// A defer around a potentially divergent body is itself potentially divergent.
divergent fn defer_around_divergent_body (r:ref int)
  preserves live r
{
  let bx = Box.alloc 0;
  defer live bx { Box.free bx };
  let mut k = true;
  while (!k)
    invariant live k
    ensures true
  {
    k := false;
  }
}

// is_unreachable in the context discharges arbitrary spatial goals.
fn ex_falso_pts_to (r:ref int)
  requires is_unreachable
  ensures r |-> 1
{
  ()
}
