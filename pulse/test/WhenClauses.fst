module WhenClauses
#lang-pulse
open Pulse.Lib.Pervasives

(* F* matches with [when] clauses, in Pulse specifications and pure terms *)

fn first_pos (r:ref int) (x:option int)
requires r |-> 0
ensures r |-> (match x with | Some y when y > 0 -> y | _ -> 1)
{
  let v = (match x with | Some y when y > 0 -> y | _ -> 1);
  r := v;
}

fn read_pos (r:ref int) (x:option int)
requires r |-> 0
returns v:int
ensures r |-> v ** pure (v > 0)
{
  first_pos r x;
  !r
}

[@@expect_failure]
fn bad (r:ref int) (x:option int)
requires r |-> 0
ensures r |-> (match x with | Some y when y > 0 -> y | _ -> 2)
{
  first_pos r x;
}

(* A variable that occurs in a clause only goes out of scope *)
assume val q ([@@@mkey] r:ref int) (n:int) : slprop
assume val setq (r:ref int) (k:int)
  : stt unit emp (fun _ -> q r (match 0 with | m when m > k -> 0 | _ -> 1))
fn mk (_:unit) returns k:int { 3 }

fn escape (r:ref int) (b:bool)
ensures exists* n. q r n
{
  if b {
    let k = mk ();
    setq r k;
  } else {
    let k = mk ();
    setq r k;
  }
}

fn escape_join (r:ref int) (b:bool)
ensures exists* n. q r n
{
  if b { let k = mk (); setq r k; } else { let k = mk (); setq r k; };
  ();
}
