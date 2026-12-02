module OrderDepHigherOrder
#lang-pulse

open Pulse.Lib.Pervasives
open Pulse.Lib.Mutex

(* A test for order dependency during unification/checking. Flipping or asserting
should not affect the result. *)

assume
val p : int -> slprop

divergent fn test (m:mutex int)
  preserves mutex_live m p
{
  let r = lock m;
  later_credit_buy 1;
  unlock m r;
  ()
}



divergent fn test2 (m:mutex int)
  preserves mutex_live m p
{
  let r = lock m;
  assert (mutex_live m p ** belongs_to r m ** (exists* (x:int). pts_to r x ** p x));
  with x. assert (mutex_live m p ** p x);
  later_credit_buy 1;
  unlock m r;
  ()
}



divergent fn test3 (m:mutex int)
  preserves mutex_live m p
{
  let r = lock m;
  later_credit_buy 1;
  unlock m r;
  ()
}


