module IntroFresh

(* [intro] gives the variables it opens fresh names: sibling goals used to
   get the same name for different variables, so that a uvar of one goal,
   over its variable, was accepted in the other at a type over the other's. *)

open FStar.Tactics.V2

[@@expect_failure [228]]
let bad : squash ((forall (x:int{x > 0}). True) /\ (forall (y:int). y > 0)) = _ by (
  split ();
  let x = forall_intro () in
  let u = uvar_env (cur_env ()) (Some (`squash (`#(binding_to_term x) > 0))) in
  trivial ();
  let _ = forall_intro () in
  exact u;
  unshelve u;
  smt ()
)

(* A uvar over the variable of a goal still solves that goal. *)
let ok : squash ((forall (x:int{x > 0}). x > 0) /\ (forall (y:int{y > 1}). y > 0)) = _ by (
  split ();
  let x = forall_intro () in
  let u = uvar_env (cur_env ()) (Some (`squash (`#(binding_to_term x) > 0))) in
  exact u;
  unshelve u;
  smt ();
  let _ = forall_intro () in
  smt ()
)
