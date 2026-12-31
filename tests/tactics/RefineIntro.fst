module RefineIntro

open FStar.Tactics.V2

type big = x:int{x > 5}

(* After [refine_intro], [trefl] solves the witness [?w : big] by unification.
   The solution must still be checked at type [big]. *)
let intro_big () : Tac unit =
  let w = uvar_env (cur_env ()) (Some (`(y:big{True}))) in
  witness w;
  unshelve w;
  refine_intro ();
  later ();
  trivial ();
  trefl ()

[@@expect_failure [19]]
let bad () : Lemma False =
  assert (exists (x:big). x == 0) by (intro_big ())

let ok () : Lemma (exists (x:big). x == 7) =
  assert (exists (x:big). x == 7) by (intro_big ())
