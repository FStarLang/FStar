module RewriteWithTacticIff

open FStar.Tactics.V2

let tau () : Tac unit = first [assumption; trefl]

(* tau rewrites x to 1 using the x == 1 assumed from the other side of the
   iff, so it cannot be used for the direction that proves x == 1. *)
[@@expect_failure [19]]
let bad (x:int{x == 2}) : Lemma ((rewrite_with_tactic tau x == x) <==> (x == 1)) = ()

let ok (x:int) : Lemma ((rewrite_with_tactic tau x == 1) <==> (x == 1)) = ()
