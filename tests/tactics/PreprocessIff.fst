module PreprocessIff

open FStar.Tactics.V2

(* When preprocessing a VC, the goals spun off from one side of a [<==>]
   assume the other side; the results of that side that do not hold
   without this assumption must only be used in the positive direction. *)

(* The goal [False] of the [spinoff] is proven under [b] (from the outer
   [<==>]) and [a] (from the inner one), which contradict the precondition.
   The inner [<==>] must not be simplified to [True] in the direction where
   [b] is not assumed. *)
[@@expect_failure [19]]
let nested_spinoff (a b : prop)
  : Lemma (requires a /\ ~b)
          (ensures (~(a <==> spinoff False)) <==> b) = ()

let nested_spinoff_ok (a b : prop)
  : Lemma (requires a /\ ~b)
          (ensures (~(a <==> spinoff True)) <==> b) = ()

let spinoff_uses_other_side (x : int)
  : Lemma ((spinoff (x > 0)) <==> x > 0) = ()

(* The rewriting of the left side uses the hypothesis [x == 1] from the
   right side, so it must only be used where [x == 1] holds. *)
let rewrite_with_last_hyp () : Tac unit =
  match List.Tot.rev (cur_vars ()) with
  | h :: _ -> l_to_r [binding_to_term h]; trefl ()
  | _ -> fail "no hypothesis"

[@@expect_failure [19]]
let rewrite_uses_other_side (x : int)
  : Lemma (requires x == 0)
          (ensures (rewrite_with_tactic rewrite_with_last_hyp x == 0) <==> x == 1) = ()

let rewrite_uses_other_side_ok (x : int)
  : Lemma (requires x == 1)
          (ensures (rewrite_with_tactic rewrite_with_last_hyp x == 1) <==> x == 1) = ()
