module IntrosRefined

(* [intros] stops at a refined arrow: it used to introduce the binders under
   the refinement, solving the goal without proving it. *)

open FStar.Tactics.V2

let l (f:(g:(int -> int){g 0 == 1})) (_:squash (f 0 == 0)) : squash False = ()

[@@expect_failure [228]]
let bad () : Lemma False =
  assert False by (
    apply_raw (`l);
    intros' ();
    exact (`0); // f = fun _ -> 0
    trivial ())

(* Splitting off the refinement first makes it a goal to prove. *)
let ok : g:(int -> int){g 0 == 1} = _ by (
  refine_intro ();
  intros' ();
  exact (`1);
  trivial ())
