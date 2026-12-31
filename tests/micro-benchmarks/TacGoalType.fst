module TacGoalType

open FStar.Tactics.V2

(* [goal_type] is a total function, so its value on a given goal must not
   change when a tactic changes the type of that goal. *)

let trans (b c:bool) (_:squash (b == true)) (_:squash (b == c)) : squash (c == true) = ()

let by_nbe () : Tac unit = norm [nbe; primops; delta]; trivial ()

(* Prove that [goal_type g] is its current value, change the type of [g], and
   prove that the same comparison is now [c]. *)
let tau (c:term) : Tac unit =
  let _ = tcut (`(1 + 1 == 2)) in
  let g = match goals () with | _ :: g :: _ -> g | _ -> fail "" in
  let g' = quote g in
  let t0 = goal_type g in
  let ty = quote t0 in
  let p = `(term_eq (goal_type (`#g')) (`#ty)) in
  let h1 = tcut (`(squash ((`#p) == true))) in
  flip (); by_nbe ();
  flip (); norm [primops; delta; simplify]; // changes the type of g
  if term_eq (cur_goal ()) t0 then fail "the current goal must have the new type";
  flip ();
  let h2 = tcut (`(squash ((`#p) == (`#c)))) in
  flip (); by_nbe ();
  exact (`(trans (`#p) (`#c) (`#h1) (`#h2)))

[@@expect_failure [228]]
let changed () : Lemma False = assert (false == true) by (tau (`false))

let unchanged () : Lemma True = assert (true == true) by (tau (`true))
