module EraseErasableArgs

(* An argument whose binder is marked [@@@erasable] is erased when normalizing
   for extraction. The debug flag below enables this in any normalization, so
   that we can observe it from a tactic. *)

open FStar.Tactics.V2

assume val f : ([@@@erasable] x:Ghost.erased int) -> y:int -> int

let check (steps:list norm_step) (expect_unit:bool) : Tac unit =
  let x = `(Ghost.hide #int 3) in
  let t = mk_app (`f) [(x, Q_Explicit); (`4, Q_Explicit)] in
  let t = norm_term steps t in
  match collect_app t with
  | _, [(a, _); (b, _)] ->
    if term_eq a (`()) <> expect_unit then fail ("first argument: " ^ term_to_string a);
    if not (term_eq b (`4)) then fail ("second argument: " ^ term_to_string b)
  | _ -> fail ("not an application: " ^ term_to_string t)

let _ = assert True by (check [] false)

#push-options "--debug UNSOUND_EraseErasableArgs --warn_error -335"
let _ = assert True by (check [] true)
let _ = assert True by (check [nbe] true)
#pop-options
