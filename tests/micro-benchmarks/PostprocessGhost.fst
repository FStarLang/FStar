module PostprocessGhost

(* [postprocess_with] must not turn a total definition into ghost code,
   which extraction erases. *)

open FStar.Tactics.V2

let g : FStar.Ghost.erased int = FStar.Ghost.hide 1

let lem_ghost (y:int) : Lemma (requires y == 1) (ensures y == FStar.Ghost.reveal g) = ()
let to_ghost () : Tac unit = apply_lemma (`lem_ghost)

[@@expect_failure [34]; postprocess_with to_ghost]
let x : int = 1

(* Correct variants: a ghost definition may become ghost code, and a total
   one may be rewritten to total code. *)

let to_ghost_under () : Tac unit =
  pointwise (fun () -> try apply_lemma (`lem_ghost) with _ -> trefl ());
  trefl ()

[@@postprocess_with to_ghost_under]
let f_ghost (_:unit) : GTot int = 1

let lem_total (y:int) : Lemma (requires y == 1) (ensures y == 0 + 1) = ()
let to_total () : Tac unit = apply_lemma (`lem_total)

[@@postprocess_with to_total]
let x_total : int = 1
