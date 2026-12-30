module LetRecTactics
open FStar.Tactics.V2

(* In the body of a top-level [let rec], a tactic sees the recursive name at
   its type refined for termination, as the body itself does: applying it
   to an argument that does not decrease is a termination goal. *)

[@@expect_failure [19]]
let rec g (x:nat) : Tot (y:nat{False}) (decreases x) =
  if x = 0 then (assert False by (let _ = pose (mk_e_app (quote g) [(`0)]) in smt ()); 0)
  else g (x - 1)

[@@expect_failure [19]]
let rec f (x:nat) : Tot (squash False) =
  assert False by (exact (mk_e_app (quote f) [`0]));
  ()

(* Nor is the top-level name in scope at its declared type. *)
[@@expect_failure [133]]
let rec h (x:nat) : Tot (y:nat{False}) (decreases x) =
  if x = 0 then (assert False by (let _ = pose (mk_e_app (pack (Tv_FVar (pack_fv ["LetRecTactics"; "h"]))) [(`0)]) in smt ()); 0)
  else h (x - 1)

(* Recursive calls built by a tactic at decreasing arguments are fine. *)
let rec sum (n:nat) : nat = if n = 0 then 0 else n + sum (n - 1)

let rec sum_ge (n:nat) : Lemma (sum n >= n) =
  if n = 0 then ()
  else assert (sum (n - 1) >= n - 1) by (apply_lemma (mk_e_app (quote sum_ge) [quote (n - 1)]))

let rec zero (x:nat) : Tot (y:nat{y = 0}) (decreases x) =
  if x = 0 then 0
  else (assert (zero (x - 1) = 0) by (let _ = pose (mk_e_app (quote zero) [quote (x - 1)]) in smt ());
        zero (x - 1))
