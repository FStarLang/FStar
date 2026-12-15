module CherryAndTail

(* The recursive call is the right operand of [&&]: a tail call, so [diag]
   is owned and the call, which passes it a fresh [diag + 1], is a loop
   rather than a call followed by a release of that value (cherry.md,
   "Borrow inference").  The operands of the sums that stay alive are
   borrowed, without an increment.  The test runs with a 1 MB stack, which a
   million frames would overflow. *)
let rec safe (queen: int) (diag: int) (xs: list int) : Tot bool (decreases xs) =
  match xs with
  | [] -> true
  | q :: qs -> queen <> q + diag && queen <> q - diag && safe queen (diag + 1) qs

let rec zeros (n: nat) (acc: list int) : Tot (list int) (decreases n) =
  if n = 0 then acc else zeros (n - 1) (0 :: acc)

let main () : FStar.All.ML unit =
  FStar.IO.print_string (string_of_bool (safe 2000000 1 (zeros 1000000 [])) ^ "\n")
