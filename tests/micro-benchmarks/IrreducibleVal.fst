module IrreducibleVal

let rec zero (n:nat) : nat = if n = 0 then 0 else zero (n - 1)

(* An irreducible val must not be encoded to the SMT solver before its
   definition is checked: the definition could then be proven by assuming
   its own type (here, a fact that needs induction). *)
irreducible val all_zero : squash (forall (n:nat). zero n == 0)

[@@expect_failure [19]]
irreducible let all_zero = ()

irreducible let all_zero =
  let rec aux (n:nat) : Lemma (zero n == 0) = if n > 0 then aux (n - 1) in
  FStar.Classical.forall_intro aux

(* Once defined, its type is available to the SMT solver. *)
let use_all_zero () : Lemma (zero 42 == 0) = all_zero

irreducible val sum_to : nat -> nat
let rec sum_to n = if n = 0 then 0 else n + sum_to (n - 1)
let use_sum_to () = assert (sum_to 3 >= 0)
