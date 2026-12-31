module SMTTokenNames

(* The projector of the field tok of F and the token of F_ must have
   different SMT names, else Z3 rejects the query. *)
type t = | F : tok:int -> t
type u = | F_ : int -> u

let apply (f:int -> u) (x:int) : u = f x

let right (x:int) (y:t) =
  assert (F?.tok (F x) == x /\ apply F_ x == F_ x /\ (match y with F z -> F z == y))

[@@expect_failure [19]]
let wrong (x:int) (y:t) =
  assert (F?.tok (F x) == x + 1 /\ apply F_ x == F_ x /\ (match y with F z -> F z == y))
