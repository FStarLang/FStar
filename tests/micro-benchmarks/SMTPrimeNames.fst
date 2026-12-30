module SMTPrimeNames

(* The SMT encoding wrote ['] as [_] in names, so [A'] and [A_] (and fields
   [x'] and [x_]) shared a tester (a projector). *)

type t = | A_ : t | A' : t

[@@expect_failure [19]]
let bad_tester (v:t{v == A_}) : Lemma (A'? v) = ()

let ok_tester (v:t{v == A_}) : Lemma (A_? v /\ ~(A'? v)) = ()

type r = | Mk : x':int -> x_:int -> r

let first (v:r) : int = match v with | Mk a _ -> a

[@@expect_failure [19]]
let bad_projector () : Lemma (first (Mk 1 2) == 2) = ()

let ok_projector () : Lemma (first (Mk 1 2) == 1) = ()
