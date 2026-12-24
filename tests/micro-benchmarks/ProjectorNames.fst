module ProjectorNames

(* The top-level name ``Mk_@x`` must not take the SMT name of the primitive
   projector of field x of Mk, else its definition is a fact about the projector. *)
type t = | Mk : x:bool -> t

let ``Mk_@x`` (v:t) : bool = true

let g (v:t) : bool = match v with | Mk a -> a

[@@expect_failure [19]]
let wrong () : Lemma (g (Mk false) == true) = ()

let right () : Lemma (g (Mk true) == true) = ()
