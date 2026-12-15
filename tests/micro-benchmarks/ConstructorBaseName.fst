module ConstructorBaseName

(* The base symbol of [C_] was named like the projector of field [base] of [C]. *)

type t = | C : base:int -> t
noeq type u (a:Type u#1) = | C_ : x:t -> u a

[@@expect_failure [19]]
let bad (a:Type u#1) (v:u a{v == C_ #a (C 5)}) : Lemma False = ()

let ok (a:Type u#1) (v:u a{v == C_ #a (C 5)})
  : Lemma (C_?.x v == C 5 /\ C?.base (C_?.x v) == 5) = ()
