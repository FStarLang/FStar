module TypeTyping

(* `Type0` has type `r` as well as `Type u#1`. The SMT encoding used to say
   that `Type u#1` is its only type, so `r == Type u#1`. *)
noeq type box : Type u#1 = | B : Type0 -> box

let r : Type u#2 = x:Type u#1{x == Type0}
let v : r = Type0

[@@expect_failure [19]]
let every_type1_is_type0 (x:Type u#1) : Lemma (x == Type0) = let _ = v in ()

let r_is_type0 (x:r) : Lemma (x == Type0) = ()
let type_typing () : Lemma (has_type (Type u#a) (Type u#(a + 1))) = ()
