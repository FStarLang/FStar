module CoreMaskedEffect
open FStar.All

(* [a] and [b] have the same body but evaluate to 1 and 2: a definition
   with a masked effect ([HasMaskedEffect]) must not be unfolded. *)
let c : ref int = alloc 0
let a : int = c := !c + 1; !c
let b : int = c := !c + 1; !c

let t (n:int) : Type0 = m:int{m == n}

[@@expect_failure [19]]
let f (x: t a) : t b = x

(* Pure definitions with the same body are still unfolded. *)
let a' : int = 0 + 1
let b' : int = 0 + 1

let f' (x: t a') : t b' = x
