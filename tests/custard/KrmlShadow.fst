module KrmlShadow

(* Locals with the name of a function that is called in their scope.  F* tells
   the two apart; Rust and C, given both names verbatim, do not. *)

module U32 = FStar.UInt32

let twice (x: U32.t) : U32.t = U32.add_mod x x

let param (twice: U32.t) : U32.t =
  U32.add_mod (KrmlShadow.twice twice) twice

let local (x: U32.t) : U32.t =
  let twice = U32.logxor (KrmlShadow.twice x) 1ul in
  U32.add_mod (KrmlShadow.twice twice) twice

(* No call of [twice], so nothing to avoid. *)
let unrelated (twice: U32.t) : U32.t = U32.add_mod twice 1ul

let main () : Int32.t =
  if param 5ul = 15ul && local 2ul = 15ul && unrelated 1ul = 2ul
  then 0l else 1l
