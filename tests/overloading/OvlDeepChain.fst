module OvlDeepChain

(* A left-nested chain of overloaded operators. Resolving each application
   speculatively checks its arguments before checking them for real; without
   reusing the speculated answers the work doubles at each level, and this
   chain of 24 additions would need some 2^24 resolutions. *)

type vec = | V of int & int

let ( + ) (a b : vec) : vec =
  let V (x1, y1) = a in
  let V (x2, y2) = b in
  V (x1 + x2, y1 + y2)

let z = V (0, 0)

let chain : vec = z + z + z + z + z + z + z + z + z + z + z + z + z + z + z + z + z + z + z + z + z + z + z + z + z

(* The same chain under a binder: the arguments are then delayed
   substitutions, and the speculative and the real checks must still share
   their answers. *)
let chain_fun (x:vec) : vec = x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x
