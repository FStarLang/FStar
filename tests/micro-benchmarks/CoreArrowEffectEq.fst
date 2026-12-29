module CoreArrowEffectEq
open FStar.All

(* Core related two arrows by EQUALITY ignoring their effects when the
   left one was Tot, so it proved [(unit -> ML int) == (unit -> Tot int)]
   and an ML function could be coerced to a Tot one. *)

let p (a:Type0) : Type0 = x:unit{a == (unit -> Tot int)}

let pf : p (unit -> Tot int) = ()

[@@expect_failure [19]]
let pf_ml : p (unit -> ML int) = pf

[@@expect_failure [19]]
let pf_dv : p (unit -> Dv int) = pf

[@@expect_failure [19]]
let pf_ghost : p (unit -> GTot int) = pf

(* Same effects are still equal, a Tot function is still an ML or a ghost
   one, and Tot is still equal to GTot at a non-informative type. *)
let pf_tot : p (unit -> Tot int) = pf

let ml_of_tot (f: unit -> Tot int) : (unit -> ML int) = f

let ghost_of_tot : x:nat -> GTot nat = (fun (x:nat) -> (x <: int)) <: (x:nat -> Tot int)

noeq type box (a:Type) = | Box : a -> box a
let box_ghost (b: box (unit -> Tot unit)) : box (unit -> GTot unit) = b
