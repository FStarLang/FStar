module CoeFriendC

open CoeFriendA

(* [t] is abstract here, so [to_int] coerces from [t], not from [bool]. *)
let from_t (x:t) : int = x

[@@expect_failure]
let from_bool (x:bool) : int = x
