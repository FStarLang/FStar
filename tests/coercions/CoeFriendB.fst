module CoeFriendB

friend CoeFriendA
open CoeFriendA

(* [t] unfolds to [bool] here, so [to_int] coerces from [bool]. *)
let from_bool (x:bool) : int = x
