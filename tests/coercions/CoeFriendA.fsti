module CoeFriendA

(* An abstract type with a coercion out of it. Its implementation makes [t]
   [bool], so the coercion's source type depends on whether [t] can be
   unfolded: it is [bool] in a friend of this module, and [t] elsewhere. *)
val t : Type0

[@@coercion]
val to_int : t -> int
