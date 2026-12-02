module InvalidUtf8Surrogate

(* The UTF-8 shape of the surrogate U+D800 is not UTF-8.  Issue #4928. *)

let s = "í €"
