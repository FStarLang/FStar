module SurrogateEscape

(* A surrogate is not a character and has no UTF-8 encoding, so a \u escape
   for one is rejected.  It used to crash the compiler with
   BatUChar.Out_of_range. *)

let s = "a\uD800b"
