module InvalidUtf8AboveMax

(* The UTF-8 shape of 0x110000, above U+10FFFF, is not UTF-8.  Issue #4928. *)

let s = "ô€€"
