module InvalidUtf8Overlong

(* An overlong encoding of U+0000 is not UTF-8.  Issue #4928. *)

let s = "À€"
