module InvalidUtf8

(* Source files must be UTF-8.  A byte that does not start a well-formed
   UTF-8 sequence is reported where it occurs; the 0xFF in the literal
   below used to be reported as an unterminated string. *)

let s = "aÿb"
