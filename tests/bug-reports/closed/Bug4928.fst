module Bug4928

(* Invalid UTF-8 in a string literal let a file prove False; such files are
   now rejected (see tests/syntax-errors/InvalidUtf8*.fst).  A valid
   four-byte character is still one character, with the right code. *)

let s = "😀"
let _ = assert_norm (FStar.String.length s == 1)
let _ = assert_norm (List.Tot.map FStar.Char.int_of_char (FStar.String.list_of_string s) == [0x1f600])
