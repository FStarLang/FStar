module Bug4474

(* FStar.Char.char_code excluded U+D7FF, a valid character, so the normalizer
   (which computes the code of a character) and the refinement on
   u32_of_char's result could be made to disagree, proving False.  Surrogate
   literals such as '\ud800' did the same; they are now rejected by the
   lexer (see tests/syntax-errors/SurrogateEscape.fst). *)

module U32 = FStar.UInt32

(* U+D7FF, written literally *)
let c1 : FStar.Char.char = '퟿'
let _ = assert_norm (U32.v (FStar.Char.u32_of_char c1) == 0xd7ff)

[@@expect_failure [19]]
let bad1 () : Lemma False =
  assert_norm (U32.v (FStar.Char.u32_of_char c1) == 0xd7ff)

(* U+D7FF, from an escape in a string literal *)
let c2 : FStar.Char.char = FStar.List.Tot.hd (FStar.String.list_of_string "\uD7FF")
let _ = assert_norm (c2 == c1)

[@@expect_failure [19]]
let bad2 () : Lemma False =
  assert_norm (U32.v (FStar.Char.u32_of_char c2) == 0xd7ff)

let _ = assert (FStar.Char.int_of_char (FStar.Char.char_of_int 0xd7ff) == 0xd7ff)
