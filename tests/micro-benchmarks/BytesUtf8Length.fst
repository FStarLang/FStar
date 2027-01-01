module BytesUtf8Length

(* A character takes up to 4 bytes, and [bytes] are shorter than [pow2 32] *)

module B = FStar.Bytes
module S = FStar.String

[@@expect_failure [19]]
let utf8_too_long () : unit =
  let s = S.make (pow2 30) (FStar.Char.char_of_u32 0x10000ul) in
  let b = B.utf8_encode s in
  assert (B.len b = 0ul ==> b == B.empty_bytes)

(* One character fewer fits, and literals still need no proof. *)
let utf8_longest () : B.bytes =
  B.utf8_encode (S.make (pow2 30 - 1) (FStar.Char.char_of_u32 0x10000ul))

let utf8_literal () : B.bytes = B.utf8_encode "hé"

(* What [iutf8_opt] decodes can be encoded again. *)
let reencode (b:B.bytes) : option B.bytes =
  match B.iutf8_opt b with
  | Some s -> Some (B.utf8_encode s)
  | None -> None
