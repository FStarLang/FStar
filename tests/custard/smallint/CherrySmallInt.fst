module CherrySmallInt

(* FStarC.SmallInt-c.cherry.fst: signed comparisons, wrapping arithmetic,
   bitwise operations, conversions and the array accessors. *)
open FStarC.Effect
module S = FStarC.SmallInt
module IA = FStar.ImmutableArray.Base

let check (b:bool) (n:int) (acc:int) : int = if b then acc else acc * 100 + n

let main () : ML FStar.UInt32.t =
  let m5 = S.of_int (-5) in
  let p7 = S.of_int 7 in
  (* Equal to [m5] and [p7] without being the same variable: the operators
     are inlined, and a C compiler warns about comparing a variable with
     itself. *)
  let m5' = S.of_int (-5) in
  let p7' = S.of_int 7 in
  let e = 0 in
  let e = check (S.show m5 = "-5" && S.show p7 = "7") 1 e in
  let e = check (S.to_int S.(m5 + p7) = 2) 2 e in
  let e = check (S.to_int S.(m5 - p7) = -12) 3 e in
  let e = check S.(m5 < p7 && m5 <= m5' && p7 > m5 && p7 >= p7' && not (p7 < m5)) 4 e in
  let e = check (S.max m5 p7 = p7 && S.min m5 p7 = m5) 5 e in
  let e = check (S.(zero - one) = S.minus_one) 6 e in
  let big = S.of_int 9223372036854775807 in
  let e = check (S.show S.(big + one) = "-9223372036854775808") 7 e in
  let e = check S.(big + one < zero) 8 e in
  let e = check (S.to_int (S.of_char 'a') = 97
                 && S.to_int (S.of_char '\u03b1') = 945) 9 e in
  let arr = IA.of_list ["x"; "y"; "z"] in
  let e = check (S.to_int (S.array_length arr) = 3
                 && S.array_index arr (S.of_int 2) = "z") 10 e in
  let e = check (S.int_compare 3 5 = S.minus_one && S.int_compare 5 5 = S.zero
                 && S.int_compare 6 5 = S.one) 11 e in
  let e = check (S.(string_compare "abc" "abd" < zero)
                 && S.string_compare "q" "q" = S.zero
                 && S.(string_compare "b" "a" > zero)) 12 e in
  let e = check (S.to_int S.(m5 * p7) = -35
                 && S.show S.(big * S.of_int 2) = "-2") 13 e in
  let e = check (S.to_int (S.logand (S.of_int 12) (S.of_int 10)) = 8
                 && S.to_int (S.logor (S.of_int 12) (S.of_int 10)) = 14
                 && S.to_int (S.logxor (S.of_int 12) (S.of_int 10)) = 6
                 && S.lognot m5 = S.of_int 4) 14 e in
  let e = check (S.to_int (S.shift_left p7 (S.of_int 3)) = 56
                 && S.show (S.shift_left S.one (S.of_int 63)) = "-9223372036854775808"
                 && S.to_int (S.shift_right (S.of_int (-64)) (S.of_int 3)) = -8
                 && S.shift_right big (S.of_int 62) = S.one) 15 e in
  if e = 0 then 0ul else 1ul
