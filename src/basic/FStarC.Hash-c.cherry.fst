(*
   Copyright 2008-2026 Microsoft Research

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
*)
module FStarC.Hash

(* The Cherry implementation.  Like the OCaml one (FStarC.Hash-ocaml.fst), a
   hash code is a 63-bit two's complement integer, here the low 63 bits of a
   (64-bit) SmallInt with the top bit clear: wrapping 64-bit arithmetic
   agrees with 63-bit arithmetic on the low 63 bits, so masking after each
   multiplication is all it takes.  [mix], [cmp_hash] and [of_int] on
   integers below 2^62 in magnitude agree with the OCaml build; [of_string]
   and [of_int] on larger integers do not, so hash codes (and the
   Tm_inner_let_rec_... SMT symbols named after them) differ between the two
   builds. *)

open FStarC.Effect
module SI = FStarC.SmallInt

type hash_code = SI.t

let max63 : SI.t = SI.of_int 0x7fffffffffffffff

let mask63 (x:SI.t) : SI.t = SI.logand x max63

(* The 63-bit value: bit 62 extended into the top bit.  Between -2^62 and
   2^62, so a small integer in Cherry. *)
let to_int (h:hash_code) : int =
  SI.to_int (SI.shift_right (SI.shift_left h SI.one) SI.one)

let cmp_hash (x y:hash_code) : int = to_int (mask63 SI.(x - y))

let eq_hash (x y:hash_code) : bool = x = y

(* [h] is [to_int h] modulo 2^63, which [n] divides. *)
let bucket (h:hash_code) (n:SI.t) : SI.t = SI.logand h SI.(n - one)

let mix_c : SI.t = SI.of_int 0x1bd1e9955bd1e995

let mix_ (a b:hash_code) : hash_code =
  let k = mask63 SI.(b * mix_c) in
  (* [k] is not negative: the shift is a logical one. *)
  let k = SI.logxor k (SI.shift_right k (SI.of_int 31)) in
  let k = mask63 SI.(k * mix_c) in
  mask63 SI.(SI.logxor a k * mix_c)

(* The 63-bit chunks of [n], least significant first, mixed into [acc]. *)
let rec mix_chunks (acc:hash_code) (n:nat) : Tot hash_code (decreases n) =
  if n = 0 then acc
  else mix_chunks (mix_ acc (SI.of_int (n % 0x8000000000000000)))
                  (n / 0x8000000000000000)

(* Integers that fit are their own hash code, as in the OCaml build. *)
let of_int (i:int) : hash_code =
  if -0x4000000000000000 <= i && i < 0x4000000000000000 then
    mask63 (SI.of_int i)
  else if i < 0 then mix_chunks (SI.of_int 2) (-i)
  else mix_chunks SI.one i

(* A 64-bit hash of the UTF-8 bytes, in ulib/c/cherry.c. *)
[@@custard_extern "cherry_str_hash"]
private assume val str_hash : string -> SI.t

let of_string (s:string) : hash_code = mask63 (str_hash s)

(* See FStarC.Hash-ocaml.fst. *)
let mix (a b:hash_code) : hash_code = mix_ a b

let string_of_hash_code (h:hash_code) : string = string_of_int (to_int h)
