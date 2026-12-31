(*
   Copyright 2008-2018 Microsoft Research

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
module Bug1535b

[@@(expect_failure [3])]
exception E1 of (exn -> int)

[@@(expect_failure [3])]
exception E2 of (exn -> exn)

[@@(expect_failure [3])]
exception E3 of ((exn -> int) -> int)

[@@(expect_failure [3])]
exception E4 of exn & (exn -> int)

[@@(expect_failure [3])]
exception E5 of exn & (exn -> exn)

(* Here's how to exploit it if it succeeded: *)

// let f (e:exn) : exn =
//   match e with
//   | E1 f -> f e
//   | e -> e
//
// let g : exn = E1 f
//
// let h = f (E1 f) (* would loop on execution *)

(* Good ones *)
exception G0 of int
exception G1 of exn
exception G2 of (int -> exn)
exception G3 of (int -> exn & exn)
exception G4 of (int -> exn) & exn

(* exn hidden behind other names, which the check must look through *)
noeq type wrap = | Wr : (exn -> bool) -> wrap
[@@(expect_failure [3])]
exception H1 of wrap

noeq type wrap2 = | Wr2 : wrap -> wrap2
[@@(expect_failure [3])]
exception H2 of list wrap2

noeq type box = | Box : exn -> box
[@@(expect_failure [3])]
exception H3 of (box -> int)

let exn' = exn
[@@(expect_failure [3])]
exception H4 of (exn' -> int)

let rec exn_to_int (n:nat) : Type0 = if n = 0 then (exn -> int) else exn_to_int (n - 1)
[@@(expect_failure [3])]
exception H5 of exn_to_int 1

irreducible let hidden : (t:Type0{t == (exn -> bool)}) = exn -> bool
[@@(expect_failure [3])]
exception H6 of hidden

(* Good ones: exn strictly positive behind other names *)
noeq type tree = | Node : list exn -> tree
exception G5 of tree
exception G6 of (int -> list tree)
exception G7 of box & exn'
exception G8 of FStar.Pervasives.result int
irreducible let hidden_int : Type0 = int
exception G9 of hidden_int
