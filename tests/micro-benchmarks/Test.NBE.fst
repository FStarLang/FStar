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
module Test.NBE
// [iota; zeta; simplify; primops; delta_attr [`%va_qattr]; delta_only normal_steps]
unfold let normal (#a:Type) (x:a) : a = norm [primops; nbe] x
val x : bool
let x = normal (true && false)

val easy : n:nat -> Lemma (n + 2 = n + normal (1 + 1))
let easy n = ()

let rec append_int (x y:list int) : Tot (list int) =
  match x with
  | [] -> y
  | hd::tl -> hd::append_int tl y


let test1 =
  assert (norm [primops; delta; zeta; nbe] (append_int [1;2;3;4;5;6;7] [8;9])
          = [1;2;3;4;5;6;7;8;9])


let rec append (#a:Type) (x y:list a) : Tot (list a) =
  match x with
  | [] -> y
  | hd::tl -> hd::append tl y


let test2 =
  assert (norm [primops; delta; zeta; nbe] (append [1;2;3;4;5;6;7] [8;9])
          = [1;2;3;4;5;6;7;8;9])

let test3 =
  assert (norm [primops; delta; zeta; nbe] (List.append [1;2;3;4;5;6;7] [8;9])
          = [1;2;3;4;5;6;7;8;9])

// #set-options "--debug NBE --fuel 0"

(* NBE used to decide that two equal machine-integer constants (reached
   via reflection as Tm_constant (Const_machine_int ..)) are different. *)
module T = FStar.Tactics.V2
let k1 : FStar.UInt32.t =
  _ by (T.exact (T.pack (T.Tv_Const (T.C_MachineInt 1 (FStar.Sealed.seal FStar.IntegerLiteral.Dec) T.Unsigned T.Int32))))

[@@expect_failure [228]]
let test_mint_neq () =
  assert (not (k1 = k1)) by (T.norm [nbe; primops; delta]; T.trivial ())

let test_mint_eq () =
  assert (k1 = k1) by (T.norm [nbe; primops; delta]; T.trivial ())

(* NBE without zeta reads back an unreduced mutual local let rec, which
   pure_subterms_within_computations enables; it used to swap ev and od.
   Here ev 2 = od 1 = ev 0 = k, so mutual_f 1 2 = 2. *)
open FStar.Tactics.V2

let mutual_f (n:nat) (k:nat) : nat =
  let rec ev (i:nat) : Tot nat (decreases i) = if i = 0 then k else od (i-1)
  and od (i:nat) : Tot nat (decreases i) = if i = 0 then n else ev (i-1) in
  ev 2

let pswc = delta_qualifier ["pure_subterms_within_computations"]

[@@expect_failure [19]]
let test_mutual_wrong =
  assert (mutual_f 1 2 = 1) by (norm [nbe; pswc; delta_only [`%mutual_f]]; compute ())

let test_mutual_right =
  assert (mutual_f 1 2 = 2) by (norm [nbe; pswc; delta_only [`%mutual_f]]; compute ())

(* A partially applied primop is read back with its arguments in order *)
let app_bool (f: bool -> bool) (x:bool) : bool = f x

[@@expect_failure [19]]
let primop_partial_wrong = assert (normal (app_bool ((=) true) true) == false)

let primop_partial_right = assert (normal (app_bool ((=) true) true) == true)
