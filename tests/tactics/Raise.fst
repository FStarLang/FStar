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
module Raise

open FStar.Tactics.V2

exception Ex1
exception Ex2

let _ =
  assert True by begin
    let i =
      match catch (fun () -> raise #int Ex1) with
      | Inr x -> 1
      | Inl Ex1 -> 2
      | Inl e -> raise e
    in ()
  end

[@@(expect_failure [228])]
let x =
  assert True by begin
    let i =
      match catch (fun () -> raise #int Ex2) with
      | Inr x -> 1
      | Inl Ex1 -> 2
      | Inl e -> raise e
    in ()
  end

let f =
  assert True by begin
    let i =
      try raise Ex1; 1 with
      | Ex1 -> 2
      | e -> raise e
    in
    if i <> 2 then fail ""
  end

[@@(expect_failure [228])]
let _ =
  assert True by begin
    let i =
      try raise Ex2; 1 with
      | Ex1 -> 2
      | e -> raise e
    in ()
  end

let keep (#a:Type) (x:a) : Type0 = True

exception Ex3 of term

(* A uvar created in a [catch] that fails escapes in the exception; it
   must not be usable once the transaction is rolled back, even after a
   later [catch] opens a newer transaction. *)
[@@expect_failure [334]]
let bad () : Lemma False =
  assert False by begin
    let u =
      match catch #term (fun () -> raise (Ex3 (uvar_env (cur_env ()) (Some (`squash False))))) with
      | Inl (Ex3 u) -> u
      | _ -> fail "no"
    in
    let _ = catch #unit (fun () -> ()) in
    let _ = tcut (mk_e_app (`keep) [u]) in
    smt ();
    smt ()
  end

(* A uvar created in a [catch] that succeeds is still usable. *)
let good () : Lemma True =
  assert True by begin
    let u =
      match catch #term (fun () -> uvar_env (cur_env ()) (Some (`int))) with
      | Inr u -> u
      | _ -> fail "no"
    in
    let _ = catch #unit (fun () -> ()) in
    if not (unify u (`1)) then fail "unify";
    let _ = tcut (`(`#u == 1)) in
    smt ();
    trivial ()
  end
