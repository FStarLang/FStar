(*
   Copyright 2025 Microsoft Research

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

module TotalStt
#lang-pulse
open Pulse.Lib.Pervasives

(* Buying later credits consumes step-index budget, so it is only allowed
   in divergent computations. *)
[@@expect_failure [228]]
fn buy_in_total ()
  ensures later_credit 1
{
  later_credit_buy 1
}

divergent
fn buy_in_div ()
  ensures later_credit 1
{
  later_credit_buy 1
}

(* A total function that opens an invariant takes its later credit
   from its caller. *)
fn open_with_prepaid_credit (i:iname) (p:slprop)
  preserves inv i p
  requires later_credit 1
{
  with_invariants unit emp_inames i p emp (fun _ -> emp) fn _ {
    ()
  }
}

[@@expect_failure [228]]
fn open_without_credit (i:iname) (p:slprop)
  preserves inv i p
{
  with_invariants unit emp_inames i p emp (fun _ -> emp) fn _ {
    ()
  }
}

divergent
fn open_in_div (i:iname) (p:slprop)
  preserves inv i p
{
  later_credit_buy 1;
  open_with_prepaid_credit i p
}

(* A total stt computation is no longer a Type0 value. *)
[@@expect_failure]
let stt_is_not_small : Type0 = unit -> stt unit emp (fun _ -> emp)

let stt_div_is_small : Type0 = unit -> stt_div unit emp (fun _ -> emp)

(* stt and stt_div are strictly positive in their result type and
   postcondition, so they can appear in recursive types. *)
noeq type proc : Type u#4 = | P : stt proc emp (fun _ -> emp) -> proc
noeq type proc_div : Type0 = | PD : stt_div proc_div emp (fun _ -> emp) -> proc_div
noeq type proc_post : Type u#4 = | PP : stt unit emp (fun _ -> emp) -> stt proc_post emp (fun (x:proc_post) -> emp) -> proc_post

(* ... but not in their precondition. *)
[@@expect_failure [3]]
noeq type bad_pre : Type u#4 = | B : stt unit (pure (forall (x:bad_pre -> bool). True)) (fun _ -> emp) -> bad_pre
