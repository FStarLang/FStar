(*
   Copyright 2024 Microsoft Research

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
module Pulse.Lib.Par
open Pulse.Lib.Send
open PulseCore.Observability
open Pulse.Lib.Core
open Pulse.Lib.ConditionVar

#lang-pulse

divergent
fn par (#preL: slprop) #postL #preR #postR
  {| is_send preL, is_send postL, is_send preR, is_send postR |}
  (f:unit -> stt unit preL (fun _ -> postL))
  (g:unit -> stt unit preR (fun _ -> postR))
  requires preL
  requires preR
  ensures postL
  ensures postR
{
  let c = create postL #_;
  fork' (preL ** send c postL) fn _ {
    f ();
    later_credit_buy 1;
    signal c #postL;
  };
  g ();
  wait c #postL;
}

(* A possibly-divergent variant of [par]: the two sub-computations may
   themselves diverge (e.g. spin/CAS-retry loops), so the whole parallel
   composition is divergent. *)
divergent fn par_div (#preL: slprop) #postL #preR #postR
  {| is_send preL, is_send postL, is_send preR, is_send postR |}
  (f:unit -> stt_div unit preL (fun _ -> postL))
  (g:unit -> stt_div unit preR (fun _ -> postR))
  requires preL
  requires preR
  ensures postL
  ensures postR
{
  let c = create postL #_;
  fork' (preL ** send c postL) fn _ {
    f ();
    later_credit_buy 1;
    signal c #postL;
  };
  g ();
  wait c #postL;
}
