(*
   Copyright 2023 Microsoft Research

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

module Pulse.Checker.ST

module T = FStar.Tactics.V2

open Pulse.Syntax
open Pulse.Typing
open Pulse.Checker.Base

// Besides checking an ordinary stateful call, split a call to a function with
// an exception comp type (C_ST_Exn/C_STDiv_Exn) into normal continuation and
// lexical propagation. The callback checks that
// generated control flow; post_hint applies to the unwrapped normal result.
val check
  (g:env)
  (pre:term)
  (post_hint:post_hint_opt g)
  (res_ppname:ppname)
  (t:st_term{Tm_ST? t.term})
  (check:check_t)
  : T.Tac (checker_result_t g pre post_hint)
