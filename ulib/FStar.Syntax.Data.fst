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
module FStar.Syntax.Data

(* The parts of the syntax that are the same in the compiler
   ([FStarC.Syntax.Syntax]) and in the reflection API
   ([FStar.Stubs.Reflection.V2.Data]). Both [include] this module, so there is
   nothing to convert between them, and nothing to keep in sync.

   The type of terms is abstract to metaprograms, and in the compiler it is
   defined mutually with some of the types here. These take it as a parameter,
   and both sides define abbreviations at their own type of terms. *)

(** Qualifier of an argument in an application. How an implicit argument was
solved for is a property of the binder. *)
type aqualv =
  | Q_Implicit
  | Q_Explicit

(** Qualifier of a binder, in an arrow or an abstraction. *)
type bqualv' (term : Type0) =
  | BQ_Implicit
  | BQ_Explicit
  | BQ_Equality
  | BQ_Meta of term (* an implicit, resolved by running the given tactic *)
  | BQ_TcArg        (* a typeclass argument, resolved by typeclass resolution *)

(** A [decreases] clause: either a lexicographically ordered list of terms, or a
well-founded relation together with a term. *)
type decreases_order' (term : Type0) =
  | Decreases_lex : list term -> decreases_order' term
  | Decreases_wf  : rel:term -> e:term -> decreases_order' term

(** Flags on a computation type. *)
type cflag' (term : Type0) =
  | SMTPAT    : term -> cflag' term (* a [Lemma]'s SMT patterns, as a list literal *)
  | DECREASES : decreases_order' term -> cflag' term
