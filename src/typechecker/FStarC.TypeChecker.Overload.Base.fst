(*
   Copyright 2008-2025 Microsoft Research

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

(** The classification of types used by overload resolution (see
    [FStarC.TypeChecker.Overload]). In its own module so that [Env] can refer
    to it. *)
module FStarC.TypeChecker.Overload.Base

open FStarC
open FStarC.Effect
open FStarC.Syntax.Syntax

(** The classification of a type for the purposes of overload resolution: the
    head symbol of its unrefined weak-head normal form. *)
type base_typ =
  (** The head is an fvar that weak-head normalization could not unfold: an
      abstract or assumed type, or a type constructor. Compared by head symbol
      only, so [list int] and [list bool] both classify as [Base_rigid list] and
      are indistinguishable. That is intentional: it keeps the test purely
      syntactic and immune to unification variables appearing in the type
      arguments, which is what makes it safe to run speculatively. *)
  | Base_rigid of fv
  (** The head is a universe. The universe itself is deliberately not recorded:
      comparing universes would make universe-polymorphic candidates look
      incompatible when they are not. *)
  | Base_type
  (** The head is [FStar.Ghost.erased], applied to one argument: the [fv] is
      that head and the [base_typ] is the classification of the argument.

      [erased t] is the one head whose arguments matter, because it is the one
      head the elaborator will strip: [maybe_coerce_lc] inserts [reveal] to
      turn an [erased t] into a [t] and [hide] to turn a [t] into an [erased
      t], and those are the only types those two coercions relate. Recording
      the argument is what lets [coercible] say that [erased nat] can reach an
      [int] but not a [FStar.UInt32.t]; classifying it as a rigid [erased]
      alone leaves no way to tell those apart, and treating [erased] as
      compatible with everything makes every machine-integer overload survive
      a ghost argument. *)
  | Base_erased of fv & base_typ
  (** A unification variable, a bound or type variable, an unresolved implicit,
      an arrow, or a type we simply could not compute. Never eliminates
      anything. Arrows land here on purpose, since a candidate's formal may be a
      type abbreviation we chose not to unfold. *)
  | Base_unknown
