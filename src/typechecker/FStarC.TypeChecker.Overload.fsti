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

(** Shared machinery for type-based overloading resolution.

    F* resolves a name to a candidate set at desugaring time and then uses type
    information to pick among the candidates while typechecking. This module
    holds the parts of that process that are common to every flavour of it:
    classifying a type by its rigid head symbol, deciding when two such
    classifications are definitely incompatible, decomposing a candidate's type
    into formals, and rendering candidates in diagnostics.

    What is deliberately *not* here is the scoring, i.e. the choice of which
    signal discriminates between candidates. That differs per flavour: record
    literals use the expected type and then the set of field names, record
    patterns use the scrutinee type, projectors use the type of the first
    argument, and ordinary names use arity plus all argument types plus the
    expected type. Each caller supplies its own.

    The overriding invariant is that classification here must
    *over-approximate* compatibility: a candidate may be eliminated only when it
    is definitely ill-typed. A false-positive elimination is the only way
    overloading can reject a program that scope-order name resolution alone
    would have accepted. *)
module FStarC.TypeChecker.Overload

open FStarC
open FStarC.Effect
open FStarC.Syntax.Syntax
open FStarC.TypeChecker.Env

module S = FStarC.Syntax.Syntax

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

(** Toggle for [--debug Overload]. *)
val dbg : ref bool

instance val showable_base_typ : Class.Show.showable base_typ

(** Classify [t]. Normalizes with [Unascribe; Unmeta; Unrefine], so
    [x:nat{x > 17}] classifies the same as [int], and [eqtype] the same as
    [Type].

    Normalization must not unfold abstract types. [FStar.UInt32.t] is declared
    [new val t : eqtype] and so stays rigid; were it to collapse to [Prims.int],
    an overload of [+] on machine integers would be indistinguishable from the
    one on [int].

    [FStar.Ghost.erased t] is the sole exception to "head symbol only": it
    yields [Base_erased], which carries the classification of [t] as well. See
    that constructor. *)
val base_of_typ : env -> typ -> ML base_typ

(** [base_of_typ] restricted to the rigid case. This is the signal the record
    and projector paths use: the head type constructor of a type, if there is
    one. *)
val base_head_fv : env -> typ -> ML (option fv)

(** The source and target of a [@@coercion]-annotated function of type [f_typ],
    classified by rigid head symbol: [f : b1 -> ... -> bN -> TB -> M TC] is a
    way of turning a [TB] into a [TC], so this returns the head of [TB] and the
    head of [TC].

    [None] when [f_typ] is not an arrow, or when either end has no rigid head;
    [Util.find_coercion] declines such a candidate for exactly that reason.

    [find_coercion] and [coercible] both use it, through
    [coercions_in_scope], so they agree by construction on which coercions
    exist. *)
val coercion_source_and_target : env -> typ -> ML (option (fv & fv))

(** Every [@@coercion] function in scope that [coercion_source_and_target]
    classifies, in the order [Env.lookup_attr] returns them. Computed once per
    module and kept in [env.coercions]. *)
val coercions_in_scope : env -> ML (list Env.coercion_info)

(** Could a term whose type classifies as [src] *possibly* be passed where a
    [tgt] is expected?

    [Base_unknown] is coercible to and from everything; this is the
    over-approximation that keeps resolution conservative. Two rigid heads are
    coercible when they are the same lident, and also when a coercion relates
    them in that direction, since the elaborator will insert one: [bool] to
    [prop] and [Type] by [b2t] and [squash], [prop] to [bool] by [t2b]; and
    every [@@coercion]-annotated function in scope relates its argument's head
    to its result's head. The last of these is read out of [env] on demand, and
    only once the heads are already known to differ.

    [hide] and [reveal] are handled by stripping [Base_erased] off both ends
    before any of that, since those two coercions relate [erased t] to [t] and
    to nothing else. An [erased t] therefore reaches exactly what a [t]
    reaches. A [@@coercion] function that names [erased] at either end is still
    honoured on the unstripped classification, so declaring one cannot lose a
    candidate.

    The direction matters: a user coercion [t -> int] makes an argument of type
    [t] acceptable where an [int] is expected, but says nothing about the
    reverse, and treating it as if it did would keep candidates that cannot
    apply. The relation is therefore reflexive but neither symmetric nor -- with
    [Base_unknown] relating everything -- transitive. *)
val coercible : env -> base_typ -> base_typ -> ML bool

(** [coercible] in either direction, for the positions where the caller cannot
    tell which of the pair the elaborator would coerce: formals of two function
    types stand in contravariant position, so the direction is not determined.
    Symmetry only ever keeps more candidates, which is the safe direction. *)
val compatible : env -> base_typ -> base_typ -> ML bool

(** Split [t] into its formals and result, normalizing enough to see through
    type abbreviations and [Tot] wrappers. Implicit binders are retained; the
    caller decides how to line them up with explicit arguments. *)
val formals_of_typ : env -> typ -> ML (list binder & comp)

(** The classification of the [i]th *explicit* formal of a function of type [t],
    0-based, or [Base_unknown] if [t] has no such formal (in which case nothing
    can be concluded and nothing may be eliminated). *)
val nth_explicit_formal_base : env -> typ -> int -> ML base_typ

(** Can a function of type [t] be applied to [n] explicit arguments?

    Conservative: returns [true] whenever we cannot tell, e.g. when the result
    after consuming the visible binders is not syntactically an arrow but might
    still reduce to one. Only a candidate that definitely runs out of binders is
    rejected. *)
val arity_compatible : env -> typ -> int -> ML bool

(** Render a candidate set for an error message or a debug trace: each
    candidate's fully qualified name and type, one per line. *)
val candidates_doc : env -> list fv -> ML (list Pprint.document)

(** Forget which ambiguities have been reported.

    Resolution itself runs once, during elaboration; what repeats is the term.
    Elaboration makes several copies of one piece of source, each keeping the
    range it came from, and checks each: the computation type of a [let rec] is
    lifted into the type of the binding while the ascription stays on the body,
    the binders of a [let rec] appear in both, the body of a branch is
    elaborated once per or-pattern disjunct, the head of a record update is
    visited again while its fields are resolved. A single occurrence therefore
    reaches [resolve] several times and would otherwise be reported once per
    visit. Reporting is instead idempotent per occurrence, and this resets that
    memory. It must be called once per top-level declaration: often enough that
    re-checking a declaration reports afresh, which the interactive mode depends
    on, and not so often that the repeated visits within one declaration are
    treated as distinct. *)
val reset_ambiguity_reports : unit -> ML unit

(** Pick a candidate for an overloaded name.

    [resolve env speculate primary alts args expected] chooses among
    [primary :: alts], which are given in scope order, innermost binding first.
    [primary] is therefore the candidate that scope-order name resolution
    selects on its own, i.e. the answer when overloading is disabled.

    [speculate] classifies the type of an argument term. It is supplied by the
    caller because this module cannot depend on the typechecker; it is expected
    to typecheck the term speculatively and to return [Base_unknown] rather
    than raising if that fails. It is called at most once per explicit
    argument, and only while more than one candidate is still in play.

    [args] are the *explicit* arguments at the application site, in order;
    [expected] is the expected type of the whole application, if known.

    The algorithm is a sequence of filters -- arity, then each argument
    left to right, then the result type -- and it is conservative in three
    separate ways:

      - a candidate is eliminated only when its formal and the argument have
        two *different rigid heads* that no coercion bridges, so anything
        unknown eliminates nothing, and "different rigid heads" is weaker than
        "different types" on purpose: the elaborator inserts coercions, so
        [coercible] relates two heads whenever a coercion in scope turns one
        into the other;
      - if a filter would eliminate *every* remaining candidate it is skipped
        entirely, so we never turn a type error into a resolution error;
      - if several candidates survive, we return the first of *them*, in scope
        order.

    One filter is a preference rather than an elimination: when an argument's
    type has a known head (modulo [erased]), candidates whose formal at that
    position also has one are preferred over candidates whose formal is
    [Base_unknown] (typically a type variable): the former are more specific.
    An argument of unknown type expresses no preference. So with
    [( |-> ) : p -> r -> slprop] innermost and [( |-> ) : p -> frac r -> slprop],
    an argument [Frac f v] selects the latter, [v : bool] eliminates it, and an
    argument of unknown type gets the scope-order answer, the former.

    Note that the last point returns the first *surviving* candidate, which is
    [primary] only when [primary] survived every filter. If [primary] was
    eliminated and more than one alternative remains, the answer is an
    alternative. [resolve] thus preserves the scope-order answer exactly when
    the filters do not reject it, and it never revisits a rejection.

    The answer is final: the caller uses it as the meaning of the occurrence
    and checks the resulting term like any other. Nothing re-checks the
    candidates that were passed over, so which name an occurrence denotes is a
    function of the candidates' types and of the application site, and not of
    whether some other candidate would have typechecked.

    The whole weight of the design therefore rests on [coercible] being an
    over-approximation. It reasons about rigid head symbols and, although it
    knows which heads a coercion can bridge, it cannot see refinements,
    subtyping or typeclass constraints, so anything it cannot rule out it must
    keep; a candidate eliminated in error is not recoverable later.

    Under [--ext fstar:overload=strict] a surviving set of more than one
    candidate is reported as [Error_AmbiguousName] instead of being silently
    resolved. The first survivor is still returned, so that a single file
    reports all of its ambiguities rather than stopping at the first, and so
    that [--warn_error] can demote the report and recover the scope-order
    answer. A given occurrence is reported at most once per top-level
    declaration; see [reset_ambiguity_reports]. *)
val resolve :
     env
  -> (term -> ML base_typ)
  -> fv
  -> list fv
  -> list term
  -> option typ
  -> ML fv

