(*
   Copyright 2026 Microsoft Research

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
module FStarC.Syntax.TermKey

open FStarC
open FStarC.Effect
open FStarC.Syntax.Syntax

(* Is this the [range_of] constant? The value of [range_of e] is the position of
   [e], so unlike everywhere else, the position must be taken into account when
   comparing such applications. *)
val is_range_of (t:term) : ML bool

(* A string that identifies a term: terms with the same key are equal up to
   solved uvars, delayed substitutions, embedded values, the names of bound
   variables, ranges (except for the ones that [range_of] observes) and
   metadata. Quotations in the term are identified as by [quoted_term_key].
   Unlike a hash code, distinct terms cannot
   collide, so a key can be used where equality of terms is needed but the
   terms themselves cannot be compared, e.g. across modules.

   Free variables are identified by their index, and unsolved uvars by their
   id.  The key is as large as the term, so prefer FStarC.Syntax.Hash wherever
   the terms are at hand.

   Returns None if the term contains an embedded value that cannot be written
   as a term, see [lazy_is_complete]. *)
val term_key (t:term) : ML (option string)

(* The same for the contents of a quotation, i.e., for a term that is a value
   of type [FStar.Tactics.term]. User programs can take these apart with
   [inspect_ln], [range_of_term], [inspect_ident], etc., so everything that is
   observable that way is part of the key: positions, ascriptions, the effect
   name as written by the user, ... Only what the views seal is left out, i.e.,
   the names of bound variables. *)
val quoted_term_key (t:term) : ML (option string)

(* Are these the same value of type [FStar.Tactics.term]? If this returns false,
   then they are not necessarily different. This is the only equality to use for
   the contents of [Tm_quoted]: any coarser one is unsound, see #5097. *)
val equal_quoted_term (t1 t2:term) : ML bool
