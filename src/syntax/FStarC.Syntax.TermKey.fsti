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

(* A string that identifies a term: terms with the same key are equal up to
   solved uvars, delayed substitutions, lazy terms, the names of bound
   variables, ranges (except for the ones that [range_of] observes) and
   metadata.  Unlike a hash code, distinct terms cannot
   collide, so a key can be used where equality of terms is needed but the
   terms themselves cannot be compared, e.g. across modules.

   Free variables are identified by their index, and unsolved uvars by their
   id.  The key is as large as the term, so prefer FStarC.Syntax.Hash wherever
   the terms are at hand. *)
val term_key (t:term) : ML string
