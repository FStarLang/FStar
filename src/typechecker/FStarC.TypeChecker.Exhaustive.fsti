(*
   Copyright Microsoft Research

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
module FStarC.TypeChecker.Exhaustive

open FStarC.Effect
open FStarC.Syntax.Syntax

(* A purely syntactic, conservative check that a list of branches (pattern and
   optional when clause) covers every value of the scrutinee's type. When it
   returns true, the exhaustiveness obligation of the match is trivial and
   need not be sent to the SMT solver. Nested constructor and boolean patterns
   are handled (it is the usefulness check of Maranget's "Warnings for pattern
   matching"); branches with a when clause are taken to cover nothing. *)
val branches_exhaustive (env:FStarC.TypeChecker.Env.env) (brs:list (pat & option term)) : ML bool
