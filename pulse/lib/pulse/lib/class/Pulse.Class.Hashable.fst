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

module Pulse.Class.Hashable

module SZ = FStar.SizeT

(* Types with a hash function, as used by the hash tables in
   Pulse.Lib.HashTable and Pulse.Lib.HashTableChained.

   The tables' ownership predicates are indexed by the instance, so all the
   operations on one table must use the same one. To hash the same type in two
   ways, wrap it in a new type.

   There are deliberately no instances here: a good hash depends on how the
   keys are distributed, which only the client knows. *)
class hashable (k:Type) = {
  [@@@FStar.Attributes.custard_inline]
  hash : k -> SZ.t;
}
