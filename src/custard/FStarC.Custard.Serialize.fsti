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
(* Serialization of the Custard IR, for unit interfaces (.cui files), with
   FStarC.Serialize so that every backend reads and writes the same bytes.
   A change to the IR types needs a matching change here, and a bump of
   [FStarC.Custard.Unit.current_version]. *)
module FStarC.Custard.Serialize

open FStarC.Effect
open FStarC.Serialize
open FStarC.Custard.Syntax

instance val serializable_name       : serializable name
instance val serializable_cty        : serializable cty
instance val serializable_flag       : serializable flag
instance val serializable_dexternal  : serializable dexternal
instance val serializable_decl       : serializable decl
instance val serializable_type_info  : serializable type_info
