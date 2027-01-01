(*
   Copyright 2008-2014 Nikhil Swamy and Microsoft Research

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

module FStarC.Syntax.NameResolution

open FStarC.Effect
open FStarC.Ident

type cont_t 'a =
    | Cont_ok of 'a  (* found *)
    | Cont_fail      (* not found, do not retry *)
    | Cont_ignore    (* not found, retry *)

type step 'm 'a =
  | Visit of 'm & ident
  | Local_result of cont_t 'a

(* Supply candidates in lookup order. The desugarer knows which names
   are visible. Dependency analysis must stop at an unknown export.
   With [collect], keep shadowed hits for overload resolution. *)
val find_in_includes :
    collect:bool
 -> key:('m -> string)
 -> candidates:('m -> ident -> ML (list (step 'm 'a)))
 -> default:cont_t 'a
 -> 'm -> ident
 -> ML (cont_t 'a & list 'a)

type binding 'm =
  | Namespace of lident
  | Abbreviation of ident & 'm
  | Other

(* Search from the innermost scope. Only an unqualified module name
   can denote an abbreviation. Try the literal name last. *)
val resolve_module :
    project:('s -> binding 'm)
 -> lookup:(lident -> ML (option 'm))
 -> honor_ns:bool -> lident -> list 's
 -> ML (option 'm)
