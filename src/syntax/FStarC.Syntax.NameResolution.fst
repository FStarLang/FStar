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
open FStarC
open FStarC.List

type cont_t 'a =
    | Cont_ok of 'a  (* found *)
    | Cont_fail      (* not found, do not retry *)
    | Cont_ignore    (* not found, retry *)

type step 'm 'a =
  | Visit of 'm
  | Local_result of cont_t 'a

(* Visit candidates in lookup order. A failed lookup stops the whole
   search. Return true from [accept] when no more hits are needed. *)
let walk_includes (#k:Type0) {| FStarC.Class.Deq.deq k |} {| FStarC.Class.Hashable.hashable k |}
    (key:'m -> k) (candidates:'m -> ML (list (step 'm 'a)))
    (accept:'a -> ML bool) (root:'m) : ML unit =
  let rec search seen (pending:list (step 'm 'a)) : ML unit =
    match pending with
    | [] | Local_result Cont_fail :: _ -> ()
    | Local_result Cont_ignore :: rest -> search seen rest
    | Local_result (Cont_ok v) :: rest ->
      if not (accept v) then search seen rest
    | Visit m :: rest ->
      let name = key m in
      if HashTable.mem seen name then search seen rest
      else begin
        HashTable.add seen name ();
        search seen (candidates m @ rest)
      end
  in
  match candidates root with
  | [] | [Local_result Cont_fail] | [Local_result Cont_ignore] -> ()
  | [Local_result (Cont_ok v)] -> ignore (accept v)
  | steps ->
    let seen = HashTable.create 8 in
    HashTable.add seen (key root) ();
    search seen steps

type binding 'm =
  | Namespace of lident
  | Abbreviation of ident & 'm
  | Other

(* Search from the innermost scope. Only an unqualified module name
   can denote an abbreviation. Continue past a tentative binding
   if [accept] returns false. Try the literal name last. *)
let resolve_module (project:'s -> binding 'm) (lookup:lident -> ML (option 'm))
    (accept:'s -> 'm -> ML bool) (honor_ns:bool) (lid:lident) (scope:list 's) =
  let short = Nil? (ns_of_lid lid) in
  let rec search scope : ML (option 'm) =
    match scope with
    | [] -> lookup lid
    | entry :: rest ->
      let candidate =
        match project entry with
        | Namespace ns when honor_ns ->
          let full = lid_of_path (path_of_lid ns @ path_of_lid lid) (range_of_lid lid) in
          lookup full
        | Abbreviation (name, m)
          when short && string_of_id name = string_of_id (ident_of_lid lid) -> Some m
        | _ -> None
      in
      match candidate with
      | Some m when accept entry m -> Some m
      | _ -> search rest
  in
  search scope
