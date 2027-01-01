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

let find_in_includes collect (key:'m -> string) candidates (default:cont_t 'a) ns id =
  let rec search seen first acc (pending:list (step 'm 'a)) : ML (cont_t 'a & list 'a) =
    let finish () = match first with
      | None -> default, []
      | Some k -> k, List.rev acc
    in
    match pending with
    | [] -> finish ()
    | Visit (m, id) :: rest ->
      (* Two includes of the same module can rename different identifiers. *)
      let k = key m, string_of_id id in
      if List.mem k seen then search seen first acc rest
      else search (k :: seen) first acc (candidates m id @ rest)
    | Local_result Cont_ignore :: rest -> search seen first acc rest
    | Local_result Cont_fail :: _ -> finish ()
    | Local_result (Cont_ok v) :: rest ->
      if not collect then Cont_ok v, []
      else match first with
           | None -> search seen (Some (Cont_ok v)) acc rest
           | Some _ -> search seen first (v :: acc) rest
  in
  search [] None [] [Visit (ns, id)]

let resolve_module project (lookup:lident -> ML (option 'm)) honor_ns lid scope =
  let short = Nil? (ns_of_lid lid) in
  let rec search scope : ML (option 'm) =
    match scope with
    | [] -> lookup lid
    | entry :: rest ->
      match project entry with
      | Namespace ns when honor_ns ->
        let full = lid_of_path (path_of_lid ns @ path_of_lid lid) (range_of_lid lid) in
        (match lookup full with
         | Some m -> Some m
         | None -> search rest)
      | Abbreviation (name, m)
        when short && string_of_id name = string_of_id (ident_of_lid lid) -> Some m
      | _ -> search rest
  in
  search scope
