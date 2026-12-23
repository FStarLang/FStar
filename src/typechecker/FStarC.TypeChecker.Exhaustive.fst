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

open FStarC
open FStarC.Effect
open FStarC.List
open FStarC.Syntax.Syntax
module Env = FStarC.TypeChecker.Env
module I = FStarC.Ident
module C = FStarC.Const

type cell =
  | Wild
  | Con of I.lident & list cell
  | Bool of bool
  | Other (* any other constant: its type's values are never all listed *)

let rec cell_of_pat (p:pat) : ML cell =
  match p.v with
  | Pat_var _
  | Pat_dot_term _ -> Wild
  | Pat_constant C.Const_unit -> Wild
  | Pat_constant (C.Const_bool b) -> Bool b
  | Pat_constant _ -> Other
  | Pat_cons (fv, _, args) -> Con (fv.fv_name, List.map (fun (p, _) -> cell_of_pat p) args)

let rec wilds (n:nat) : list cell = if n = 0 then [] else Wild :: wilds (n - 1)

let ty_of_datacon (env:Env.env) (d:I.lident) : ML (option I.lident) =
  match Env.lookup_qname env d with
  | Some (Inr ({ sigel = Sig_datacon {ty_lid} }, _), _) -> Some ty_lid
  | _ -> None

(* Is the matrix [rows] exhaustive, i.e. does every vector of values (of the
   right types) match some row? Rows that cannot be specialised consistently
   (e.g. a constructor used at two different arities) are dropped, which can
   only make the answer more conservative. *)
let rec exhaustive (env:Env.env) (fuel:ref int) (rows:list (list cell)) : ML bool =
  fuel := !fuel - 1;
  if !fuel < 0 then false else
  match rows with
  | [] -> false
  | [] :: _ -> true
  | _ ->
    let heads = List.choose (fun (r:list cell) -> match r with | c :: _ -> Some c | [] -> None) rows in
    let default () : ML bool =
      exhaustive env fuel
        (List.choose (fun (r:list cell) -> match r with | Wild :: rest -> Some rest | _ -> None) rows)
    in
    let specialize (arity:nat) (matches:cell -> option (list cell)) : ML bool =
      exhaustive env fuel
        (List.choose (fun (r:list cell) ->
           match r with
           | Wild :: rest -> Some (wilds arity @ rest)
           | c :: rest -> (match matches c with
                           | Some args -> Some (args @ rest)
                           | None -> None)
           | [] -> None) rows)
    in
    match List.tryFind (fun (c:cell) -> not (Wild? c)) heads with
    | None -> default ()
    | Some (Bool _) ->
      let is_bool (b:bool) (c:cell) : bool = match c with | Bool b' -> b = b' | _ -> false in
      let has (b:bool) = List.existsb (is_bool b) heads in
      if has true && has false
      then List.for_all (fun (b:bool) ->
             specialize 0 (fun c -> if is_bool b c then Some [] else None)) [true; false]
      else default ()
    | Some (Con (d0, _)) ->
      let arity_of (d:I.lident) : ML (option nat) =
        List.tryPick (fun (c:cell) ->
          match c with
          | Con (d', args) -> if I.lid_equals d d' then Some (List.length args) else None
          | _ -> None) heads
      in
      begin match ty_of_datacon env d0 with
      | None -> default ()
      | Some ty ->
        let is_induc, ds = Env.datacons_of_typ env ty in
        if is_induc && List.for_all (fun d -> Some? (arity_of d)) ds
        then List.for_all (fun d ->
               let arity = Some?.v (arity_of d) in
               specialize arity (fun c ->
                 match c with
                 | Con (d', args) ->
                   if I.lid_equals d d' && List.length args = arity then Some args else None
                 | _ -> None)) ds
        else default ()
      end
    | Some _ -> default ()

let branches_exhaustive (env:Env.env) (brs:list (pat & option term)) : ML bool =
  let rows = List.choose (fun (p, w) -> if None? w then Some [cell_of_pat p] else None) brs in
  exhaustive env (mk_ref 2000) rows
