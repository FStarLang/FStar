(*
   Copyright 2008-2014 Microsoft Research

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

module FStarC.Syntax.Unionfind

open FStarC
open FStarC.Effect
open FStarC.Errors
open FStarC.Syntax.Syntax
open FStarC.Class.Show

module Range = FStarC.Range
module S     = FStarC.Syntax.Syntax
module PU    = FStarC.Unionfind
module BU    = FStarC.Util
module O     = FStarC.Options

type vops_t = {
    next_major : unit -> ML S.version;
    next_minor : unit -> ML S.version;
    last_minor : unit -> ML int
}

let vops =
    let major = mk_ref 0 in
    let minor = mk_ref 0 in
    let next_major () : ML _ =
        minor := 0;
        {major=(BU.incr major; !major);
         minor=0}
    in
    let next_minor () : ML _ =
        {major=(!major);
         minor=(BU.incr minor; !minor)}
    in
    {next_major=next_major;
     next_minor=next_minor;
     last_minor=(fun () -> !minor)}

(* private *)
type tgraph = PU.puf (option S.term & S.uvar_decoration)
(* private *)
type ugraph = PU.puf (option S.universe)

(* The type of the current unionfind graph *)
(* Boxed under Cherry: it lives in [state], and [(get ()).f] would otherwise
   count every field to read one. *)
[@@FStar.Attributes.cherry_boxed]
type uf = {
  term_graph: tgraph;
  univ_graph: ugraph;
  version:version;
  ro:bool;
  (* Intervals of minor versions that were rolled back, newest first *)
  rolled_back:list (int & int);
}

let empty (v:version) : ML _ = {
    term_graph = PU.puf_empty();
    univ_graph = PU.puf_empty();
    version = v;
    ro = false;
    rolled_back = [];
  }

(*private*)
let version_to_string v = Format.fmt2 "%s.%s" (show v.major) (show v.minor)

(* private *)
let state : ref uf =
  mk_ref (empty (vops.next_major()))

(* getting and setting the current unionfind graph
     -- used during backtracking in the tactics engine *)
let get () : ML _ = !state


let is_ro () : ML bool = (get ()).ro

let set_ro () : ML unit =
    let s = get () in
    state := { s with ro = true }

let set_rw () : ML unit =
    let s = get () in
    state := { s with ro = false }

let with_uf_enabled (f : unit -> ML 'a) : ML 'a =
    let s = get () in
    set_rw ();
    let restore () : ML unit = if s.ro then set_ro () in

    let r =
        if O.trace_error ()
        then f ()
        else try f ()
             with | e -> begin
                    restore ();
                    raise e
                  end
    in
    restore ();
    r

let fail_if_ro () : ML unit =
    if (get ()).ro then
      raise_error0 Fatal_BadUvar "Internal error: UF graph was in read-only mode"

let set (u:uf) : ML unit =
    fail_if_ro ();
    state := u

let reset () : ML unit =
    fail_if_ro ();
    let v = vops.next_major () in
    set ({ empty v with ro = false })

type tx =
    | TX of uf & int (* the graph and the first minor version of the transaction *)

////////////////////////////////////////////////////////////////////////////////
//Transacational interface, used in FStarC.TypeChecker.Rel
////////////////////////////////////////////////////////////////////////////////
let new_transaction () : ML _ =
    let uf = get () in
    let v = vops.next_minor() in
    set ({uf with version=v});
    TX (uf, v.minor)
(* The minor versions since [t] began belong to [t] or to transactions nested
   in it. Record them, so that [chk_v_t] rejects their uvars later. *)
let rollback t : ML _ =
    let TX (uf, lo) = t in
    let hi = vops.last_minor () in
    let rolled_back =
      match uf.rolled_back with
      | (lo', hi') :: l when lo = hi' + 1 -> (lo', hi) :: l
      | l -> (lo, hi) :: l
    in
    set ({uf with rolled_back=rolled_back})
let commit (tx:tx) = ()
let update_in_tx (r:ref 'a) (x:'a) = ()

////////////////////////////////////////////////////////////////////////////////
//Interface for term unification
////////////////////////////////////////////////////////////////////////////////
(* private *)
let get_term_graph () : ML _ = (get()).term_graph
let get_version () : ML _ = (get()).version

(*private*)
let rec is_rolled_back (minor:int) (l:list (int & int)) : bool =
  match l with
  | [] -> false
  | (lo, hi) :: l -> minor <= hi && (minor >= lo || is_rolled_back minor l)

(* private *)
let set_term_graph tg : ML _ =
  set ({get() with term_graph = tg})

(*private*)
let chk_v_t (su:S.uvar) : ML _ = 
    let u, v, rng = su in
    let uvar_to_string u = "?" ^ (PU.puf_unique_id u |> show) in
    let expected = get_version () in
    if v.major = expected.major
    && v.minor <= expected.minor
    && not (is_rolled_back v.minor (get()).rolled_back)
    then u
    else
      let open FStarC.Pprint in
      raise_error rng Fatal_BadUvar [
        text "Internal error: incompatible version for term unification variable"
          ^/^ doc_of_string (uvar_to_string u);
        text "Current version: " ^/^ doc_of_string (version_to_string expected);
        text "Got version: " ^/^ doc_of_string (version_to_string v);
      ]

let fresh decoration (rng:Range.t) : ML _ =
    fail_if_ro ();
    PU.puf_fresh (get_term_graph()) (None, decoration), get_version(), rng
let uvar_id u : ML _  = PU.puf_id (get_term_graph()) (chk_v_t u)
let uvar_unique_id u : ML _ = PU.puf_unique_id (chk_v_t u)

let find_core u : ML _ = PU.puf_find (get_term_graph()) (chk_v_t u)
let find u : ML _     = fst (find_core u)
let find_decoration u : ML _ = snd (find_core u)
let change u t : ML _ = let _, dec = find_core u in set_term_graph (PU.puf_change (get_term_graph()) (chk_v_t u) (Some t, dec))
let change_decoration u d : ML _ =  let t, _ = find_core u in set_term_graph (PU.puf_change (get_term_graph()) (chk_v_t u) (t, d))
let equiv u v : ML _  = PU.puf_equivalent (get_term_graph()) (chk_v_t u) (chk_v_t v)
let union  u v : ML _ = set_term_graph (PU.puf_union (get_term_graph()) (chk_v_t u) (chk_v_t v))

////////////////////////////////////////////////////////////////////////////////
//Interface for universe unification
////////////////////////////////////////////////////////////////////////////////

(*private*)
let get_univ_graph () : ML _ = (get()).univ_graph

(*private*)
let chk_v_u x : ML _ =
    let (u, v, rng) = x in
    let uvar_to_string u = "?" ^ (PU.puf_unique_id u |> show) in
    let expected = get_version () in
    if v.major = expected.major
    && v.minor <= expected.minor
    && not (is_rolled_back v.minor (get()).rolled_back)
    then u
    else
      let open FStarC.Pprint in
      raise_error (rng <: Range.t) Fatal_BadUvar [
        text "Internal error: incompatible version for universe unification variable"
          ^/^ doc_of_string (uvar_to_string u);
        text "Current version: " ^/^ doc_of_string (version_to_string expected);
        text "Got version: " ^/^ doc_of_string (version_to_string v);
      ]

(*private*)
let set_univ_graph (ug:ugraph) : ML _ =
  set ({get() with univ_graph = ug})

let univ_fresh (rng:Range.t) : ML _ =
    fail_if_ro ();
    PU.puf_fresh (get_univ_graph()) None, get_version(), rng
let univ_uvar_id u : ML _  = PU.puf_id (get_univ_graph()) (chk_v_u u)

let univ_find u : ML _     = PU.puf_find (get_univ_graph()) (chk_v_u u)
let univ_change u t : ML _ = set_univ_graph (PU.puf_change (get_univ_graph()) (chk_v_u u) (Some t))
let univ_equiv  u v : ML _ = PU.puf_equivalent (get_univ_graph()) (chk_v_u u) (chk_v_u v)
let univ_union  u v : ML _ = set_univ_graph (PU.puf_union (get_univ_graph()) (chk_v_u u) (chk_v_u v))
