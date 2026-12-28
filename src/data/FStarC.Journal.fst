module FStarC.Journal

(* An undo log for mutable tables that are rolled back in LIFO order.

   The environments used to be snapshotted by copying all of their hash
   tables, which costs the size of the whole environment on every snapshot:
   checking a file with many inductive types (each of which is checked under a
   snapshot) was quadratic. Instead, the tables are shared, and while a
   snapshot is live every write to them records how to undo it.

   [mark] opens a scope and returns its position in the log; [undo_to] closes
   it and reverts every write made since; [commit_to] closes it and keeps the
   writes (they remain in the log while an enclosing scope is still open, so
   that rolling that one back reverts them too). Scopes must be closed in LIFO
   order. Outside of any scope nothing is logged.

   The journaled operations below must be used for every write to a journaled
   table. *)

open FStarC.Effect
open FStarC.Class.Deq
open FStarC.Class.Hashable

noeq type t = {
  log    : ref (list (unit -> ML unit));
  len    : ref int;
  scopes : ref int;
}

let create () : ML t = { log = mk_ref []; len = mk_ref 0; scopes = mk_ref 0 }

let active (j:t) : ML bool = !j.scopes > 0

let record (j:t) (undo:unit -> ML unit) : ML unit =
  j.log := undo :: !j.log;
  j.len := !j.len + 1

let mark (j:t) : ML int =
  j.scopes := !j.scopes + 1;
  !j.len

let close (j:t) : ML unit =
  if !j.scopes <= 0 then failwith "Journal: too many pops";
  j.scopes := !j.scopes - 1;
  if !j.scopes = 0 then (j.log := []; j.len := 0)

let undo_to (j:t) (m:int) : ML unit =
  let rec go () : ML unit =
    if !j.len > m then
      match !j.log with
      | undo :: rest ->
        j.log := rest;
        j.len := !j.len - 1;
        undo ();
        go ()
      | [] -> failwith "Journal: log shorter than mark"
  in
  go ();
  close j

let commit_to (j:t) (m:int) : ML unit =
  if !j.len < m then failwith "Journal: log shorter than mark";
  close j

(* Journaled hash table writes. [inline_for_extraction], like the HashTable
   operations themselves, so each use names the key's dictionaries. *)

inline_for_extraction
let add (j:t) (#k:Type0) {| deq k |} {| hashable k |} (#v:Type0)
  (m:HashTable.t k v) (key:k) (value:v) : ML unit =
  if active j then (
    let old = HashTable.try_find m key in
    record j (fun () ->
      match old with
      | Some o -> HashTable.add m key o
      | None -> HashTable.remove m key)
  );
  HashTable.add m key value

inline_for_extraction
let remove (j:t) (#k:Type0) {| deq k |} {| hashable k |} (#v:Type0)
  (m:HashTable.t k v) (key:k) : ML unit =
  if active j then (
    match HashTable.try_find m key with
    | Some o -> record j (fun () -> HashTable.add m key o)
    | None -> ()
  );
  HashTable.remove m key

inline_for_extraction
let clear (j:t) (#k:Type0) {| deq k |} {| hashable k |} (#v:Type0)
  (m:HashTable.t k v) : ML unit =
  if active j then (
    let entries = HashTable.fold m (fun key value acc -> (key, value) :: acc) [] in
    if Cons? entries then
      record j (fun () -> FStarC.List.iter (fun (key, value) -> HashTable.add m key value) entries)
  );
  HashTable.clear m
