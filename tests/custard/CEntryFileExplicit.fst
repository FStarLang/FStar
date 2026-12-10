module CEntryFileExplicit
module I32 = FStar.Int32

(* As CEntryFileBulk, but [id] is also given with --custard_entry, which is
   taken at its word: a polymorphic C root is an error. *)

let id (#a:Type) (x:a) : a = x

let main () : I32.t = id 0l
