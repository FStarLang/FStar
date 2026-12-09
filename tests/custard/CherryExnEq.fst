module CherryExnEq
module U32 = FStar.UInt32
open FStar.All

(* [exn] is not an eqtype, but the compiler is checked with --lax, where
   [e = Stop] goes through.  An exception is a pointer to a cell and every
   raise allocates a new one, so C's [==] cannot stand in for OCaml's
   structural [=]: Cherry rejects the test, naming the field leading to it. *)
assume val exn_has_eq : squash (hasEq exn)

exception Stop

type cell = { e: exn; n: int }

let main () : ML U32.t =
  let c = { e = (try raise Stop with x -> x); n = 1 } in
  if c = { e = Stop; n = 1 } then 0ul else 1ul
