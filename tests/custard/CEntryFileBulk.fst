module CEntryFileBulk
module I32 = FStar.Int32

(* CEntryFileBulk.entrypoints names [id], which is polymorphic and so cannot
   be a C root, alongside [twice], which can.  An entrypoints file serves
   every backend building a program (the compiler's is read by both OCaml and
   Cherry), so the C backend skips [id] quietly rather than rejecting the
   file; CEntryFileExplicit is the same name given with --custard_entry. *)

let id (#a:Type) (x:a) : a = x

let twice (x:I32.t{-1000 <= I32.v x /\ I32.v x <= 1000}) : I32.t = I32.(x +^ x)

let main () : I32.t = I32.(twice (id 2l) -^ 4l)
