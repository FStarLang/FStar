(* A binding of a projection chain is propagated like a variable, and a
   [unit] binding becomes a statement with [()] for the variable. *)
module LetPath
open FStar.All
module U32 = FStar.UInt32

noeq type r = { f : U32.t -> U32.t; n : U32.t }
noeq type s = { inner : r; tag : bool }

let succ (x: U32.t) : U32.t = if U32.lt x 100ul then U32.add x 1ul else x

let twice (x: s) : U32.t =
  let g = x.inner.f in
  g (g x.inner.n)

let show (us: list unit) (n: U32.t) : ML unit =
  FStar.IO.print_string (if U32.eq n 3ul && Cons? us then "3\n" else "?\n")

let main () : ML unit =
  let u = FStar.IO.print_string "go\n" in
  show [u] (twice { inner = { f = succ; n = 1ul }; tag = true })
