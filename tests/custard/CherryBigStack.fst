module CherryBigStack
module U32 = FStar.UInt32
open FStar.All

(* With --custard_cherry_stack_mb 1024 (Makefile), the program runs on a
   thread with a 1 GiB stack (cherry_run_main), as an OCaml 5 program's main
   fiber may grow to: recursion that is not a tail
   call, a million frames deep, must not overflow the 8 MiB the test runs
   it under. *)
let rec depth (n: nat) : ML int =
  if n = 0 then 0
  else let d = depth (n - 1) in
       if d % 7 = 3 then d + 2 else d + 1

let main () : ML U32.t =
  if depth 1000000 > 1000000 then 0ul else 1ul
