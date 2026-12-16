module CherryStackOverflow
module U32 = FStar.UInt32
open FStar.All

(* Recursion that is not a tail call and does not end, on the 1 MiB stack of
   --custard_cherry_stack_mb 1 (Makefile): the overflow must be reported as
   such, with exit status 2, not as a segmentation fault. *)
let rec depth (n: int) : ML int =
  if n < 0 then 0 else
  let d = depth (n + 1) in
  if d % 7 = 3 then d + 2 else d + 1

let main () : ML U32.t =
  if depth 0 > 0 then 0ul else 1ul
