(* A run of [()] arms at the end of a match is merged into one wildcard arm;
   a single one keeps its pattern. *)
module UnitTail
open FStar.All
module U32 = FStar.UInt32

type t = | A | B of U32.t | C of bool & U32.t | D
type u = | X | Y

let tail2 (x: t) : ML unit =
  match x with
  | A -> FStar.IO.print_string "A\n"
  | B n -> FStar.IO.print_string "B\n"
  | C (b, n) -> ()
  | D -> ()

let tail1 (x: u) : ML unit =
  match x with
  | X -> FStar.IO.print_string "x\n"
  | Y -> ()

let main () : ML unit =
  tail2 A; tail2 (B 1ul); tail2 (C (true, 2ul)); tail2 D;
  tail1 X; tail1 Y
