module ExnDiscrim
open FStar.All
open FStar.IO

exception Boom of int

let is_failure (e:exn) : bool = Failure? e

(* A type with one constructor: its discriminator is [true]. *)
type box = | Box : int -> box
let is_box (b:box) : bool = Box? b

let show (b:bool) : ML unit =
  print_string (if b then "true\n" else "false\n")

let main () : ML unit =
  show (is_failure (Boom 1));
  show (is_failure (Failure "x"));
  show (is_box (Box 2))
