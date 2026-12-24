module SpecHome
open FStar.All
open FStar.IO
open SpecHomeLo

(* cherry.md, "Split output": a specialization that one module uses is in that
   module's file, and one that several use is in the file of what it
   specializes. *)

let triple (x:int) : int = x + x + x

let main () : ML unit =
  print_string (string_of_int (SpecHomeMid.mid 3 1) ^ "\n");
  print_string (string_of_int (iter triple 2 1) ^ "\n");
  print_string (string_of_int (iter shared 2 1) ^ "\n")
