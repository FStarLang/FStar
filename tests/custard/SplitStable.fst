module SplitStable
open FStar.All
open FStar.IO
open SplitStableLo

(* cherry.md, "Split output": the C of a module does not depend on the rest of
   the program.  The Makefile extracts this with each of the two mains, and
   SplitStableLo's file must be the same.  [main2] reaches that module's
   functions in the opposite order, and has a guarded match and a global of its
   own. *)

(* When clauses are only accepted without verification. *)
#set-options "--admit_smt_queries true"

let own : ref (list string) =
  alloc (match string_of_int (FStar.List.Tot.length [1; 2; 3]) with
          | "3" -> ["three"]
          | s -> [s])

let pick (x:t) (n:int) : ML string =
  match x, n with
  | A i, j when i = j -> "same"
  | A _, 7 -> "seven"
  | B s, j when j > 1 -> s
  | _ -> "other"

let show (l:list string) : ML unit =
  List.iter (fun s -> print_string (s ^ "\n")) l

let main () : ML unit =
  show [first (A 5) 2; second (B "b"); third 4];
  show !names

let main2 () : ML unit =
  show (pick (A 7) 7 :: !own);
  show [third 4];
  show [second (B "b")];
  show [first (A 5) 2];
  show !names
