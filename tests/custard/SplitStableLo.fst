module SplitStableLo
open FStar.All

(* See SplitStable.fst. *)

(* When clauses are only accepted without verification. *)
#set-options "--admit_smt_queries true"

type t =
  | A of int
  | B of string

(* Guarded matches: a branch whose guard fails falls through to the next, so
   the scrutinee and the results get temporaries. *)
let first (x:t) (n:int) : ML string =
  match x, n with
  | A i, j when i > j -> string_of_int (i - j)
  | A i, 0 -> string_of_int i
  | B s, j when j > 3 -> s ^ string_of_int j
  | B s, _ -> s
  | _ -> "none"

let second (x:t) : ML string =
  match x with
  | A i when i > 10 -> "big"
  | A i -> first (A i) 1
  | B s when s = "b" -> "bee"
  | B s -> s

let third (n:int) : ML string = first (B "c") n

let table : ref (list string) =
  alloc (match string_of_int (FStar.List.Tot.length [1; 2]) with
          | "2" -> ["two"]
          | s -> [s; s])

let names : ref (list string) =
  alloc (match !table with
          | [] -> []
          | x :: _ -> [x ^ "!"])
