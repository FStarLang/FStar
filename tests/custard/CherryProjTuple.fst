module CherryProjTuple

(* A field of a component of a borrowed tuple, [(fst p).a], is read without
   copying the component: the match [fst] inlines to is a projection, so
   only the field is counted, not every field of the record. *)

open FStar.All

noeq type r = { a: list int; b: list int; c: list int; d: list int }

let first_a (p:r & int) : ML (list int) = (fst p).a

let main () : ML unit =
  let x = { a = [1; 2]; b = [3]; c = []; d = [4] } in
  let p = (x, 5) in
  let l = first_a p in
  FStar.IO.print_string (string_of_int (List.length l) ^ " " ^
                         string_of_int (List.length (fst p).d) ^ "\n")
