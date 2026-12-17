(* OCaml port of BenchStrings.fst. *)

let rec fmt i acc =
  if i <= 0 then acc else
  let s = string_of_int i ^ ":" ^ string_of_int (i * i) ^ ";" in
  fmt (i - 1) (acc + String.length s)

let rec join l acc = match l with [] -> acc | x :: t -> join t (acc ^ x ^ ",")

let rec words i acc = if i <= 0 then acc else words (i - 1) (string_of_int i :: acc)

let rec repeat k ws acc =
  if k <= 0 then acc else repeat (k - 1) ws (acc + String.length (join ws ""))

let () =
  let a = fmt 300000 0 in
  let b = repeat 50 (words 5000 []) 0 in
  if not (a = 5442656 && b = 1194650) then exit 1
