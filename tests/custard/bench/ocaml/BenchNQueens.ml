(* OCaml port of BenchNQueens.fst. *)

let rec safe queen diag xs =
  match xs with
  | [] -> true
  | q :: qs -> queen <> q && queen <> q + diag && queen <> q - diag && safe queen (diag + 1) qs

let rec append_safe queen xs xss =
  if queen <= 0 then xss
  else if safe queen 1 xs then append_safe (queen - 1) xs ((queen :: xs) :: xss)
  else append_safe (queen - 1) xs xss

let rec extend queen acc xss =
  match xss with
  | [] -> acc
  | xs :: rest -> extend queen (append_safe queen xs acc) rest

let rec find_solutions n queen =
  if queen <= 0 then [[]] else extend n [] (find_solutions n (queen - 1))

let rec len l acc = match l with [] -> acc | _ :: t -> len t (acc + 1)

let () = if len (find_solutions 13 13) 0 <> 73712 then exit 1
