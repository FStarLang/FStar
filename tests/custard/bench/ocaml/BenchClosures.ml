(* OCaml port of BenchClosures.fst. *)

let rec map f l = match l with [] -> [] | x :: t -> f x :: map f t

let rec filter f l = match l with [] -> [] | x :: t -> if f x then x :: filter f t else filter f t

let rec foldl f acc l = match l with [] -> acc | x :: t -> foldl f (f acc x) t

let rec range n acc = if n <= 0 then acc else range (n - 1) (n :: acc)

let compose f g x = f (g x)

let rec go j l acc =
  if j <= 0 then acc else
  let k = j mod 7 + 2 in
  let f = compose (fun x -> x + j) (fun x -> x * k) in
  let s = foldl (fun a x -> a + x) 0 (map f (filter (fun x -> x mod k = 0) l)) in
  go (j - 1) l (acc + s)

let () = if go 20000 (range 1000 []) 0 <> 59051879544 then exit 1
