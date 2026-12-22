(* OCaml port of BenchParse.fst.  UInt32 values are ints, masked after each
   operation that can leave 32 bits. *)

type tok =
  | Num of int
  | Plus
  | Times
  | LParen
  | RParen

let m32 a = a land 0xFFFFFFFF

let lcg s = m32 (s * 1664525 + 1013904223)

let rec gen d s rest =
  let s = lcg s in
  let r = (s lsr 16) land 7 in
  if d = 0 || r < 2 then (Num (((s lsr 20) land 1023) lor 1) :: rest, s)
  else if r = 2 then
    let (ts, s) = gen (d - 1) s (RParen :: rest) in
    (LParen :: ts, s)
  else
    let op = if r < 6 then Plus else Times in
    let (ts, s) = gen (d - 1) s rest in
    gen (d - 1) s (op :: ts)

let rec gen_sum k d s rest =
  if k = 0 then fst (gen d s rest)
  else let (ts, s) = gen d s rest in gen_sum (k - 1) d s (Plus :: ts)

let rec expr ts =
  match term ts with
  | Some (v, ts) -> expr_rest v ts
  | None -> None

and expr_rest acc ts =
  match ts with
  | Plus :: ts ->
    (match term ts with
     | Some (v, ts) -> expr_rest (m32 (acc + v)) ts
     | None -> None)
  | _ -> Some (acc, ts)

and term ts =
  match factor ts with
  | Some (v, ts) -> term_rest v ts
  | None -> None

and term_rest acc ts =
  match ts with
  | Times :: ts ->
    (match factor ts with
     | Some (v, ts) -> term_rest (m32 (acc * v)) ts
     | None -> None)
  | _ -> Some (acc, ts)

and factor ts =
  match ts with
  | Num n :: ts -> Some (n, ts)
  | LParen :: ts ->
    (match expr ts with
     | Some (v, RParen :: ts) -> Some (v, ts)
     | _ -> None)
  | _ -> None

let parse ts =
  match expr ts with
  | Some (v, []) -> v
  | _ -> 0

let rec rounds r ts acc = if r = 0 then acc else rounds (r - 1) ts (m32 (acc * 31 + parse ts))

let () =
  let ts = gen_sum 100000 8 1 [] in
  if rounds 20 ts 0 <> 1766274240 then exit 1
