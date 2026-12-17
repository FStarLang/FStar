module BenchParse
(* A recursive-descent parser and evaluator over a token list: expressions
   with +, * and parentheses, wrapping 32-bit arithmetic.  Every step returns
   an option of a pair (value, rest of the input) and the parser walks the
   list without changing it.  Cherry returns the option and the pair by value
   and keeps the tokens' 32-bit payloads unboxed in the list cells, so parsing
   allocates nothing; Lean and Koka allocate the option and pair at each step. *)
module U32 = FStar.UInt32
open FStar.UInt32

type tok =
  | Num of U32.t
  | Plus
  | Times
  | LParen
  | RParen

let lcg (s: U32.t) : U32.t = s *%^ 1664525ul +%^ 1013904223ul

(* Prepend the tokens of a random expression of depth at most d to rest. *)
let rec gen (d: nat) (s: U32.t) (rest: list tok) : Tot (list tok & U32.t) (decreases d) =
  let s = lcg s in
  let r = (s >>^ 16ul) &^ 7ul in
  if d = 0 || r < 2ul then (Num (((s >>^ 20ul) &^ 1023ul) |^ 1ul) :: rest, s)
  else if r = 2ul then
    let (ts, s) = gen (d - 1) s (RParen :: rest) in
    (LParen :: ts, s)
  else
    let op = if r < 6ul then Plus else Times in
    let (ts, s) = gen (d - 1) s rest in
    gen (d - 1) s (op :: ts)

(* k expressions joined by Plus. *)
let rec gen_sum (k: nat) (d: nat) (s: U32.t) (rest: list tok) : Tot (list tok) (decreases k) =
  if k = 0 then fst (gen d s rest)
  else let (ts, s) = gen d s rest in gen_sum (k - 1) d s (Plus :: ts)

let rec expr (ts: list tok) : Dv (option (U32.t & list tok)) =
  match term ts with
  | Some (v, ts) -> expr_rest v ts
  | None -> None

and expr_rest (acc: U32.t) (ts: list tok) : Dv (option (U32.t & list tok)) =
  match ts with
  | Plus :: ts ->
    (match term ts with
     | Some (v, ts) -> expr_rest (acc +%^ v) ts
     | None -> None)
  | _ -> Some (acc, ts)

and term (ts: list tok) : Dv (option (U32.t & list tok)) =
  match factor ts with
  | Some (v, ts) -> term_rest v ts
  | None -> None

and term_rest (acc: U32.t) (ts: list tok) : Dv (option (U32.t & list tok)) =
  match ts with
  | Times :: ts ->
    (match factor ts with
     | Some (v, ts) -> term_rest (acc *%^ v) ts
     | None -> None)
  | _ -> Some (acc, ts)

and factor (ts: list tok) : Dv (option (U32.t & list tok)) =
  match ts with
  | Num n :: ts -> Some (n, ts)
  | LParen :: ts ->
    (match expr ts with
     | Some (v, RParen :: ts) -> Some (v, ts)
     | _ -> None)
  | _ -> None

let parse (ts: list tok) : Dv U32.t =
  match expr ts with
  | Some (v, []) -> v
  | _ -> 0ul

let rec rounds (r: nat) (ts: list tok) (acc: U32.t) : Dv U32.t =
  if r = 0 then acc else rounds (r - 1) ts ((acc *%^ 31ul) +%^ parse ts)

let main () : Dv U32.t =
  let ts = gen_sum 100000 8 1ul [] in
  if rounds 20 ts 0ul = 1766274240ul then 0ul else 1ul
