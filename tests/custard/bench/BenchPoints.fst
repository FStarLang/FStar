module BenchPoints
(* Monomorphized, unboxed data: a list of records of two machine integers,
   moved in place, folded into a bounding box returned as a pair of
   records, and mapped through a function returning an option.  Cherry
   stores each record inline in its list cell and passes records, pairs
   and options by value; boxed representations allocate one cell per
   record, pair and Some. *)
module U32 = FStar.UInt32
module U64 = FStar.UInt64
open FStar.UInt64

type pt = { x: U64.t; y: U64.t }

let mask : U64.t = 0xFFFFFFFFUL

let lcg (s: U64.t) : U64.t = s *%^ 6364136223846793005UL +%^ 1442695040888963407UL

let rec gen (n: nat) (s: U64.t) (acc: list pt) : Tot (list pt) (decreases n) =
  if n = 0 then acc
  else
    let s1 = lcg s in
    let s2 = lcg s1 in
    gen (n - 1) s2 ({ x = s1 >>^ 33ul; y = s2 >>^ 33ul } :: acc)

let move (p: pt) : pt = { x = (p.x +%^ p.y) &^ mask; y = (p.y *%^ 3UL +%^ 1UL) &^ mask }

let rec step (ps: list pt) : list pt =
  match ps with
  | [] -> []
  | p :: t -> move p :: step t

let min64 (a b: U64.t) : U64.t = if a < b then a else b
let max64 (a b: U64.t) : U64.t = if a < b then b else a

let rec bbox (ps: list pt) (lo hi: pt) : pt & pt =
  match ps with
  | [] -> (lo, hi)
  | p :: t ->
    bbox t ({ x = min64 lo.x p.x; y = min64 lo.y p.y })
           ({ x = max64 hi.x p.x; y = max64 hi.y p.y })

(* The points in the lower-left quarter of the box, relative to its corner. *)
let classify (lo hi p: pt) : option pt =
  let mx = lo.x +%^ ((hi.x -%^ lo.x) >>^ 1ul) in
  let my = lo.y +%^ ((hi.y -%^ lo.y) >>^ 1ul) in
  if p.x < mx && p.y < my then Some ({ x = p.x -%^ lo.x; y = p.y -%^ lo.y }) else None

let rec select (lo hi: pt) (ps: list pt) (acc: list pt) : list pt =
  match ps with
  | [] -> acc
  | p :: t ->
    match classify lo hi p with
    | Some q -> select lo hi t (q :: acc)
    | None -> select lo hi t acc

let rec checksum (ps: list pt) (acc: U64.t) : U64.t =
  match ps with
  | [] -> acc
  | p :: t -> checksum t ((acc *%^ 31UL) +%^ p.x +%^ (p.y <<^ 7ul))

let rec rounds (r: nat) (ps: list pt) (acc: U64.t) : Tot U64.t (decreases r) =
  if r = 0 then acc
  else
    let ps = step ps in
    let (lo, hi) = bbox ps ({ x = mask; y = mask }) ({ x = 0UL; y = 0UL }) in
    let sel = select lo hi ps [] in
    rounds (r - 1) ps (checksum sel (acc ^^ lo.x ^^ (hi.y <<^ 32ul)))

let main () : U32.t =
  if rounds 20 (gen 1000000 42UL []) 0UL = 13851038430529359739UL then 0ul else 1ul
