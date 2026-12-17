module BenchPoints
(* Monomorphized, unboxed data: a list of records of two 32-bit machine integers,
   moved in place, folded into a bounding box returned as a pair of
   records, and mapped through a function returning an option.  Cherry
   stores each record inline in its list cell and passes records, pairs
   and options by value; boxed representations allocate one cell per
   record, pair and Some. *)
module U32 = FStar.UInt32
open FStar.UInt32

type pt = { x: U32.t; y: U32.t }

let mask : U32.t = 0x7FFFFFFFul

let lcg (s: U32.t) : U32.t = s *%^ 1664525ul +%^ 1013904223ul

let rec gen (n: nat) (s: U32.t) (acc: list pt) : Tot (list pt) (decreases n) =
  if n = 0 then acc
  else
    let s1 = lcg s in
    let s2 = lcg s1 in
    gen (n - 1) s2 ({ x = s1 >>^ 1ul; y = s2 >>^ 1ul } :: acc)

let move (p: pt) : pt = { x = (p.x +%^ p.y) &^ mask; y = (p.y *%^ 3ul +%^ 1ul) &^ mask }

let rec step (ps: list pt) : list pt =
  match ps with
  | [] -> []
  | p :: t -> move p :: step t

let min32 (a b: U32.t) : U32.t = if a < b then a else b
let max32 (a b: U32.t) : U32.t = if a < b then b else a

let rec bbox (ps: list pt) (lo hi: pt) : pt & pt =
  match ps with
  | [] -> (lo, hi)
  | p :: t ->
    bbox t ({ x = min32 lo.x p.x; y = min32 lo.y p.y })
           ({ x = max32 hi.x p.x; y = max32 hi.y p.y })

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

let rec checksum (ps: list pt) (acc: U32.t) : U32.t =
  match ps with
  | [] -> acc
  | p :: t -> checksum t ((acc *%^ 31ul) +%^ p.x +%^ (p.y <<^ 7ul))

let rec rounds (r: nat) (ps: list pt) (acc: U32.t) : Tot U32.t (decreases r) =
  if r = 0 then acc
  else
    let ps = step ps in
    let (lo, hi) = bbox ps ({ x = mask; y = mask }) ({ x = 0ul; y = 0ul }) in
    let sel = select lo hi ps [] in
    rounds (r - 1) ps (checksum sel (acc ^^ lo.x ^^ (hi.y <<^ 16ul)))

let main () : U32.t =
  if rounds 20 (gen 1000000 42ul []) 0ul = 2098494425ul then 0ul else 1ul
