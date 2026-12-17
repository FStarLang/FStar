(* OCaml port of BenchPoints.fst.  UInt32 values are ints, masked after
   each operation that can leave 32 bits. *)

type pt = { x : int; y : int }

let m32 a = a land 0xFFFFFFFF

let mask = 0x7FFFFFFF

let lcg s = m32 (s * 1664525 + 1013904223)

let rec gen n s acc =
  if n = 0 then acc
  else
    let s1 = lcg s in
    let s2 = lcg s1 in
    gen (n - 1) s2 ({ x = s1 lsr 1; y = s2 lsr 1 } :: acc)

let move p = { x = (p.x + p.y) land mask; y = (p.y * 3 + 1) land mask }

let rec step ps = match ps with [] -> [] | p :: t -> move p :: step t

let min32 (a : int) b = if a < b then a else b
let max32 (a : int) b = if a < b then b else a

let rec bbox ps lo hi =
  match ps with
  | [] -> (lo, hi)
  | p :: t ->
    bbox t { x = min32 lo.x p.x; y = min32 lo.y p.y }
           { x = max32 hi.x p.x; y = max32 hi.y p.y }

let classify lo hi p =
  let mx = m32 (lo.x + (m32 (hi.x - lo.x) lsr 1)) in
  let my = m32 (lo.y + (m32 (hi.y - lo.y) lsr 1)) in
  if p.x < mx && p.y < my then Some { x = m32 (p.x - lo.x); y = m32 (p.y - lo.y) } else None

let rec select lo hi ps acc =
  match ps with
  | [] -> acc
  | p :: t ->
    match classify lo hi p with
    | Some q -> select lo hi t (q :: acc)
    | None -> select lo hi t acc

let rec checksum ps acc =
  match ps with
  | [] -> acc
  | p :: t -> checksum t (m32 (acc * 31 + p.x + (p.y lsl 7)))

let rec rounds r ps acc =
  if r = 0 then acc
  else
    let ps = step ps in
    let (lo, hi) = bbox ps { x = mask; y = mask } { x = 0; y = 0 } in
    let sel = select lo hi ps [] in
    rounds (r - 1) ps (checksum sel (acc lxor lo.x lxor m32 (hi.y lsl 16)))

let () = if rounds 20 (gen 1000000 42 []) 0 <> 2098494425 then exit 1
