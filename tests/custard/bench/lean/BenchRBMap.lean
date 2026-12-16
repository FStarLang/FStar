-- Lean port of BenchRBMap.fst.

inductive Color where
  | red
  | black

inductive Rbt where
  | leaf
  | node (c : Color) (l : Rbt) (k : Int) (v : Bool) (r : Rbt)

open Color Rbt

def balanceL (l : Rbt) (k : Int) (v : Bool) (r : Rbt) : Rbt :=
  match l with
  | node red (node red a xk xv b) yk yv c =>
    node red (node black a xk xv b) yk yv (node black c k v r)
  | node red a xk xv (node red b yk yv c) =>
    node red (node black a xk xv b) yk yv (node black c k v r)
  | _ => node black l k v r

def balanceR (l : Rbt) (k : Int) (v : Bool) (r : Rbt) : Rbt :=
  match r with
  | node red (node red b yk yv c) zk zv d =>
    node red (node black l k v b) yk yv (node black c zk zv d)
  | node red b yk yv (node red c zk zv d) =>
    node red (node black l k v b) yk yv (node black c zk zv d)
  | _ => node black l k v r

def ins (t : Rbt) (k : Int) (v : Bool) : Rbt :=
  match t with
  | leaf => node red leaf k v leaf
  | node red a kx vx b =>
    if k < kx then node red (ins a k v) kx vx b
    else if k = kx then node red a k v b
    else node red a kx vx (ins b k v)
  | node black a kx vx b =>
    if k < kx then balanceL (ins a k v) kx vx b
    else if k = kx then node black a k v b
    else balanceR a kx vx (ins b k v)

def insert (t : Rbt) (k : Int) (v : Bool) : Rbt :=
  match ins t k v with
  | node red a k v b => node black a k v b
  | t => t

@[never_extract]
partial def mk (n : Int) (t : Rbt) : Rbt :=
  if n = 0 then t else mk (n - 1) (insert t (n - 1) ((n - 1) % 10 = 0))

def fold : Rbt → Int → Int
  | leaf, acc => acc
  | node _ l _ v r, acc => fold r (fold l (if v then acc + 1 else acc))

def main : IO UInt32 := do
  let t := mk 1000000 leaf
  return if fold t 0 = 100000 then 0 else 1
