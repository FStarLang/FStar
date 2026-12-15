-- Lean port of BenchPoints.fst.

structure Pt where
  x : UInt64
  y : UInt64

def mask : UInt64 := 0xFFFFFFFF

def lcg (s : UInt64) : UInt64 := s * 6364136223846793005 + 1442695040888963407

@[never_extract]
def gen : Nat → UInt64 → List Pt → List Pt
  | 0, _, acc => acc
  | n + 1, s, acc =>
    let s1 := lcg s
    let s2 := lcg s1
    gen n s2 ({ x := s1 >>> 33, y := s2 >>> 33 } :: acc)

def move (p : Pt) : Pt := { x := (p.x + p.y) &&& mask, y := (p.y * 3 + 1) &&& mask }

def step : List Pt → List Pt
  | [] => []
  | p :: t => move p :: step t

def min64 (a b : UInt64) : UInt64 := if a < b then a else b
def max64 (a b : UInt64) : UInt64 := if a < b then b else a

def bbox : List Pt → Pt → Pt → Pt × Pt
  | [], lo, hi => (lo, hi)
  | p :: t, lo, hi =>
    bbox t { x := min64 lo.x p.x, y := min64 lo.y p.y }
           { x := max64 hi.x p.x, y := max64 hi.y p.y }

def classify (lo hi p : Pt) : Option Pt :=
  let mx := lo.x + ((hi.x - lo.x) >>> 1)
  let my := lo.y + ((hi.y - lo.y) >>> 1)
  if p.x < mx && p.y < my then some { x := p.x - lo.x, y := p.y - lo.y } else none

def select (lo hi : Pt) : List Pt → List Pt → List Pt
  | [], acc => acc
  | p :: t, acc =>
    match classify lo hi p with
    | some q => select lo hi t (q :: acc)
    | none => select lo hi t acc

def checksum : List Pt → UInt64 → UInt64
  | [], acc => acc
  | p :: t, acc => checksum t (acc * (31 : UInt64) + p.x + (p.y <<< (7 : UInt64)))

def rounds : Nat → List Pt → UInt64 → UInt64
  | 0, _, acc => acc
  | r + 1, ps, acc =>
    let ps := step ps
    let (lo, hi) := bbox ps { x := mask, y := mask } { x := 0, y := 0 }
    let sel := select lo hi ps []
    rounds r ps (checksum sel (acc ^^^ lo.x ^^^ (hi.y <<< 32)))

def main : IO UInt32 :=
  return if rounds 20 (gen 1000000 42 []) 0 = 13851038430529359739 then 0 else 1
