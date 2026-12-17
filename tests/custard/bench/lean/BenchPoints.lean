-- Lean port of BenchPoints.fst.

structure Pt where
  x : UInt32
  y : UInt32

def mask : UInt32 := 0x7FFFFFFF

def lcg (s : UInt32) : UInt32 := s * 1664525 + 1013904223

@[never_extract]
def gen : Nat → UInt32 → List Pt → List Pt
  | 0, _, acc => acc
  | n + 1, s, acc =>
    let s1 := lcg s
    let s2 := lcg s1
    gen n s2 ({ x := s1 >>> 1, y := s2 >>> 1 } :: acc)

def move (p : Pt) : Pt := { x := (p.x + p.y) &&& mask, y := (p.y * 3 + 1) &&& mask }

def step : List Pt → List Pt
  | [] => []
  | p :: t => move p :: step t

def min32 (a b : UInt32) : UInt32 := if a < b then a else b
def max32 (a b : UInt32) : UInt32 := if a < b then b else a

def bbox : List Pt → Pt → Pt → Pt × Pt
  | [], lo, hi => (lo, hi)
  | p :: t, lo, hi =>
    bbox t { x := min32 lo.x p.x, y := min32 lo.y p.y }
           { x := max32 hi.x p.x, y := max32 hi.y p.y }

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

def checksum : List Pt → UInt32 → UInt32
  | [], acc => acc
  | p :: t, acc => checksum t (acc * (31 : UInt32) + p.x + (p.y <<< (7 : UInt32)))

def rounds : Nat → List Pt → UInt32 → UInt32
  | 0, _, acc => acc
  | r + 1, ps, acc =>
    let ps := step ps
    let (lo, hi) := bbox ps { x := mask, y := mask } { x := 0, y := 0 }
    let sel := select lo hi ps []
    rounds r ps (checksum sel (acc ^^^ lo.x ^^^ (hi.y <<< 16)))

def main : IO UInt32 :=
  return if rounds 20 (gen 1000000 42 []) 0 = 2098494425 then 0 else 1
