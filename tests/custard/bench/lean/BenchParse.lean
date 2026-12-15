-- Lean port of BenchParse.fst.

inductive Tok where
  | num (n : UInt64)
  | plus
  | times
  | lparen
  | rparen

def lcg (s : UInt64) : UInt64 := s * 6364136223846793005 + 1442695040888963407

def gen : Nat → UInt64 → List Tok → List Tok × UInt64
  | d, s, rest =>
    let s := lcg s
    let r := (s >>> 33) &&& 7
    match d with
    | 0 => (Tok.num (((s >>> 40) &&& 1023) ||| 1) :: rest, s)
    | d + 1 =>
      if r < 2 then (Tok.num (((s >>> 40) &&& 1023) ||| 1) :: rest, s)
      else if r == 2 then
        let (ts, s) := gen d s (Tok.rparen :: rest)
        (Tok.lparen :: ts, s)
      else
        let op := if r < 6 then Tok.plus else Tok.times
        let (ts, s) := gen d s rest
        gen d s (op :: ts)

def genSum : Nat → Nat → UInt64 → List Tok → List Tok
  | k, d, s, rest =>
    let (ts, s) := gen d s rest
    match k with
    | 0 => ts
    | k + 1 => genSum k d s (Tok.plus :: ts)

mutual
partial def expr (ts : List Tok) : Option (UInt64 × List Tok) :=
  match term ts with
  | some (v, ts) => exprRest v ts
  | none => none

partial def exprRest (acc : UInt64) (ts : List Tok) : Option (UInt64 × List Tok) :=
  match ts with
  | Tok.plus :: ts =>
    match term ts with
    | some (v, ts) => exprRest (acc + v) ts
    | none => none
  | _ => some (acc, ts)

partial def term (ts : List Tok) : Option (UInt64 × List Tok) :=
  match factor ts with
  | some (v, ts) => termRest v ts
  | none => none

partial def termRest (acc : UInt64) (ts : List Tok) : Option (UInt64 × List Tok) :=
  match ts with
  | Tok.times :: ts =>
    match factor ts with
    | some (v, ts) => termRest (acc * v) ts
    | none => none
  | _ => some (acc, ts)

partial def factor (ts : List Tok) : Option (UInt64 × List Tok) :=
  match ts with
  | Tok.num n :: ts => some (n, ts)
  | Tok.lparen :: ts =>
    match expr ts with
    | some (v, Tok.rparen :: ts) => some (v, ts)
    | _ => none
  | _ => none
end

def parse (ts : List Tok) : UInt64 :=
  match expr ts with
  | some (v, []) => v
  | _ => 0

def rounds : Nat → List Tok → UInt64 → UInt64
  | 0, _, acc => acc
  | r + 1, ts, acc => rounds r ts (acc * 31 + parse ts)

def main : IO UInt32 :=
  let ts := genSum 100000 8 1 []
  return if rounds 20 ts 0 = 8625421924877196736 then 0 else 1
