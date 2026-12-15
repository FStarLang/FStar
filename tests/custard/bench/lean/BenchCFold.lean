-- Lean port of BenchCFold.fst.

inductive Expr where
  | var (n : Int)
  | val (n : Int)
  | add (a b : Expr)
  | mul (a b : Expr)
  deriving Nonempty

open Expr

@[never_extract]
partial def mkExpr (n : Int) (v : Int) : Expr :=
  if n ≤ 0 then (if v = 0 then var 1 else val v)
  else add (mkExpr (n - 1) (v + 1)) (mkExpr (n - 1) (if v > 0 then v - 1 else 0))

def appendAdd : Expr → Expr → Expr
  | add e1 e2, e3 => add e1 (appendAdd e2 e3)
  | e0, e3 => add e0 e3

def appendMul : Expr → Expr → Expr
  | mul e1 e2, e3 => mul e1 (appendMul e2 e3)
  | e0, e3 => mul e0 e3

def reassoc : Expr → Expr
  | add e1 e2 => appendAdd (reassoc e1) (reassoc e2)
  | mul e1 e2 => appendMul (reassoc e1) (reassoc e2)
  | e => e

def cfold : Expr → Expr
  | add e1 e2 =>
    let e1 := cfold e1
    let e2 := cfold e2
    match e1 with
    | val a =>
      match e2 with
      | val b => val (a + b)
      | add (val b) e => add (val (a + b)) e
      | add e (val b) => add (val (a + b)) e
      | _ => add e1 e2
    | _ => add e1 e2
  | mul e1 e2 =>
    let e1 := cfold e1
    let e2 := cfold e2
    match e1 with
    | val a =>
      match e2 with
      | val b => val (a * b)
      | mul (val b) e => mul (val (a * b)) e
      | mul e (val b) => mul (val (a * b)) e
      | _ => mul e1 e2
    | _ => mul e1 e2
  | e => e

def eval : Expr → Int
  | var _ => 0
  | val v => v
  | add a b => eval a + eval b
  | mul a b => eval a * eval b

partial def go (k : Int) (acc : Int) : Int :=
  if k ≤ 0 then acc else
  let e := mkExpr 16 k
  let v1 := eval e
  let v2 := eval (cfold (reassoc e))
  go (k - 1) (if v1 = v2 then acc + v1 else acc - 1000000000)

def main : IO UInt32 :=
  return if go 16 0 = 9257597 then 0 else 1
