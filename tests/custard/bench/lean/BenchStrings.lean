-- Lean port of BenchStrings.fst.  F*'s ^ associates to the right, as in
-- OCaml, and Lean's ++ to the left, hence the parentheses.  String.length
-- is constant-time: Lean's strings store their length in characters.

@[never_extract]
partial def fmt (i : Int) (acc : Int) : Int :=
  if i ≤ 0 then acc else
  let s := toString i ++ (":" ++ (toString (i * i) ++ ";"))
  fmt (i - 1) (acc + s.length)

def join : List String → String → String
  | [], acc => acc
  | x :: t, acc => join t (acc ++ (x ++ ","))

@[never_extract]
partial def words (i : Int) (acc : List String) : List String :=
  if i ≤ 0 then acc else words (i - 1) (toString i :: acc)

partial def repeatJoin (k : Int) (ws : List String) (acc : Int) : Int :=
  if k ≤ 0 then acc else repeatJoin (k - 1) ws (acc + (join ws "").length)

def main : IO UInt32 := do
  let a := fmt 300000 0
  let b := repeatJoin 50 (words 5000 []) 0
  return if a = 5442656 && b = 1194650 then 0 else 1
