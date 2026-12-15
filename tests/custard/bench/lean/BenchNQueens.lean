-- Lean port of BenchNQueens.fst.

def safe (queen : Int) (diag : Int) : List Int → Bool
  | [] => true
  | q :: qs => queen != q && queen != q + diag && queen != q - diag && safe queen (diag + 1) qs

partial def appendSafe (queen : Int) (xs : List Int) (xss : List (List Int)) : List (List Int) :=
  if queen ≤ 0 then xss
  else if safe queen 1 xs then appendSafe (queen - 1) xs ((queen :: xs) :: xss)
  else appendSafe (queen - 1) xs xss

def extend (queen : Int) (acc : List (List Int)) : List (List Int) → List (List Int)
  | [] => acc
  | xs :: rest => extend queen (appendSafe queen xs acc) rest

@[never_extract]
partial def findSolutions (n : Int) (queen : Int) : List (List Int) :=
  if queen ≤ 0 then [[]] else extend n [] (findSolutions n (queen - 1))

def len {α : Type} : List α → Int → Int
  | [], acc => acc
  | _ :: t, acc => len t (acc + 1)

def main : IO UInt32 :=
  return if len (findSolutions 13 13) 0 = 73712 then 0 else 1
