-- Lean port of BenchClosures.fst.

def map (f : Int → Int) : List Int → List Int
  | [] => []
  | x :: t => f x :: map f t

def filter (f : Int → Bool) : List Int → List Int
  | [] => []
  | x :: t => if f x then x :: filter f t else filter f t

def foldl (f : Int → Int → Int) (acc : Int) : List Int → Int
  | [] => acc
  | x :: t => foldl f (f acc x) t

@[never_extract]
partial def range (n : Int) (acc : List Int) : List Int :=
  if n ≤ 0 then acc else range (n - 1) (n :: acc)

def compose (f g : Int → Int) (x : Int) : Int := f (g x)

partial def go (j : Int) (l : List Int) (acc : Int) : Int :=
  if j ≤ 0 then acc else
  let k := j % 7 + 2
  let f := compose (fun x => x + j) (fun x => x * k)
  let s := foldl (fun a x => a + x) 0 (map f (filter (fun x => x % k == 0) l))
  go (j - 1) l (acc + s)

def main : IO UInt32 := do
  let l := range 1000 []
  return if go 20000 l 0 = 59051879544 then 0 else 1
