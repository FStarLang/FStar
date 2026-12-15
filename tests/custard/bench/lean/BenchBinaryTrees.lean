-- Lean port of BenchBinaryTrees.fst.

inductive Tree where
  | nil
  | node (l r : Tree)
  deriving Nonempty

-- never_extract keeps the compiler from sharing the two calls make (d - 1)
-- (common subexpression elimination), or from hoisting calls with constant
-- arguments into persistent closed terms: every tree is built afresh, as in
-- the F* program, except its leaf .node .nil .nil, a closed term, which
-- Lean makes one persistent constant (BenchBinaryTrees.fst shares it too).
@[never_extract]
partial def make (d : Int) : Tree :=
  if d ≤ 0 then .node .nil .nil else .node (make (d - 1)) (make (d - 1))

def check : Tree → Int
  | .nil => 0
  | .node l r => 1 + check l + check r

partial def pow2 (n : Int) : Int :=
  if n ≤ 0 then 1 else 2 * pow2 (n - 1)

partial def iter (i : Int) (d : Int) (acc : Int) : Int :=
  if i ≤ 0 then acc else iter (i - 1) d (acc + check (make d))

def minDepth : Int := 4
def maxDepth : Int := 20

partial def depths (k : Int) (acc : Int) : Int :=
  if k ≤ 0 then acc else
  let d := minDepth + 2 * (k - 1)
  depths (k - 1) (acc + iter (pow2 (maxDepth - d + minDepth)) d 0)

def main : IO UInt32 := do
  let stretch := check (make (maxDepth + 1))
  let longLived := make maxDepth
  let s := depths ((maxDepth - minDepth) / 2 + 1) 0
  return if stretch = 4194303 && s = 300591792 && check longLived = 2097151 then 0 else 1
