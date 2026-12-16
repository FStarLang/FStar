// Koka port of BenchNQueens.fst.

fun safe(queen : int, diag : int, xs : list<int>) : bool
  match xs
    Nil -> True
    Cons(q, qs) -> queen != q && queen != q + diag && queen != q - diag && safe(queen, diag + 1, qs)

fun append-safe(queen : int, xs : list<int>, xss : list<list<int>>) : div list<list<int>>
  if queen <= 0 then xss
  elif safe(queen, 1, xs) then append-safe(queen - 1, xs, Cons(Cons(queen, xs), xss))
  else append-safe(queen - 1, xs, xss)

fun extend(queen : int, acc : list<list<int>>, xss : list<list<int>>) : div list<list<int>>
  match xss
    Nil -> acc
    Cons(xs, rest) -> extend(queen, append-safe(queen, xs, acc), rest)

fun find-solutions(n : int, queen : int) : div list<list<int>>
  if queen <= 0 then [[]] else extend(n, [], find-solutions(n, queen - 1))

fun len(l : list<a>, acc : int) : int
  match l
    Nil -> acc
    Cons(_, t) -> len(t, acc + 1)

extern exit-failure() : io ()
  c inline "exit(1)"

fun main() : io ()
  if len(find-solutions(13, 13), 0) == 73712 then () else exit-failure()
