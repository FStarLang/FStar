// Koka port of BenchRBMap.fst.

type color
  Red
  Black

type rbt
  Leaf
  Node(c : color, l : rbt, k : int, v : bool, r : rbt)

fun balance-l(l : rbt, k : int, v : bool, r : rbt) : rbt
  match l
    Node(Red, Node(Red, a, xk, xv, b), yk, yv, c) ->
      Node(Red, Node(Black, a, xk, xv, b), yk, yv, Node(Black, c, k, v, r))
    Node(Red, a, xk, xv, Node(Red, b, yk, yv, c)) ->
      Node(Red, Node(Black, a, xk, xv, b), yk, yv, Node(Black, c, k, v, r))
    _ -> Node(Black, l, k, v, r)

fun balance-r(l : rbt, k : int, v : bool, r : rbt) : rbt
  match r
    Node(Red, Node(Red, b, yk, yv, c), zk, zv, d) ->
      Node(Red, Node(Black, l, k, v, b), yk, yv, Node(Black, c, zk, zv, d))
    Node(Red, b, yk, yv, Node(Red, c, zk, zv, d)) ->
      Node(Red, Node(Black, l, k, v, b), yk, yv, Node(Black, c, zk, zv, d))
    _ -> Node(Black, l, k, v, r)

fun ins(t : rbt, k : int, v : bool) : rbt
  match t
    Leaf -> Node(Red, Leaf, k, v, Leaf)
    Node(Red, a, kx, vx, b) ->
      if k < kx then Node(Red, ins(a, k, v), kx, vx, b)
      elif k == kx then Node(Red, a, k, v, b)
      else Node(Red, a, kx, vx, ins(b, k, v))
    Node(Black, a, kx, vx, b) ->
      if k < kx then balance-l(ins(a, k, v), kx, vx, b)
      elif k == kx then Node(Black, a, k, v, b)
      else balance-r(a, kx, vx, ins(b, k, v))

fun insert(t : rbt, k : int, v : bool) : rbt
  match ins(t, k, v)
    Node(Red, a, k1, v1, b) -> Node(Black, a, k1, v1, b)
    t1 -> t1

fun mk(n : int, t : rbt) : div rbt
  if n == 0 then t else mk(n - 1, insert(t, n - 1, (n - 1) % 10 == 0))

fun fold(t : rbt, acc : int) : int
  match t
    Leaf -> acc
    Node(_, l, _, v, r) -> fold(r, fold(l, if v then acc + 1 else acc))

extern exit-failure() : io ()
  c inline "exit(1)"

fun main() : io ()
  val t = mk(1000000, Leaf)
  if fold(t, 0) == 100000 then () else exit-failure()
