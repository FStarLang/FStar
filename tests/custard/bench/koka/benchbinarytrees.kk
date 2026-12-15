// Koka port of BenchBinaryTrees.fst.

type tree
  Nil
  Node(l : tree, r : tree)

// One leaf, shared by every tree, as in BenchBinaryTrees.fst.
val leaf = Node(Nil, Nil)

fun make(d : int) : div tree
  if d <= 0 then leaf else Node(make(d - 1), make(d - 1))

fun check(t : tree) : int
  match t
    Nil -> 0
    Node(l, r) -> 1 + check(l) + check(r)

fun pow2(n : int) : div int
  if n <= 0 then 1 else 2 * pow2(n - 1)

fun iter(i : int, d : int, acc : int) : div int
  if i <= 0 then acc else iter(i - 1, d, acc + check(make(d)))

val min-depth = 4
val max-depth = 20

fun depths(k : int, acc : int) : div int
  if k <= 0 then acc else
    val d = min-depth + 2 * (k - 1)
    depths(k - 1, acc + iter(pow2(max-depth - d + min-depth), d, 0))

extern exit-failure() : io ()
  c inline "exit(1)"

fun main() : io ()
  val stretch = check(make(max-depth + 1))
  val long-lived = make(max-depth)
  val s = depths((max-depth - min-depth) / 2 + 1, 0)
  if stretch == 4194303 && s == 300591792 && check(long-lived) == 2097151 then () else exit-failure()
