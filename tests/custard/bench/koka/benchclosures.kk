// Koka port of BenchClosures.fst.  Koka does not curry, so compose returns
// the closure that F*'s partial application builds.

fun map(f : int -> int, l : list<int>) : list<int>
  match l
    Nil -> Nil
    Cons(x, t) -> Cons(f(x), map(f, t))

fun filter(f : int -> bool, l : list<int>) : list<int>
  match l
    Nil -> Nil
    Cons(x, t) -> if f(x) then Cons(x, filter(f, t)) else filter(f, t)

fun foldl(f : (int, int) -> int, acc : int, l : list<int>) : int
  match l
    Nil -> acc
    Cons(x, t) -> foldl(f, f(acc, x), t)

fun range(n : int, acc : list<int>) : div list<int>
  if n <= 0 then acc else range(n - 1, Cons(n, acc))

fun compose(f : int -> int, g : int -> int) : (int -> int)
  fn(x) f(g(x))

fun go(j : int, l : list<int>, acc : int) : div int
  if j <= 0 then acc else
    val k = j % 7 + 2
    val f = compose(fn(x) x + j, fn(x) x * k)
    val s = foldl(fn(a : int, x : int) a + x, 0, map(f, filter(fn(x) x % k == 0, l)))
    go(j - 1, l, acc + s)

extern exit-failure() : io ()
  c inline "exit(1)"

fun main() : io ()
  val l = range(1000, Nil)
  if go(20000, l, 0) == 59051879544 then () else exit-failure()
