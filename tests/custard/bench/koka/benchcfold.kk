// Koka port of BenchCFold.fst.

type expr
  Var(x : int)
  Val(v : int)
  Add(l : expr, r : expr)
  Mul(l : expr, r : expr)

fun mk-expr(n : int, v : int) : div expr
  if n <= 0 then (if v == 0 then Var(1) else Val(v))
  else Add(mk-expr(n - 1, v + 1), mk-expr(n - 1, if v > 0 then v - 1 else 0))

fun append-add(e0 : expr, e3 : expr) : expr
  match e0
    Add(e1, e2) -> Add(e1, append-add(e2, e3))
    _ -> Add(e0, e3)

fun append-mul(e0 : expr, e3 : expr) : expr
  match e0
    Mul(e1, e2) -> Mul(e1, append-mul(e2, e3))
    _ -> Mul(e0, e3)

fun reassoc(e : expr) : expr
  match e
    Add(e1, e2) -> append-add(reassoc(e1), reassoc(e2))
    Mul(e1, e2) -> append-mul(reassoc(e1), reassoc(e2))
    _ -> e

fun cfold(e : expr) : expr
  match e
    Add(e1, e2) ->
      val f1 = cfold(e1)
      val f2 = cfold(e2)
      match f1
        Val(a) ->
          match f2
            Val(b) -> Val(a + b)
            Add(Val(b), x) -> Add(Val(a + b), x)
            Add(x, Val(b)) -> Add(Val(a + b), x)
            _ -> Add(f1, f2)
        _ -> Add(f1, f2)
    Mul(e1, e2) ->
      val f1 = cfold(e1)
      val f2 = cfold(e2)
      match f1
        Val(a) ->
          match f2
            Val(b) -> Val(a * b)
            Mul(Val(b), x) -> Mul(Val(a * b), x)
            Mul(x, Val(b)) -> Mul(Val(a * b), x)
            _ -> Mul(f1, f2)
        _ -> Mul(f1, f2)
    _ -> e

fun eval(e : expr) : int
  match e
    Var(_) -> 0
    Val(v) -> v
    Add(a, b) -> eval(a) + eval(b)
    Mul(a, b) -> eval(a) * eval(b)

fun go(k : int, acc : int) : div int
  if k <= 0 then acc else
    val e = mk-expr(16, k)
    val v1 = eval(e)
    val v2 = eval(cfold(reassoc(e)))
    go(k - 1, if v1 == v2 then acc + v1 else acc - 1000000000)

extern exit-failure() : io ()
  c inline "exit(1)"

fun main() : io ()
  if go(16, 0) == 9257597 then () else exit-failure()
