// Koka port of BenchParse.fst.
import std/num/int32

type tok
  Num(n : int32)
  Plus
  Times
  LParen
  RParen

fun lcg(s : int32) : int32
  s * 1664525.int32 + 1013904223.int32

fun gen(d : int, s0 : int32, rest : list<tok>) : div (list<tok>, int32)
  val s = lcg(s0)
  val r = and(shr(s, 16), 7.int32)
  if d == 0 || r < 2.int32 then (Cons(Num(or(and(shr(s, 20), 1023.int32), 1.int32)), rest), s)
  elif r == 2.int32 then
    val (ts, s1) = gen(d - 1, s, Cons(RParen, rest))
    (Cons(LParen, ts), s1)
  else
    val op = if r < 6.int32 then Plus else Times
    val (ts, s1) = gen(d - 1, s, rest)
    gen(d - 1, s1, Cons(op, ts))

fun gen-sum(k : int, d : int, s0 : int32, rest : list<tok>) : div list<tok>
  val (ts, s) = gen(d, s0, rest)
  if k == 0 then ts else gen-sum(k - 1, d, s, Cons(Plus, ts))

fun expr(ts : list<tok>) : div maybe<(int32, list<tok>)>
  match term(ts)
    Just((v, ts1)) -> expr-rest(v, ts1)
    Nothing -> Nothing

fun expr-rest(acc : int32, ts : list<tok>) : div maybe<(int32, list<tok>)>
  match ts
    Cons(Plus, ts1) ->
      match term(ts1)
        Just((v, ts2)) -> expr-rest(acc + v, ts2)
        Nothing -> Nothing
    _ -> Just((acc, ts))

fun term(ts : list<tok>) : div maybe<(int32, list<tok>)>
  match factor(ts)
    Just((v, ts1)) -> term-rest(v, ts1)
    Nothing -> Nothing

fun term-rest(acc : int32, ts : list<tok>) : div maybe<(int32, list<tok>)>
  match ts
    Cons(Times, ts1) ->
      match factor(ts1)
        Just((v, ts2)) -> term-rest(acc * v, ts2)
        Nothing -> Nothing
    _ -> Just((acc, ts))

fun factor(ts : list<tok>) : div maybe<(int32, list<tok>)>
  match ts
    Cons(Num(n), ts1) -> Just((n, ts1))
    Cons(LParen, ts1) ->
      match expr(ts1)
        Just((v, Cons(RParen, ts2))) -> Just((v, ts2))
        _ -> Nothing
    _ -> Nothing

fun parse(ts : list<tok>) : div int32
  match expr(ts)
    Just((v, Nil)) -> v
    _ -> 0.int32

fun rounds(r : int, ts : list<tok>, acc : int32) : div int32
  if r == 0 then acc else rounds(r - 1, ts, acc * 31.int32 + parse(ts))

extern exit-failure() : io ()
  c inline "exit(1)"

fun main() : io ()
  val ts = gen-sum(100000, 8, 1.int32, [])
  if rounds(20, ts, 0.int32) == 1766274240.int32 then ()
  else exit-failure()
