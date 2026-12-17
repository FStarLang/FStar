// Koka port of BenchPoints.fst.  int32 arithmetic wraps; every value
// compared or shifted right is below 2^31, so signed and unsigned agree.
import std/num/int32

value struct pt
  x : int32
  y : int32

val mask31 = 0x7FFFFFFF.int32

fun lcg(s : int32) : int32
  s * 1664525.int32 + 1013904223.int32

fun gen(n : int, s : int32, acc : list<pt>) : div list<pt>
  if n == 0 then acc
  else
    val s1 = lcg(s)
    val s2 = lcg(s1)
    gen(n - 1, s2, Cons(Pt(shr(s1, 1), shr(s2, 1)), acc))

fun move(p : pt) : pt
  Pt(and(p.x + p.y, mask31), and(p.y * 3.int32 + 1.int32, mask31))

fun step(ps : list<pt>) : list<pt>
  match ps
    Nil -> Nil
    Cons(p, t) -> Cons(move(p), step(t))

fun min32(a : int32, b : int32) : int32
  if a < b then a else b

fun max32(a : int32, b : int32) : int32
  if a < b then b else a

fun bbox(ps : list<pt>, lo : pt, hi : pt) : (pt, pt)
  match ps
    Nil -> (lo, hi)
    Cons(p, t) ->
      bbox(t, Pt(min32(lo.x, p.x), min32(lo.y, p.y)), Pt(max32(hi.x, p.x), max32(hi.y, p.y)))

fun classify(lo : pt, hi : pt, p : pt) : maybe<pt>
  val mx = lo.x + shr(hi.x - lo.x, 1)
  val my = lo.y + shr(hi.y - lo.y, 1)
  if p.x < mx && p.y < my then Just(Pt(p.x - lo.x, p.y - lo.y)) else Nothing

fun select(lo : pt, hi : pt, ps : list<pt>, acc : list<pt>) : list<pt>
  match ps
    Nil -> acc
    Cons(p, t) ->
      match classify(lo, hi, p)
        Just(q) -> select(lo, hi, t, Cons(q, acc))
        Nothing -> select(lo, hi, t, acc)

fun checksum(ps : list<pt>, acc : int32) : int32
  match ps
    Nil -> acc
    Cons(p, t) -> checksum(t, acc * 31.int32 + p.x + shl(p.y, 7))

fun rounds(r : int, ps : list<pt>, acc : int32) : div int32
  if r == 0 then acc
  else
    val ps1 = step(ps)
    val (lo, hi) = bbox(ps1, Pt(mask31, mask31), Pt(0.int32, 0.int32))
    val sel = select(lo, hi, ps1, [])
    rounds(r - 1, ps1, checksum(sel, xor(xor(acc, lo.x), shl(hi.y, 16))))

extern exit-failure() : io ()
  c inline "exit(1)"

fun main() : io ()
  if rounds(20, gen(1000000, 42.int32, []), 0.int32) == 2098494425.int32 then ()
  else exit-failure()
