// Koka port of BenchPoints.fst.  int64 arithmetic wraps; every value
// compared or shifted right is below 2^63, so signed and unsigned agree.
import std/num/int64

value struct pt
  x : int64
  y : int64

val low32 = 0xFFFFFFFF.int64

fun lcg(s : int64) : int64
  s * 6364136223846793005.int64 + 1442695040888963407.int64

fun gen(n : int, s : int64, acc : list<pt>) : div list<pt>
  if n == 0 then acc
  else
    val s1 = lcg(s)
    val s2 = lcg(s1)
    gen(n - 1, s2, Cons(Pt(shr(s1, 33), shr(s2, 33)), acc))

fun move(p : pt) : pt
  Pt(and(p.x + p.y, low32), and(p.y * 3.int64 + 1.int64, low32))

fun step(ps : list<pt>) : list<pt>
  match ps
    Nil -> Nil
    Cons(p, t) -> Cons(move(p), step(t))

fun min64(a : int64, b : int64) : int64
  if a < b then a else b

fun max64(a : int64, b : int64) : int64
  if a < b then b else a

fun bbox(ps : list<pt>, lo : pt, hi : pt) : (pt, pt)
  match ps
    Nil -> (lo, hi)
    Cons(p, t) ->
      bbox(t, Pt(min64(lo.x, p.x), min64(lo.y, p.y)), Pt(max64(hi.x, p.x), max64(hi.y, p.y)))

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

fun checksum(ps : list<pt>, acc : int64) : int64
  match ps
    Nil -> acc
    Cons(p, t) -> checksum(t, acc * 31.int64 + p.x + shl(p.y, 7))

fun rounds(r : int, ps : list<pt>, acc : int64) : div int64
  if r == 0 then acc
  else
    val ps1 = step(ps)
    val (lo, hi) = bbox(ps1, Pt(low32, low32), Pt(0.int64, 0.int64))
    val sel = select(lo, hi, ps1, [])
    rounds(r - 1, ps1, checksum(sel, xor(xor(acc, lo.x), shl(hi.y, 32))))

extern exit-failure() : io ()
  c inline "exit(1)"

fun main() : io ()
  // 13851038430529359739 as a signed 64-bit integer
  if rounds(20, gen(1000000, 42.int64, []), 0.int64) == -4595705643180191877.int64 then ()
  else exit-failure()
