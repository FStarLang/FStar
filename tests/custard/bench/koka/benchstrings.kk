// Koka port of BenchStrings.fst.  F*'s ^ associates to the right, as in
// OCaml, hence the parentheses.  byte-length is the constant-time length in
// bytes that F*'s String.length is on OCaml: the standard library's count
// walks the string, and its length is not exported.

extern byte-length(s : string) : int
  c inline "kk_string_len_int(#1,kk_context())"

fun fmt(i : int, acc : int) : div int
  if i <= 0 then acc else
    val s = show(i) ++ (":" ++ (show(i * i) ++ ";"))
    fmt(i - 1, acc + byte-length(s))

fun join-acc(l : list<string>, acc : string) : string
  match l
    Nil -> acc
    Cons(x, t) -> join-acc(t, acc ++ (x ++ ","))

fun words(i : int, acc : list<string>) : div list<string>
  if i <= 0 then acc else words(i - 1, Cons(show(i), acc))

fun repeat-join(k : int, ws : list<string>, acc : int) : div int
  if k <= 0 then acc else repeat-join(k - 1, ws, acc + byte-length(join-acc(ws, "")))

extern exit-failure() : io ()
  c inline "exit(1)"

fun main() : io ()
  val a = fmt(300000, 0)
  val b = repeat-join(50, words(5000, Nil), 0)
  if a == 5442656 && b == 1194650 then () else exit-failure()
