module SpecArgNormKept
open FStar.All
open FStar.IO

(* Issue #4828, as in SpecArgNorm, where the huge spec is passed to something
   that keeps (some of) its arguments, as SpecArgTypeFun requires.  Each
   spec below unfolds to 4096 leaves, which exceeds the small
   --custard_norm_budget the Makefile sets. *)

(* A [prop] passed to a type-level function: the type it computes is needed,
   but a [prop] cannot be eliminated into it, so it is still not normalized. *)
unfold let q0 (x:int) : prop = x == x
unfold let q1 (x:int) : prop = q0 x /\ q0 (x + 1)
unfold let q2 (x:int) : prop = q1 x /\ q1 (x + 1)
unfold let q3 (x:int) : prop = q2 x /\ q2 (x + 1)
unfold let q4 (x:int) : prop = q3 x /\ q3 (x + 1)
unfold let q5 (x:int) : prop = q4 x /\ q4 (x + 1)
unfold let q6 (x:int) : prop = q5 x /\ q5 (x + 1)
unfold let q7 (x:int) : prop = q6 x /\ q6 (x + 1)
unfold let q8 (x:int) : prop = q7 x /\ q7 (x + 1)
unfold let q9 (x:int) : prop = q8 x /\ q8 (x + 1)
unfold let q10 (x:int) : prop = q9 x /\ q9 (x + 1)
unfold let q11 (x:int) : prop = q10 x /\ q10 (x + 1)
unfold let q12 (x:int) : prop = q11 x /\ q11 (x + 1)

let rec pad (n:nat) (p:prop) : Type0 = if n = 0 then int else pad (n - 1) p

let my_id (#a:Type0) (x:a) : a = x

let f (n:nat) (x:pad n (q12 1)) : pad n (q12 1) = my_id #(pad n (q12 1)) x

(* An abstract erasable type, like [slprop]: a function building one may be
   kept whole (here, in the informative position [x:a]), but it cannot
   compute a type from its arguments, so they are still not normalized. *)
[@@erasable]
assume new type sl : Type0
assume val pure_ (p:prop) : sl
assume val star (p q:sl) : sl

unfold let s0 (x:int) : sl = pure_ (x == x)
unfold let s1 (x:int) : sl = star (s0 x) (s0 (x + 1))
unfold let s2 (x:int) : sl = star (s1 x) (s1 (x + 1))
unfold let s3 (x:int) : sl = star (s2 x) (s2 (x + 1))
unfold let s4 (x:int) : sl = star (s3 x) (s3 (x + 1))
unfold let s5 (x:int) : sl = star (s4 x) (s4 (x + 1))
unfold let s6 (x:int) : sl = star (s5 x) (s5 (x + 1))
unfold let s7 (x:int) : sl = star (s6 x) (s6 (x + 1))
unfold let s8 (x:int) : sl = star (s7 x) (s7 (x + 1))
unfold let s9 (x:int) : sl = star (s8 x) (s8 (x + 1))
unfold let s10 (x:int) : sl = star (s9 x) (s9 (x + 1))
unfold let s11 (x:int) : sl = star (s10 x) (s10 (x + 1))
unfold let s12 (x:int) : sl = star (s11 x) (s11 (x + 1))

let first (#a:Type0) (x:a) (y:int) : int = y

let main () : ML unit =
  print_string (string_of_int (f 0 (first #sl (s12 1) 42)) ^ "\n")
