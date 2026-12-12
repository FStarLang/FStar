module SpecArgTypeFun

module U32 = FStar.UInt32

(* Issue #4828 erases the arguments of a stuck application whose type is
   non-informative.  It must not erase them from a type-level function, which
   computes from them the type a backend compiles, nor from the function
   building such an argument.  Here [shape] is erasable, and the index type
   [conc s] is computed from it: erasing [s] in [conc s], or the tail in
   [ICons w tl], leaves [conc ()] stuck, which extracts as [any] and has no C
   representation. *)
[@@erasable]
noeq
type shape =
  | INil  : shape
  | ICons : w:nat -> tl:shape -> shape

let ult (n:nat) = x:U32.t{U32.v x < n}

let rec conc (s:shape) : Type0 =
  match s with
  | INil -> unit
  | ICons w tl -> ult w & conc tl

let idx2 (rows cols:U32.t) = conc (ICons (U32.v rows) (ICons (U32.v cols) INil))

(* Not inlined, so the index crosses a call and its type is a C struct. *)
let flatten (rows cols:U32.t) (c:idx2 rows cols) : U32.t =
  let (a, (b, ())) = c in
  U32.add_mod (U32.mul_mod a cols) b

let mk (rows cols:U32.t) (i:ult (U32.v rows)) (j:ult (U32.v cols))
  : idx2 rows cols =
  (i, (j, ()))

let main () : FStar.All.ML FStar.Int32.t =
  if U32.eq (flatten 4ul 5ul (mk 4ul 5ul 2ul 3ul)) 13ul then 0l else 1l
