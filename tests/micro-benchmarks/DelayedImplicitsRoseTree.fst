module DelayedImplicitsRoseTree

(* A large evaluation whose result has many implicit type arguments: a rose
   tree of triples of an abbreviation. By default, the
   implicit arguments of [Node], [Cons], [Nil] and the tuple constructor
   stay as written ([triple], [rose triple], [label]); with [force_implicits], each one
   is normalized, unfolding [label] to its refinement. The tree has 5461
   nodes; compare the two declarations with --timing. *)

open FStar.Tactics.V2

noeq
type rose (a:Type) =
  | Node : a -> list (rose a) -> rose a

let label = n:nat{n < 1000000}
let triple = label & label & label

let rec build (depth width:nat) (x:label) : Tot (rose triple) (decreases %[depth; 0; 0]) =
  if depth = 0 then Node (x, x, x) []
  else Node (x, x, x) (children (depth - 1) width width x)
and children (depth width i:nat) (x:label) : Tot (list (rose triple)) (decreases %[depth; 1; i]) =
  if i = 0 then []
  else build depth width ((x + i) % 1000000) :: children depth width (i - 1) x

let steps = [delta; zeta; iota; primops]

let big () = build 6 4 1

let default_implicits = assert True by (
  let _ = norm_term steps (`(big ())) in ())

let forced_implicits = assert True by (
  let _ = norm_term (force_implicits :: steps) (`(big ())) in ())
