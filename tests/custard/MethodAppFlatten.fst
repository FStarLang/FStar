module MethodAppFlatten
module U32 = FStar.UInt32
module I32 = FStar.Int32
open FStar.All

(* Inlining a method of several arguments leaves [(line_at p) i]: the
   method's projector takes only the dictionary, and what it returns is
   applied to the rest in two steps.  That is one call, and C has no closure
   for the inner application. *)
class curve (c: Type0) = {
  [@@@FStar.Attributes.custard_inline]
  at : c -> U32.t -> U32.t;
  [@@@FStar.Attributes.custard_inline]
  sum_to : c -> U32.t -> U32.t -> ML U32.t;
}

type line = { slope: U32.t; base: U32.t }

let line_at (l: line) (i: U32.t) : U32.t =
  U32.add_mod (U32.mul_mod l.slope i) l.base

let rec line_sum_to (l: line) (i acc: U32.t) : ML U32.t =
  if i = 0ul then acc
  else line_sum_to l (U32.sub_mod i 1ul) (U32.add_mod acc (line_at l i))

instance curve_line : curve line = { at = line_at; sum_to = line_sum_to }

type shifted = { line: line; shift: U32.t }

(* Eta-reduced by Custard, and so of one parameter until it is expanded back. *)
let shifted_at (s: shifted) (i: U32.t) : U32.t = line_at s.line i

let shifted_sum_to (s: shifted) (i acc: U32.t) : ML U32.t =
  line_sum_to s.line (U32.add_mod i s.shift) acc

instance curve_shifted : curve shifted = { at = shifted_at; sum_to = shifted_sum_to }

let probe (#c: Type0) {| curve c |} (x: c) (i: U32.t) : ML U32.t =
  let y = at x i in
  sum_to x i y

(* A record of one field is its field, so this is [(mk g) x y], and [mk] can
   take all three. *)
noeq type box = { fn: U32.t -> U32.t -> U32.t }

let mk (g: U32.t -> U32.t) : box = { fn = (fun x y -> U32.add_mod (g x) y) }

let succ (x: U32.t) : U32.t = U32.add_mod x 1ul

let main () : ML I32.t =
  let l = { slope = 2ul; base = 1ul } in
  (* 7 + (3 + 5 + 7); 5 + (3 + 5 + 7) *)
  if probe l 3ul = 22ul && probe ({ line = l; shift = 1ul }) 2ul = 20ul
     && (mk succ).fn 3ul 4ul = 8ul
  then 0l else 1l
