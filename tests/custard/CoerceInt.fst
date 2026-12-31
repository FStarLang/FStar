module CoerceInt

(* Section 5.4: a coercion is a bare [Obj.magic] on OCaml, at every width.  A
   machine integer that goes into a type variable through [t b] (which is
   [any]) and comes out of it directly used to come out through
   [FStar_UInt64.uint_to_t], which read the [Stdint] value as a [Z.t]. *)

open FStar.All
module U64 = FStar.UInt64

let t (b:bool) : eqtype = if b then U64.t else bool

let rec choose (#a:Type) (n:U64.t) (x y:a) : Tot a (decreases U64.v n) =
  if n = 0uL then y else choose (U64.sub n 1uL) x y

let id (#a:Type) (x:a) : a = x

let through_any (#a:Type) (b:bool{b}) (_:squash (a == U64.t)) (u:U64.t) : U64.t =
  let y : t b = coerce_eq #U64.t #(t b) () u in
  coerce_eq #a #U64.t () (id #a (coerce_eq #(t b) #a () (choose #(t b) 1uL y y)))

(* The correct variant: the same round trip without [t b]. *)
let round_trip (#a:Type) (_:squash (a == U64.t)) (u:U64.t) : U64.t =
  coerce_eq #a #U64.t () (choose #a 1uL (coerce_eq #U64.t #a () u) (coerce_eq #U64.t #a () u))

let main () : ML unit =
  FStar.IO.print_string (U64.to_string (through_any #U64.t true () 0x8000000000000000uL) ^ "\n");
  FStar.IO.print_string (U64.to_string (round_trip #U64.t () 0xFFFFFFFFFFFFFFFFuL) ^ "\n")
