module CNoUnfoldMatch

(* Section 77.5.  A match through a [custard_no_unfold] abbreviation names the
   constructors of its body's clone.  [pm unit] is [pm__unit], but [m unit] is
   [m__unit_1] since [m Prims.unit] took [m__unit]; [f2] used to match [x] as
   an [m Prims.unit].  [f1] is the control; [f3] matches a nested constructor. *)

module U32 = FStar.UInt32

type unit = | U : v:U32.t -> unit

type m (a:Type) = | A : x:a -> y:U32.t -> m a | B : m a

[@@FStar.Attributes.custard_no_unfold]
type pm (a:Type) = m a

let f1 (x: m Prims.unit) (y: m unit) : U32.t =
  (match y with A u _ -> U?.v u | B -> 0ul)

let f2 (x: pm unit) (y: pm Prims.unit) : U32.t =
  (match x with A u _ -> U?.v u | B -> 0ul)

let f3 (x: pm (m unit)) : U32.t =
  (match x with A (A u _) _ -> U?.v u | _ -> 0ul)

let main () : U32.t =
  if f1 (A () 1ul) (A (U 300ul) 2ul) = 300ul &&
     f2 (A (U 300ul) 2ul) (A () 1ul) = 300ul &&
     f3 (A (A (U 300ul) 2ul) 3ul) = 300ul
  then 0ul else 1ul
