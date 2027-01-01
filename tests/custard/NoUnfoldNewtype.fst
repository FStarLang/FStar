module NoUnfoldNewtype
module I16 = FStar.Int16
module U8 = FStar.UInt8
open FStar.All

(* Section 77.5.  A [NoUnfold] name for a newtype is kept, while the newtype
   itself collapses to its payload, so after simplification the operand of
   the narrowing conversion in [narrow] is [x] at the name [mynt] rather than
   at [Int16.t].  The OCaml backend did not look behind the name and printed
   the conversion as a bare [Obj.magic]: [narrow (N0 (-5s))] printed 256, a
   value no [UInt8.t] has, where F* proves 251.  [narrow'] is the control,
   the same conversion from a [NoUnfold] name for the machine integer. *)

type n0 = | N0 : v:I16.t -> n0

[@@FStar.Attributes.custard_no_unfold]
type mynt = n0

[@@FStar.Attributes.custard_no_unfold]
type myint = I16.t

let narrow (x:mynt) : U8.t = FStar.Int.Cast.int16_to_uint8 (N0?.v x)
let narrow' (x:myint) : U8.t = FStar.Int.Cast.int16_to_uint8 x

let main () : ML unit =
  FStar.IO.print_string (U8.to_string (narrow (N0 (-5s))) ^ "\n");
  FStar.IO.print_string (U8.to_string (narrow' (-5s)) ^ "\n")
