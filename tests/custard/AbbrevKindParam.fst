module AbbrevKindParam

(* Section 18.2.  [ab]'s kind spells its first binder [U8.t -> Type0], a
   value-indexed arity and so a type parameter, and every use of [ab] keeps an
   argument for it.  Its lambda spells the same binder [f:kind], which is not
   recognized as one, and the declaration used to take its parameters from the
   lambda: one parameter against two arguments, and [Layout.resolve] read the
   surplus as an eta-contracted abbreviation's, substituting [U8.t] for [a].
   [t8] came out [u8], [cut] lost its truncation, and its result was not the
   44 F* proves it is.  [ab_ok] spells the binder the same way in both places and
   always agreed. *)

module U32 = FStar.UInt32
module U8 = FStar.UInt8
open FStar.All

let kind = U8.t -> Type0
let ab : (U8.t -> Type0) -> Type0 -> Type0 = fun (f:kind) (a:Type0) -> a
let ab_ok : (U8.t -> Type0) -> Type0 -> Type0 = fun (f:U8.t -> Type0) (a:Type0) -> a

let t8 = ab (fun _ -> U8.t) U32.t
let t8_ok = ab_ok (fun _ -> U8.t) U32.t

(* [sel b] is what makes the miscompilation run rather than fail to compile:
   [x] is [any], so [into] returns it through an unchecked coercion.  The test
   on [n] keeps [into] from being inlined, which would remove that coercion. *)
let sel (b:bool) : Type0 = if b then U32.t else bool

let into (b:bool{b}) (n:U32.t) (x:sel b) : t8 = if U32.eq n 0ul then x else x
let into_ok (b:bool{b}) (n:U32.t) (x:sel b) : t8_ok = if U32.eq n 0ul then x else x

let cut (x:t8) : U8.t = FStar.Int.Cast.uint32_to_uint8 x
let cut_ok (x:t8_ok) : U8.t = FStar.Int.Cast.uint32_to_uint8 x

let show (b:bool) : string = if b then "44\n" else "not 44\n"

let main () : ML unit =
  FStar.IO.print_string (show (cut (into true 1ul 300ul) = 44uy));
  FStar.IO.print_string (show (cut_ok (into_ok true 1ul 300ul) = 44uy))
