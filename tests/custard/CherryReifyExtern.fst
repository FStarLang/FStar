module CherryReifyExtern
open FStar.All
module U32 = FStar.UInt32

(* An external whose codomain is a reifiable effect, as
   [assume val dump : string -> Tac unit] is in the compiler: it is declared
   at the effect's representation, so a call applied to the state is a
   saturated call of the external rather than an over-application. *)

inline_for_extraction
let cnt_repr (a:Type) : Type = ref U32.t -> Dv a
inline_for_extraction
let cnt_return (a:Type) (x:a) : cnt_repr a = fun _ -> x
inline_for_extraction
let cnt_bind (a b:Type) (t1:cnt_repr a) (t2:a -> cnt_repr b) : cnt_repr b =
  fun s -> let x = t1 s in t2 x s

reifiable reflectable
effect { CNT with { repr = cnt_repr; return = cnt_return; bind = cnt_bind } }

inline_for_extraction
let lift_div_cnt (a:Type) (f:unit -> Dv a) : cnt_repr a = fun _ -> f ()
sub_effect Div ~> CNT = lift_div_cnt

[@@custard_extern "ext_tick"; custard_c_header "CherryReifyExtern_stubs.h"]
assume val tick : U32.t -> CNT U32.t

let go (n:U32.t) : CNT U32.t =
  let a = tick n in
  tick a

let main () : ML U32.t =
  let r = alloc 0ul in
  let x = reify (go 1ul) r in
  if x = 3ul && !r = 0ul then 0ul else 1ul
