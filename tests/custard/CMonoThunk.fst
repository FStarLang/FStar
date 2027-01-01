module CMonoThunk
module U32 = FStar.UInt32
open FStar.All

(* Section 3.1, on the direct C backend: a specialization with no parameter
   left is a value, so the calls below vanished.  [loud] has only a [Mono]
   binder; [quiet]'s [Mono] binder is dead (section 30.14) and so [Dropped],
   after the last-binder guard had already declined to keep its erased [#p].
   The calls are behind a condition that is false at run time but not at
   compile time, so the program exits 0 and the CGREPs are the assertion. *)

let loud ([@@@FStar.Attributes.monomorphize] n:U32.t) : ML unit =
  if U32.gt n 0ul then admit ()

let quiet ([@@@FStar.Attributes.monomorphize] n:U32.t)
          (#p:FStar.Ghost.erased bool) : ML unit =
  admit ()

let rec down (n:U32.t) : Tot U32.t (decreases (U32.v n)) =
  if n = 0ul then 0ul else down (U32.sub n 1ul)

let main () : ML U32.t =
  if down 3ul = 1ul then begin
    loud 1ul;
    quiet 2ul #(FStar.Ghost.hide true)
  end;
  0ul
