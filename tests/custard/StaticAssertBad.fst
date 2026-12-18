module StaticAssertBad

open FStar.Attributes
module U64 = FStar.UInt64
module I32 = FStar.Int32

/// Section 140.  A statement the C compiler cannot check is refused at the
/// lemma, never weakened: here a quantifier.

[@@custard_extern "SAB_SIZE"]
assume val size : U64.t

[@@custard_c_static_assert]
let every_multiple () : Lemma (forall (k:nat). k * U64.v size >= 0) = ()

let main () : I32.t = 0l
