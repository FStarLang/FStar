module StaticAssertPre

open FStar.Attributes
module U64 = FStar.UInt64
module I32 = FStar.Int32

/// Section 140.  A static assertion has no precondition to assume: one is
/// refused rather than dropped, since dropping it would check a stronger
/// statement than the proof relies on, and asserting [pre ==> post] would
/// check a weaker one than the attribute promises.

[@@custard_extern "SAP_SIZE"]
assume val size : U64.t

[@@custard_c_static_assert]
let conditional () : Lemma (requires U64.v size > 0) (ensures U64.v size >= 1) = ()

let main () : I32.t = 0l
