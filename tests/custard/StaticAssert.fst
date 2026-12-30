module StaticAssert

open FStar.Attributes
module U32 = FStar.UInt32
module U64 = FStar.UInt64
module I32 = FStar.Int32

/// Section 140.  [[@@custard_c_static_assert]]: lemmas about values the C
/// build supplies, emitted as static assertions so that a build whose
/// values falsify them does not compile.
///
/// The values come from StaticAssert_stubs.h.  The proofs here are
/// [admit]s on purpose: the statements are about C, so nothing in F* can
/// prove them, and the test is that the C compiler checks them.

[@@custard_extern "SA_SEG_BYTES"; custard_c_header "StaticAssert_stubs.h"]
assume val seg_bytes : U64.t
[@@custard_extern "SA_HEADER_WORDS"; custard_c_header "StaticAssert_stubs.h"]
assume val header_words : U32.t
[@@custard_extern "SA_HAS_THREADS"; custard_c_header "StaticAssert_stubs.h"]
assume val has_threads : bool

(* Connectives, [%], a comparison, and [v] at two widths. *)
[@@custard_c_static_assert]
let seg_aligned () : Lemma (U64.v seg_bytes % 8 == 0 /\ U64.v seg_bytes > 0) = admit ()

(* Arithmetic: [*] and [+] at mathematical integers, guarded against
   wrapping in the C. *)
[@@custard_c_static_assert]
let header_fits () : Lemma (8 * U32.v header_words + 16 <= U64.v seg_bytes) = admit ()

(* A [bool] value and [==>]. *)
[@@custard_c_static_assert]
let threads_need_words () : Lemma (has_threads ==> U32.v header_words >= 2) = admit ()

(* Subtraction: the guard is that it does not go below zero. *)
[@@custard_c_static_assert]
let room_after_header : squash (U64.v seg_bytes - 8 * U32.v header_words >= 16) = admit ()

(* A machine-integer comparison, compiled as code. *)
[@@custard_c_static_assert]
let words_small () : Lemma (U32.lt header_words 64ul) = admit ()

(* A closed term is normalized to a literal.  [noextract]: it is a [nat],
   which has no C type, and the assertion needs only its value. *)
noextract let words_per_seg : nat = 16384 / 8
[@@custard_c_static_assert]
let seg_words () : Lemma (U64.v seg_bytes / 8 <= words_per_seg) = admit ()

let main () : I32.t = 0l
