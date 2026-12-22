module StaticAssertKrml

open FStar.Attributes
module I32 = FStar.Int32

/// Section 140 through karamel.  The statement is over closed values only:
/// karamel declares an external as an [extern] object, so a value the
/// target defines as a macro cannot be named on this path.  The test is
/// that the output compiles, links and runs with the assertion in it.

noextract let words_per_seg : nat = 16384 / 8
noextract let header_words : nat = 6

[@@custard_c_static_assert]
let header_fits () : Lemma (8 * header_words + 16 <= 8 * words_per_seg) = admit ()

let main () : I32.t = 0l
