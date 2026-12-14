module GlobalRenameKrml

open FStar.Attributes
module U32 = FStar.UInt32
module I32 = FStar.Int32

/// Section 31.4, through karamel: a global [rename_let] names the
/// declaration and its uses exactly, as it does in the direct backend.
/// The Makefile checks karamel's C for the two names.

[@@rename_let "renamed_step"]
let step (x: U32.t) : U32.t = U32.add_mod x 1ul

[@@rename_let "renamed_limit"]
let limit : U32.t = 7ul

let main () : I32.t = if U32.eq (step 6ul) limit then 0l else 1l
