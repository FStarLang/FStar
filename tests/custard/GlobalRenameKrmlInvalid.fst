module GlobalRenameKrmlInvalid

/// Section 31.4 under KrmlC: a requested name that is not a C identifier is
/// refused, as in the direct backend, rather than printed by karamel.

[@@FStar.Attributes.rename_let "not-a-name"]
let step (x:FStar.UInt32.t) = FStar.UInt32.add_mod x 1ul

let main () : FStar.Int32.t = if FStar.UInt32.eq (step 1ul) 2ul then 0l else 1l
