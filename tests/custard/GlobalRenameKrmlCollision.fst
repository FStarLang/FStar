module GlobalRenameKrmlCollision

/// Section 31.4 under KrmlC: two declarations requesting one name are
/// refused, as in the direct backend, rather than printed as two
/// definitions of one C symbol.

[@@FStar.Attributes.rename_let "same_name"]
let first (x:FStar.UInt32.t) = FStar.UInt32.add_mod x 1ul

[@@FStar.Attributes.rename_let "same_name"]
let second (x:FStar.UInt32.t) = FStar.UInt32.add_mod x 2ul

let main () : FStar.Int32.t =
  if FStar.UInt32.eq (first 1ul) (second 0ul) then 0l else 1l
