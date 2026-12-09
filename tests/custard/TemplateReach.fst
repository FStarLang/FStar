module TemplateReach
module U32 = FStar.UInt32
module I32 = FStar.Int32
open FStar.All

(* Section 88.7: rule 4d's scan for external template applications is skipped
   when no name it could reach is a template.  This module has no template at
   all, so the scan can only ever find nothing; what it measures is how much
   work it takes to find it.

   The scan unfolds every type-level application it meets (section 88) and
   rescans the reduct, to a depth of 10, and it does so afresh for every
   definition it classifies.  Its memos (sections 88 and 88.6) are keyed by
   the *term*, so they only help when the same application is reached twice.
   Here every level of the tower below mentions three *different* applications
   of the level beneath it -- [w (a & bool)], [w (a & unit)] and [w (a & int)]
   -- so the applications reachable from [w10 unit] are all distinct, and there
   are 3^10 of them.  Each [f] costs one such scan: 147,659 normalizations and
   16 seconds of extraction, against 39 normalizations and a third of a second
   once the scan sees that nothing here reaches a template.

   The shape is the one of EverParse's 3d validators (EverParse issue 382),
   whose types are towers of refinements of parser abbreviations, one tower
   per field of every case of a protocol, and where this scan accounted for
   58 of the 61 seconds of Custard's extraction. *)

let w0 (a: Type0) : Type0 = U32.t
let w1 (a: Type0) : Type0 = x: w0 (a & bool) { True \/ (w0 (a & unit) == U32.t /\ w0 (a & int) == U32.t) }
let w2 (a: Type0) : Type0 = x: w1 (a & bool) { True \/ (w1 (a & unit) == U32.t /\ w1 (a & int) == U32.t) }
let w3 (a: Type0) : Type0 = x: w2 (a & bool) { True \/ (w2 (a & unit) == U32.t /\ w2 (a & int) == U32.t) }
let w4 (a: Type0) : Type0 = x: w3 (a & bool) { True \/ (w3 (a & unit) == U32.t /\ w3 (a & int) == U32.t) }
let w5 (a: Type0) : Type0 = x: w4 (a & bool) { True \/ (w4 (a & unit) == U32.t /\ w4 (a & int) == U32.t) }
let w6 (a: Type0) : Type0 = x: w5 (a & bool) { True \/ (w5 (a & unit) == U32.t /\ w5 (a & int) == U32.t) }
let w7 (a: Type0) : Type0 = x: w6 (a & bool) { True \/ (w6 (a & unit) == U32.t /\ w6 (a & int) == U32.t) }
let w8 (a: Type0) : Type0 = x: w7 (a & bool) { True \/ (w7 (a & unit) == U32.t /\ w7 (a & int) == U32.t) }
let w9 (a: Type0) : Type0 = x: w8 (a & bool) { True \/ (w8 (a & unit) == U32.t /\ w8 (a & int) == U32.t) }
let w10 (a: Type0) : Type0 = x: w9 (a & bool) { True \/ (w9 (a & unit) == U32.t /\ w9 (a & int) == U32.t) }

(* Each is classified, and so scanned, on its own. *)
let f0 (x: w10 unit) : ML (w10 unit) =
  let y : w10 unit = if U32.lt x 1000ul then U32.add x 1ul else x in
  if U32.lt y 7ul then U32.mul y 2ul else y

let f1 (x: w10 unit) : ML (w10 unit) =
  let y : w10 unit = if U32.lt x 1000ul then U32.add x 2ul else x in
  if U32.lt y 7ul then U32.mul y 2ul else y

let f2 (x: w10 unit) : ML (w10 unit) =
  let y : w10 unit = if U32.lt x 1000ul then U32.add x 3ul else x in
  if U32.lt y 7ul then U32.mul y 2ul else y

let f3 (x: w10 unit) : ML (w10 unit) =
  let y : w10 unit = if U32.lt x 1000ul then U32.add x 4ul else x in
  if U32.lt y 7ul then U32.mul y 2ul else y

(* 0 -> 2 -> 8 -> 11 -> 15 *)
let main () : ML I32.t =
  let x : w10 unit = 0ul in
  let x = f0 x in
  let x = f1 x in
  let x = f2 x in
  let x = f3 x in
  if U32.eq x 15ul then 0l else 1l
