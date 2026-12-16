(* An [if] or a [match] whose arms are all [()] collapses to its condition's
   or scrutinee's effect, or to nothing when that can be dropped.  This is
   what an erased ghost call in a Pulse [if] or [match] leaves behind;
   pulse/PulseUnitArms is the same through Pulse and the C backend. *)
module UnitArms
open FStar.All
module U32 = FStar.UInt32

type t = | A | B of U32.t | C of bool & U32.t

let pure_cond (b: bool) : unit = if b then () else ()

let eff_cond (b: bool) : ML unit =
  if (FStar.IO.print_string "cond\n"; b) then () else ()

let pure_match (x: t) : unit =
  match x with
  | A -> ()
  | B n -> ()
  | C (b, n) -> ()

let eff_match (x: t) : ML unit =
  match (FStar.IO.print_string "scrut\n"; x) with
  | A -> ()
  | B _ -> ()
  | C _ -> ()

let main () : ML unit =
  pure_cond true;
  eff_cond false;
  pure_match (B 1ul);
  eff_match (C (true, 2ul))
