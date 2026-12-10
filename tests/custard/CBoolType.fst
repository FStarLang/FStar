module CBoolType

open FStar.All
open FStar.Attributes

module U32 = FStar.UInt32

(* Section 6.6.  Under --custard_c_bool_type BOOLEAN --custard_c_true TRUE
   --custard_c_false FALSE, booleans are spelled the Windows way everywhere:
   locals, parameters, results, record fields, the comparison helper Custard
   generates for [=] on a record, a global, and the loop a tail call becomes.
   CBoolType_stubs.h defines the three spellings and then poisons [bool],
   [true] and [false], so any of them left in the unit is a compile error.
   The answer is the exit code: 0 if every check passed. *)

[@@custard_extern "cbool_is_even"; custard_c_header "CBoolType_stubs.h"]
assume val is_even (x:U32.t) : bool

type cell = { v: U32.t; flag: bool }

let enabled : bool = true

let flip (b:bool) : bool = not b

let mk (x:U32.t) : cell = { v = x; flag = is_even x }

let same (a b:cell) : bool = a = b

let rec parity (n:U32.t) (acc:bool) : Tot bool (decreases U32.v n) =
  if n = 0ul then acc else parity (U32.sub n 1ul) (flip acc)

let main () : ML FStar.Int32.t =
  let c = mk 4ul in
  if enabled && c.flag && not (mk 3ul).flag &&
     same c (mk 4ul) && not (same c (mk 6ul)) &&
     parity 3ul false && not (parity 4ul false)
  then 0l
  else 1l
