module MonoRange
open FStar.All
open FStar.IO
open FStar.Range

(* A range constant is a value: [explode] observes it in [Tot], so a
   [@@@monomorphize] range argument must reach the specialization key.  It
   used to print as "<range>" for every range, [line r1] and [line r2] shared
   one specialization, and the second call printed the first one's line.
   The third call is on the same range as the first and must agree with it. *)
let line ([@@@monomorphize] r:range) : string =
  let (_, l, _, _, _) = explode r in
  if l = 1 then "line 1\n" else "line 2\n"

let r1 : range = mk_range "f" 1 1 1 1
let r2 : range = mk_range "f" 2 1 2 1

let main () : ML unit =
  print_string (line r1);
  print_string (line r2);
  print_string (line r1)
