module RangeConst
open FStar.All
open FStar.IO
open FStar.Range

(* A range constant must not extract as [()] *)

let show (r:range) : string =
  let (f, l1, c1, l2, c2) = explode r in
  f ^ "(" ^ string_of_int l1 ^ "," ^ string_of_int c1 ^ "-" ^
            string_of_int l2 ^ "," ^ string_of_int c2 ^ ")\n"

inline_for_extraction let r1 : range = mk_range "a" 1 2 3 4
inline_for_extraction let r2 : range = mk_range "b" 5 6 7 8

let main () : ML unit =
  print_string (show r1);
  print_string (show r2);
  print_string (if r1 = r2 then "equal\n" else "different\n")
