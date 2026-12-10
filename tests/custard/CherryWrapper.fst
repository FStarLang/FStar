module CherryWrapper

(* Under Cherry, a forwarding wrapper -- one call or primitive operation on
   its parameters, each used once -- is inlined without being asked, and its
   arguments are still evaluated once each, in order. *)

open FStar.All

let lt (a b:int) : bool = a < b

let sub_rev (a b:int) : int = b - a

(* Eta-short: a wrapper only once eta_expand has run. *)
let sub_rev' = sub_rev

(* Not a wrapper: [a] is used twice. *)
let twice (a:int) : int = a + a

let tick (n:int) : ML int = FStar.IO.print_string (string_of_int n ^ " "); n

let main () : ML unit =
  let r = sub_rev (tick 1) (tick 5) in
  let s = sub_rev' (tick 2) (tick 7) in
  FStar.IO.print_string (string_of_bool (lt r s) ^ " " ^ string_of_int (twice r) ^ "\n")
