module CherryCoerceDyn
open FStar.All
open FStar.Dyn
module U32 = FStar.UInt32

(* [coerce_eq] of a dyn to the concrete type it was made from: the value is
   bound at that type, so the dyn has to be read back, not passed on as one. *)

let hide (#a:Type) (x:a) : ML a = x
let rec sum (l:list int) : int = match l with [] -> 0 | x :: t -> x + sum t

let main () : ML U32.t =
  let l = hide [1; 2; 3] in
  assume (dyn == list int);
  let x : list int = coerce_eq #dyn #(list int) () (mkdyn l) in
  if sum x = 6 then 0ul else 1ul
