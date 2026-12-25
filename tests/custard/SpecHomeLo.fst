module SpecHomeLo

let rec iter ([@@@monomorphize] f : int -> int) (n:nat) (x:int) : int =
  if n = 0 then x else iter f (n - 1) (f x)

(* Uses [iter] at the same argument, so that specialization is reached only
   through this one. *)
let rec iter2 ([@@@monomorphize] f : int -> int) (n:nat) (x:int) : int =
  if n = 0 then x else iter2 f (n - 1) (iter f n x)

let shared (x:int) : int = x + 5
