module CherryTypeLet
open FStar.All
module U32 = FStar.UInt32

(* A local [let] used only in a type argument: [g] appears in the
   specialization [try_quietly #(typing g)] called from the local [let rec],
   so it must still be bound when the type is all that mentions it. *)

type env = | Env of int
let push (g:env) (n:int) : env = match g with Env k -> Env (k + n)
let size (g:env) : int = match g with Env k -> k

type typing (g:env) = x:int{x >= 0 \/ size g >= 0}

exception No

let try_quietly (#a:Type) (f:unit -> ML a) : ML (option a) =
  try Some (f ()) with _ -> None

let check (g0:env) (n:int) : ML int =
  let g = push g0 n in
  let rec loop (k:nat) (acc:int) : ML int =
    if k = 0 then acc else
    match try_quietly #(typing g) (fun () -> if k = 2 then (raise No) else (k <: typing g)) with
    | Some v -> loop (k - 1) (acc + v + size g)
    | None -> loop (k - 1) acc
  in
  loop 3 0

let main () : ML U32.t =
  if check (Env 1) 2 = 3 + 1 + 3 + 3 then 0ul else 1ul
