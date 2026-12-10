module CherryLiftAny
open FStar.All
open FStar.Dyn
module U32 = FStar.UInt32

(* A local function lifted out with its captures, whose type is a function
   returning any only through an abbreviation ([tac dyn], as in the compiler's
   [try_quietly]): applying the lifted function to its captures must still be
   seen as producing a closure. *)

type tac (a:Type0) : Type0 = ref int -> ML a

let catch (#a:Type0) (t:tac a) : tac (either exn a) =
  fun ps -> try Inr (t ps) with e -> Inl e

exception Quiet

let try_quietly (#a:Type) (f:unit -> ML a) (ps:ref int) : ML (option a) =
  let attempt : tac dyn = fun ps ->
    ps := !ps + 1;
    let x = f () in
    mkdyn x
  in
  match catch attempt ps with
  | Inr x -> assume (dyn_has_ty x a); Some (undyn x)
  | Inl _ -> None

let main () : ML U32.t =
  let ps = alloc 0 in
  let a = try_quietly (fun () -> [1; 2]) ps in
  let b = try_quietly #(list int) (fun () -> raise Quiet) ps in
  match a, b with
  | Some [1; 2], None -> if !ps = 2 then 0ul else 1ul
  | _ -> 1ul
