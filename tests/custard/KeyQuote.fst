module KeyQuote
open FStar.All
open FStar.IO
open FStar.Stubs.Reflection.Types
open FStar.Stubs.Reflection.V2.Data
open FStar.Stubs.Reflection.V2.Builtins

(* A static quotation's antiquotations are part of its value: the body of
   [`(1 + `#(`2))] holds a hole where [`2] goes.  The specialization key
   printed the body alone, so the two calls below shared one specialization
   and both printed "two". *)
let f ([@@@monomorphize] t:term) : string =
  match inspect_ln t with
  | Tv_App _ (a, _) ->
    (match inspect_ln a with
     | Tv_Const (C_Int 2 _) -> "two"
     | _ -> "other")
  | _ -> "not an application"

let main () : ML unit =
  print_string (f (`(1 + `#(`2))) ^ "\n");
  print_string (f (`(1 + `#(`3))) ^ "\n")
