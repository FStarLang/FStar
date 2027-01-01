module KeyQual
open FStar.All
open FStar.IO
open FStar.Stubs.Reflection.V2.Builtins
open FStar.Stubs.Reflection.V2.Data
open FStar.Stubs.Reflection.Types

(* [inspect_ln] shows the qualifiers in a quotation, so the two applications
   below must not share a specialization of [is_imp], nor the abstractions. *)
let is_imp ([@@@monomorphize] t:term) : bool =
  match inspect_ln t with
  | Tv_App _ (_, q) -> Q_Implicit? q
  | Tv_Abs b _ -> BQ_Implicit? (inspect_binder b).qual
  | _ -> false

let f (#x:int) (y:int) : int = x

let main () : ML unit =
  print_string (string_of_bool (is_imp (`(f 1))) ^ "\n");
  print_string (string_of_bool (is_imp (`(f #1))) ^ "\n");
  print_string (string_of_bool (is_imp (`(fun (x:int) -> x))) ^ "\n");
  print_string (string_of_bool (is_imp (`(fun (#x:int) -> x))) ^ "\n")
