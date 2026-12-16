module CherryUnitMid
open FStar.All
open FStar.Dyn
module U32 = FStar.UInt32
module L = CherryUnitLib

(* The second unit: a consumer of CherryUnitLib that is a unit itself. *)

(* Handlers for the other unit's exceptions, whose payloads are that unit's
   instances of [list] and of a tuple. *)
let msg_len (s:string) : ML int =
  try L.fail_msg s with L.Msg m -> String.length m | e -> raise e

let errs_len (s:string) : ML int =
  try L.fail_list s with
  | L.Errs [a; b] -> String.length a + String.length b
  | L.Errs _ -> 100
  | e -> raise e

let located (s:string) : ML int =
  try L.fail_pair s 4 with L.Located (m, n) -> String.length m + n | e -> raise e

(* The external, through the abbreviation the other unit declares. *)
let mid_tag (n:int) : ML U32.t =
  let c : L.cell = alloc n in
  L.cell_tag c

(* Dyns at types of this unit's own, so it has an any type as CherryUnitLib
   does. *)
let wrap_str (s:string) : dyn = mkdyn s
let unwrap_str (d:dyn) : ML string =
  assume (dyn_has_ty d string);
  undyn d
let wrap_bool (b:bool) : dyn = mkdyn b
let unwrap_bool (d:dyn) : ML bool =
  assume (dyn_has_ty d bool);
  undyn d

let count_names (s:string) : int = List.length (L.names s)

let is_delayed (s:string) : ML bool =
  match L.delayed s with
  | L.Delayed _ -> true
  | L.Var _ -> false
