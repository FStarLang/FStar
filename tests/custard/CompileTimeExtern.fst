module CompileTimeExtern

(* Section 30.10.  [B.len] is [@@custard_extern]; its body in
   FStar.Bytes-ocaml.fst is [admit ()].  Unfolding it at compile time made
   [same] the comparison [admit () = admit ()], which normalized to [true].
   [three] is the correct variant. *)

open FStar.All
open FStar.Attributes
module B = FStar.Bytes

[@@custard_compile_time]
let three (u:unit) : FStar.UInt32.t = B.len (B.create 3ul 0uy)

[@@custard_compile_time]
let same (u:unit) : bool = B.len (B.create 3ul 0uy) = B.len (B.create 4ul 0uy)

let main () : ML unit =
  assert (three () == 3ul);
  assert (same () == false);
  FStar.IO.print_string ("three: " ^ FStar.UInt32.to_string (three ()) ^ "\n");
  FStar.IO.print_string ("same: " ^ string_of_bool (same ()) ^ "\n")
