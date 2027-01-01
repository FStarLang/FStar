module IArrayDyn
open FStar.All
open FStar.IO
module IA = FStar.ImmutableArray
module D = FStar.Dyn
module F = FStar.Float64

(* An array of [dyn]s holding a float and then a string is not a flat array of
   floats on OCaml, whether built by [of_list], [upd] or [push]. *)

let get_string (a:IA.t D.dyn) (i:nat{i < IA.length a /\ D.dyn_has_ty (IA.index a i) string})
  : ML string
  = D.undyn #string (IA.index a i)

let main () : ML unit =
  let df = D.mkdyn #F.t F.one in
  let ds = D.mkdyn #string "abcdefghijklmnop" in
  let a = IA.of_list [df; ds] in
  assert_norm (FStar.List.Tot.index [df; ds] 1 == ds);
  print_string (get_string a 1 ^ "\n");
  let b = IA.upd (IA.of_list [df; df]) 1 ds in
  assert_norm (FStar.List.Tot.length [df; df] == 2);
  IA.length_upd (IA.of_list [df; df]) 1 ds;
  IA.index_upd (IA.of_list [df; df]) 1 ds 1;
  print_string (get_string b 1 ^ "\n");
  let c = IA.push (IA.of_list [df]) ds in
  assert_norm (FStar.List.Tot.append [df] [ds] == [df; ds]);
  print_string (get_string c 1 ^ "\n");
  (* An array of floats still reads back as floats. *)
  let f = IA.push (IA.upd (IA.of_list [F.one; F.one]) 0 F.zero) F.one in
  if IA.length f = 3 && F.ieee_eq (IA.index f 0) F.zero && F.ieee_eq (IA.index f 2) F.one
  then print_string "floats\n"
