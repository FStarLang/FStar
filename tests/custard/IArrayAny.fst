module IArrayAny
open FStar.All
open FStar.IO
module IA = FStar.ImmutableArray
module F = FStar.Float64

(* As IArrayDyn, for a type that is represented by its only relevant field,
   where OCaml infers [float array] from the first element. *)
noeq type any = | Any : b:FStar.Ghost.erased bool -> x:(if b then F.t else string) -> any

let second_any () : string =
  let l = [Any true F.one; Any false "qrstuvwxyz012345"] in
  let a = IA.of_list l in
  IA.to_list_of_list l;
  IA.length_spec a;
  IA.index_spec a 1;
  let e = IA.index a 1 in
  assert (e == Any false "qrstuvwxyz012345");
  Any?.x e

let main () : ML unit =
  print_string (second_any () ^ "\n")
