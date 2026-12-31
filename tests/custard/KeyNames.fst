module KeyNames
open FStar.All
open FStar.IO

(* Section 12.3: a specialization key must be injective on names.  Both
   arguments below print as "tweak" under the pretty-printer, which prints an
   [fv] by its last identifier alone, and neither unfolds -- so with [show] as
   the key printer the two calls shared one specialization and this program
   printed "abab". *)

let apply ([@@@monomorphize] f : string -> string) (s:string) : string = f s

(* A key must not unfold a [@@custard_extern] definition either: the body of
   [FStar.Bytes.append] in [FStar.Bytes-ocaml.fst] is the placeholder
   [admit ()], so the two calls below shared one key and printed "6 6". *)

let len_of ([@@@monomorphize] x : option FStar.Bytes.bytes) : FStar.UInt32.t =
  match x with Some b -> FStar.Bytes.len b | None -> 0ul

let main () : ML unit =
  print_string (apply KeyNamesA.tweak "Ab");
  print_string (apply KeyNamesB.tweak "Ab");
  print_string "\n";
  let open FStar.Bytes in
  let c = len_of (Some (append (create 3ul 0uy) (create 3ul 0uy))) in
  let d = len_of (Some (append (create 1ul 0uy) (create 3ul 0uy))) in
  print_string (string_of_int (FStar.UInt32.v c) ^ " " ^ string_of_int (FStar.UInt32.v d) ^ "\n")
