module CherryPeekPath
module U32 = FStar.UInt32
open FStar.All
module IA = FStar.ImmutableArray

(* Unionfind's persistent arrays: a reference to a value that holds a
   reference to an array. *)
noeq type data =
  | PArray of ref (IA.t string)
  | PDiff of string

let stash : ref (list (ref data)) = alloc []

(* [p] is owned, since a branch keeps it once done with what [!p] holds.
   What [!p] holds, its field and the array that field holds are all peeked
   at: none of them is counted. *)
let get (p: ref data) (i: nat) : ML string =
  match !p with
  | PArray arr ->
    let a = !arr in
    if i < IA.length a then IA.index a i else "?"
  | PDiff s -> let r = s ^ "!" in stash := [p]; r

(* The same, through a field of a borrowed record. *)
noeq type holder = { tag: string; cell: ref data }
let get_in ([@@@FStar.Attributes.cherry_borrowed] h: holder) (i: nat) : ML string =
  match !h.cell with
  | PArray arr -> let a = !arr in if i < IA.length a then IA.index a i else "?"
  | PDiff s -> s

(* What follows the peeked values' last use may write the references. *)
let get_then_clear (p: ref data) (i: nat) : ML string =
  let s = (match !p with
           | PArray arr -> let a = !arr in if i < IA.length a then IA.index a i else "?"
           | PDiff s -> s) in
  p := PDiff ("cleared" ^ s);
  s

let shared : ref data = alloc (PArray (alloc (IA.of_list ["g"; "h"])))

let main () : ML U32.t =
  let arr = alloc (IA.of_list ["a" ^ "b"; "c"]) in
  let p = alloc (PArray arr) in
  let s = get p 0 ^ get p 1 ^ get p 2 in
  arr := IA.of_list ["d"];
  let s = s ^ get p 0 ^ get (alloc (PDiff "e")) 0 in
  let h = { tag = "h"; cell = p } in
  let s = s ^ get_in h 0 ^ get_in h 1 ^ get_in { h with cell = alloc (PDiff "f") } 0 in
  let s = s ^ get_then_clear p 0 ^ get p 0 in
  (* The only reference to the cell: [get] releases it, after the peeks. *)
  let s = s ^ get (alloc (PArray (alloc (IA.of_list ["x"])))) 0 in
  let s = s ^ get shared 0 ^ get_in { tag = "s"; cell = shared } 1 in
  if s = "abc?de!" ^ "d?f" ^ "dclearedd!" ^ "x" ^ "gh" && Cons? !stash && h.tag = "h"
  then 0ul else 1ul
