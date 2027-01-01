module CTupleCollapse

module U32 = FStar.UInt32

(* Section 8.2.  No hand-written code fixes the layout of a tuple outside
   OCaml, so a tuple left with one field once its [unit] components are erased
   is that field, at any depth. *)
let first (p:U32.t & unit) : U32.t = fst p

let second (p:unit & (U32.t & unit)) : U32.t =
  let (_, (x, _)) = p in x

let sum (p:U32.t & (U32.t & unit)) : U32.t =
  let (a, (b, _)) = p in U32.add_mod a b

(* A tuple that collapses inside a type that does not. *)
let get (o:option (U32.t & unit)) : U32.t =
  match o with
  | Some (x, _) -> x
  | None -> 0ul

(* [custard_opaque] still keeps a one-field struct a struct. *)
[@@custard_opaque]
type handle = | Handle : id:U32.t -> handle

let id_of (h:handle) : U32.t = Handle?.id h

let main () : FStar.All.ML FStar.Int32.t =
  let a = first (1ul, ()) in
  let b = second ((), (2ul, ())) in
  let c = sum (3ul, (4ul, ())) in
  let d = get (Some (5ul, ())) in
  let e = id_of (Handle 6ul) in
  if U32.eq a 1ul && U32.eq b 2ul && U32.eq c 7ul && U32.eq d 5ul && U32.eq e 6ul
  then 0l else 1l
