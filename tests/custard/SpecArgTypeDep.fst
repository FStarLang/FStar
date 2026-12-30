module SpecArgTypeDep

module U32 = FStar.UInt32
module G = FStar.Ghost

(* Issue #4828 erases the arguments of an application whose type is
   non-informative, before reducing it.  It must not erase an argument that the
   type of a run-time value is computed from: with [()] for [d], [repr d] is
   stuck, which extracts as [any] and has no C representation. *)
noeq type desc =
  | DNil  : desc
  | DU32  : desc -> desc
  | DBool : desc -> desc

let rec repr (d:desc) : Type0 =
  match d with
  | DNil -> unit
  | DU32 tl -> option U32.t & repr tl
  | DBool tl -> option bool & repr tl

noextract inline_for_extraction
let d1 = DU32 (DBool DNil)

let is_none (#[@@@FStar.Attributes.monomorphize] a:Type) (o:option a) : bool =
  None? o

(* In the type of another argument. *)
inline_for_extraction
let in_arg (d:G.erased desc) (x:repr (G.reveal d)) : bool =
  is_none (Some x)

(* In the result type. *)
inline_for_extraction
let in_result (d:G.erased desc) (b:bool) (f:unit -> repr (G.reveal d))
  : option (repr (G.reveal d)) =
  if b then Some (f ()) else None #(repr (G.reveal d))

(* Only in the body. *)
inline_for_extraction
let in_body (d:G.erased desc) (b:bool) : bool =
  let o : option (repr (G.reveal d)) = None #(repr (G.reveal d)) in
  if b then is_none o else false

(* Only in the body of a function it is passed on to. *)
inline_for_extraction
let passed_on (d:G.erased desc) (b:bool) : bool =
  in_body d (not b)

let t1 (x:U32.t) : bool = in_arg d1 (Some x, (Some true, ()))

let t2 (b:bool) (x:U32.t) : bool =
  is_none (in_result d1 b (fun _ -> (Some x, (Some true, ()))))

let t3 (b:bool) : bool = in_body d1 b

let t4 (b:bool) : bool = passed_on (DBool d1) b

[@@normalize_for_extraction [nbe; delta_only [`%in_arg; `%repr; `%d1; `%G.reveal; `%G.hide]; zeta; iota; primops]]
let t5 (x:U32.t) : bool = in_arg d1 (Some x, (Some true, ()))

(* An erased parameter that the type of a field depends on. *)
noeq type box (d:G.erased desc) =
  | Box : repr (G.reveal d) -> box d

inline_for_extraction
let in_field (d:G.erased desc) (b:bool) (x:box d) : bool =
  if b then (match x with Box y -> is_none (Some y)) else true

let t6 (b:bool) (x:U32.t) : bool = in_field d1 b (Box (Some x, (Some true, ())))

(* Recursive type functions that are applied to a variable in the functions
   below: unfolding them there does not terminate, whether they get stuck, call
   themselves under a binder, or never get stuck. *)
noeq type tree =
  | Leaf : tree
  | Pair : tree -> tree -> tree
  | Dep  : (bool -> tree) -> tree

let rec tree_type (t:tree) : Type0 =
  match t with
  | Leaf -> U32.t
  | Pair t1 t2 -> tree_type t1 & tree_type t2
  | Dep f -> b:bool & tree_type (f b)

let rec vec (n:nat) : Type0 =
  U32.t & (if n = 0 then unit else vec (n - 1))

let rec fn (n:nat) : Type0 =
  U32.t -> Tot (if n = 0 then bool else fn (n - 1))

noeq type phantom (a:Type) =
  | Phantom : bool -> phantom a

inline_for_extraction
let in_rec (t:G.erased tree) (n:G.erased nat) (b:bool)
    (x:tree_type (G.reveal t)) (y:phantom (vec (G.reveal n) & fn (G.reveal n))) : bool =
  if b then is_none (Some x) else (match y with Phantom r -> r)

let t7 (b:bool) (x:U32.t) : bool =
  in_rec (Pair Leaf Leaf) 1 b (x, x) (Phantom false)

let main () : FStar.All.ML FStar.Int32.t =
  if not (t1 1ul) && not (t2 true 2ul) && t2 false 2ul && t3 true && t4 false
     && not (t5 3ul) && not (t6 true 4ul) && t6 false 4ul
     && not (t7 true 5ul) && not (t7 false 5ul)
  then 0l else 1l
