module PatInaccessible

(* The parameters of a type are inaccessible in the patterns of its
   constructors, while its implicit fields can be bound. *)

type vec (a:Type) : nat -> Type =
  | Nil  : vec a 0
  | Cons : #n:nat -> hd:a -> tl:vec a n -> vec a (n + 1)

let omitted (#a:Type) (#m:nat) (v:vec a m) : nat =
  match v with
  | Nil -> 0
  | Cons _ _ -> 1

let bind_field (#a:Type) (#m:nat) (v:vec a m) : nat =
  match v with
  | Nil -> 0
  | Cons #_ #n _ _ -> n

[@@expect_failure [96]]
let bind_param (#a:Type) (#m:nat) (v:vec a m) : nat =
  match v with
  | Nil -> 0
  | Cons #b #n _ _ -> n

(* Projectors count the fields only. *)
let proj (v:vec int 1) : int = Cons?.hd v

(* Exceptions have no parameters. *)
exception Exn of int

let bind_exn (e:exn) : int =
  match e with
  | Exn n -> n
  | _ -> 0
