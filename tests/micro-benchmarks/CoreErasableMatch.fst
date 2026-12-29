module CoreErasableMatch

(* Core, like TcTerm, treats a match on a constructor of an erasable type as
   ghost, so a tactic cannot use one to solve an implicit in a total context. *)

open FStar.Tactics.V2

[@@erasable]
noeq type t = | A : b:bool -> t

let sel (x:t) (#y:bool) (_: squash (y == (match x with A b -> b))) : bool = y

[@@expect_failure [228]]
let f (x:t) : bool = _ by (apply (`sel (`#(binding_to_term (nth_var 0)))); trefl ())

(* Also when the erasable constructor is nested *)
noeq type box = | Box : t -> box

let sel_box (p:box) (#y:bool) (_: squash (y == (match p with Box (A b) -> b))) : bool = y

[@@expect_failure [228]]
let f_box (p:box) : bool = _ by (apply (`sel_box (`#(binding_to_term (nth_var 0)))); trefl ())

(* A match of non-informative type is still total *)
let sel_t (x:t) (#y:t) (_: squash (y == (match x with A b -> A (not b)))) : t = y

let f_t (x:t) : t = _ by (apply (`sel_t (`#(binding_to_term (nth_var 0)))); trefl ())
