module AnonymousFieldShadow

(* The anonymous field of Mk is named _0, like the parameter. Both got the
   SMT projector Mk_@_0, so F* proved that the field equals the parameter. *)
[@@expect_failure [314]]
type r (_0:bool) = | Mk of bool

(* With another name for the parameter, the field is not equated with it. *)
type s (b:bool) = | MkS of bool

let get (#b:bool) (v:s b) : bool = match v with MkS c -> c

[@@expect_failure [19]]
let lem (b:bool) (v:s b) : Lemma (get v == b) = ()

(* Named fields are unaffected. *)
type t (_0:bool) = | MkT : _1:bool -> t _0
