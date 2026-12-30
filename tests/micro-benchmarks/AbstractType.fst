module AbstractType

(* A type with no definition used to be assumed, whatever its kind. *)

[@@expect_failure [42]]
type pf : squash False

[@@expect_failure [42]]
type pf_arrow : unit -> Lemma False

[@@expect_failure [42]]
type t

[@@expect_failure [42]]
type t_kind (a:Type) : eqtype

assume type t_assumed : Type0

(* An interface may leave out the definition, since it must be given here. *)
type t_interface = int

let t_interface_is_int (x:t_interface) : int = x
