module MatchStuckPrimitive
open FStar.Tactics.V2

(* A match on a stuck `set_range_of` or `reify` must not take the `_` branch. *)

let isn (x:option bool) : bool = match x with | None -> true | _ -> false

let range_ok (r:range) : Lemma (isn (set_range_of None r) == true) = ()

[@@expect_failure [228]]
let range_bad (r:range) : Lemma (isn (set_range_of None r) == false) =
  assert (isn (set_range_of None r) == false) by (norm [delta_only [`%isn]; iota]; trefl ())

let repr (a:Type) : Type = option a
let return (a:Type) (x:a) : repr a = Some x
let bind (a b:Type) (m:repr a) (k:a -> repr b) : repr b = match m with | None -> None | Some x -> k x
total reifiable reflectable effect { M with { repr; return; bind } }
let lift (a:Type) (f:unit -> Tot a) : repr a = Some (f ())
sub_effect Tot ~> M = lift

let e () : M bool = M?.reflect None

let reify_ok () : Lemma (isn (reify (e ())) == true) = assert_norm (isn (reify (e ())) == true)

[@@expect_failure [228]]
let reify_bad () : Lemma (isn (reify (e ())) == false) =
  assert (isn (reify (e ())) == false) by (norm [delta_only [`%isn]; iota]; trefl ())
