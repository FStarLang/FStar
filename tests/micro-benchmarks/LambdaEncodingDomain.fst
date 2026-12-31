module LambdaEncodingDomain

open FStar.Tactics.V2

(* The two functions agree on nat, but not on -1. *)
let f (x:int) : int = if x >= 0 then x else 0 - x

let e : equals #(nat -> int) (fun (x:nat) -> f x) (fun (x:nat) -> x) = Refl

let app (h:nat -> int) (x:nat) : int = h x

[@@expect_failure [19]]
let outside_domain (y:int{y == -1}) : Lemma False =
  let Refl = e in
  let b = y >= 0 && app (fun (x:nat) -> f x) y = app (fun (x:nat) -> x) y in
  assert (b == b)

let on_domain (y:nat) : Lemma (app (fun (x:nat) -> f x) y == y) = ()

let twice (#a:Type) (h:a -> a) (x:a) : a = h (h x)
let twice_succ (y:int) : Lemma (twice (fun (x:int) -> x + 1) y == y + 2) = ()

(* The same for top-level functions. *)
let abs (x:nat) : int = if x >= 0 then x else 0 - x
let same (x:nat) : int = x

unfold let abs_u (x:nat) : int = if x >= 0 then x else 0 - x
unfold let same_u (x:nat) : int = x

let e_u : equals #(nat -> int) abs_u same_u = Refl

let abs_eq () : Lemma (abs == abs_u) =
  assert (abs == abs_u) by (norm [delta_only [`%abs; `%abs_u]]; trefl ())
let same_eq () : Lemma (same == same_u) =
  assert (same == same_u) by (norm [delta_only [`%same; `%same_u]]; trefl ())

[@@expect_failure [19]]
let outside_domain_top (y:int{y == -1}) : Lemma False =
  let Refl = e_u in
  abs_eq (); same_eq ();
  assert (abs == same);
  let b = y >= 0 && abs y = same y in
  assert (b == b)
