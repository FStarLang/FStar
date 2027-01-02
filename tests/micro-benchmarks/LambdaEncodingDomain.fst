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

(* Likewise for universe-polymorphic functions, whether equated before or after
   their type argument, ... *)
let pf (#a:Type u#a) (d:a) (x:nat) : int = if x >= 0 then x else 0 - x
let pg (#a:Type u#a) (d:a) (x:nat) : int = x

[@@expect_failure [19]]
let outside_domain_poly (#a:Type u#a) (d:a) (y:int{y == -1})
  : Lemma (requires pf d == pg d) (ensures False) =
  let b = y >= 0 && pf d y = pg d y in
  assert (b == b)

[@@expect_failure [19]]
let outside_domain_poly' (#a:Type u#a) (d:a) (y:int{y == -1})
  : Lemma (requires pf #a == pg #a) (ensures False) =
  let b = y >= 0 && pf d y = pg d y in
  assert (b == b)

(* ... for functions with a precondition, ... *)
let prf (x:int) : Pure int (requires x >= 0) (ensures fun _ -> True) = if x >= 0 then x else 0 - x
let prg (x:int) : Pure int (requires x >= 0) (ensures fun _ -> True) = x

[@@expect_failure [19]]
let outside_domain_pre (y:int{y == -1}) : Lemma (requires prf == prg) (ensures False) =
  let b = y >= 0 && prf y = prg y in
  assert (b == b)

(* ... and for functions applied to more arguments than they are defined with. *)
let cf (x:nat) : int -> int = if x >= 0 then (fun _ -> x) else (fun _ -> 0 - x)
let cg (x:nat) : int -> int = fun _ -> x

[@@expect_failure [19]]
let outside_domain_over (y:int{y == -1}) : Lemma (requires cf == cg) (ensures False) =
  let b = y >= 0 && cf y 3 = cg y 3 in
  assert (b == b)

let app_poly (#a:Type u#a) (k:a -> nat -> int) (d:a) (y:nat) : int = k d y
let on_domain_poly (#a:Type u#a) (d:a) (y:nat) : Lemma (app_poly pf d y == y) = ()

(* A full application unfolds without having to prove that its arguments are
   well-typed again, also if its result is applied further.  Here, the
   refinement types in [snd_bij] and in [left_snd_bij] are different symbols. *)
open FStar.Bijection
let snd_bij (#a #b:Type) (x:a) : (b =~ (xy:(a & b){x == fst xy})) = {
  right = (fun y -> ((x, y) <: (xy:(a & b){x == fst xy})));
  left = (fun xy -> snd xy);
  right_left = (fun _ -> ());
  left_right = (fun _ -> ());
}
let left_snd_bij (#a #b:Type0) (x:a) (xy:(a & b){x == fst xy})
  : Lemma ((snd_bij x).left xy == xy._2) = ()

(* Likewise, the type of [mk_pair x y] and the one [first] is applied at mention
   two different lambdas. *)
let first (#a:Type) (#b:a -> Type) (x:dtuple2 a b) : a = match x with | (|y, _|) -> y
let mk_pair (#a #b:Type) (x:a) (y:b) : dtuple2 a (fun _ -> b) = (|x, y|)
let first_mk_pair (#a #b:Type0) (x:a) (y:b) : Lemma (first (mk_pair x y) == x) = ()
