module ReflectionUnivUvarSubst

(* [subst_term] and [inspect_ln] are pure, so what they return for a term
   must not change when a universe uvar in it is solved. Substituting into
   [Type u#?u] used to look up the solution of ?u. *)

open FStar.Tactics.V2
module RB = FStar.Stubs.Reflection.V2.Builtins
module RD = FStar.Stubs.Reflection.V2.Data

let subst_univ_zero (t:term) : bool =
  match RB.inspect_ln (RB.subst_term [DT 7 (`1)] t) with
  | RD.Tv_Type u -> RD.Uv_Zero? (RB.inspect_universe u)
  | _ -> false

let prove (p:term) : Tac unit =
  let _ = tcut p in
  flip ();
  norm [delta; primops; iota; zeta];
  trivial ()

[@@expect_failure [228]]
let subst_univ_uvar () : Lemma False =
  assert False by (
    let t = fresh_universe_uvar () in
    let qt = quote t in
    prove (`(subst_univ_zero (`#qt) == false));
    guard (unify t (`Type0));
    prove (`(subst_univ_zero (`#qt) == true));
    smt ())

(* The universe is still seen as a uvar once it is solved. *)
let subst_univ_uvar_stable () : Lemma True =
  assert True by (
    let t = fresh_universe_uvar () in
    let qt = quote t in
    prove (`(subst_univ_zero (`#qt) == false));
    guard (unify t (`Type0));
    prove (`(subst_univ_zero (`#qt) == false));
    trivial ())
