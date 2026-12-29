module UvarEnvContext

open FStar.Tactics.V2

(* A uvar created with [uvar_env] in an env that re-binds a variable of the
   goal (same uniq) at another type, then used to solve the goal: the type of
   the variable in the goal must be a subtype of the one the uvar assumes. *)
let rebind (t:term) : Tac unit =
  let b = forall_intro () in
  let nv = FStar.Stubs.Reflection.V2.Builtins.pack_namedv { uniq = b.uniq; ppname = b.ppname; sort = seal t } in
  let e = push_namedv (cur_env ()) nv in
  let u = uvar_env e (Some (cur_goal ())) in
  exact u;
  unshelve u;
  smt ()

(* [int] is not a subtype of [nat]: the goal is false. *)
[@@expect_failure [19]]
let bad () : Lemma (forall (a:int). a >= 0) =
  assert (forall (a:int). a >= 0) by (rebind (`nat))

(* [nat] is a subtype of [int]: fine. *)
let ok () : Lemma (forall (a:nat). a + 0 == a) =
  assert (forall (a:nat). a + 0 == a) by (rebind (`int))
