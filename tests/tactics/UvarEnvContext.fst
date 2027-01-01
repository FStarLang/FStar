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

open FStar.Stubs.Syntax.Syntax { subst_t, NT }
open FStar.Stubs.Reflection.V2.Builtins { subst_term }

(* A uvar created under a hypothesis [h : squash p], then used to solve a goal
   without it, after the substitution [s h]: it must replace [h] by a proof. *)
let with_hyp (p:term) (s:_ -> subst_t) : Tac unit =
  let h = FStar.Stubs.Reflection.V2.Builtins.pack_namedv { uniq = fresh (); ppname = seal "h"; sort = seal (`squash (`#p)) } in
  let u = uvar_env (push_namedv (cur_env ()) h) (Some (cur_goal ())) in
  apply (`(id (`#(subst_term (s h) u))));
  unshelve u;
  smt ()

(* [h] is not in scope in the goal. *)
[@@expect_failure [12]]
let bad_scope () : Lemma False =
  assert False by (with_hyp (`False) (fun _ -> []))

(* [()] does not prove [False]. *)
[@@expect_failure [19]]
let bad_subst () : Lemma False =
  assert False by (with_hyp (`False) (fun h -> [NT h (`())]))

(* [()] proves [1 + 1 == 2]: fine. *)
let ok_subst () : Lemma (1 + 1 == 2) =
  assert (1 + 1 == 2) by (with_hyp (`(1 + 1 == 2)) (fun h -> [NT h (`())]))
