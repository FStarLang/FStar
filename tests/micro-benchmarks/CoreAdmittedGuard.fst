module CoreAdmittedGuard

open FStar.Tactics.V2

(* The tactics of [f] and [h] run while a term is elaborated, where guards are
   admitted: Core must not cache their guard [x > 0] as proven. *)

let last_var () : Tac term =
  match List.Tot.rev (cur_vars ()) with
  | x :: _ -> binding_to_term x
  | _ -> fail "no variable"

let force_guard () : Tac unit =
  let x = last_var () in
  let g = cur_env () in
  let _ = with_policy Force (fun () ->
    core_check_term g (`()) (`(squash (b2t ((`#x) > 0)))) E_Total) in
  exact (`())

(* Solves [?u () == ()], where [?u ()] has the guard [x > 0]. *)
let trefl_guard () : Tac unit =
  let x = last_var () in
  let g = cur_env () in
  let u = uvar_env g (Some (`(squash (b2t ((`#x) > 0)) -> unit))) in
  unshelve (uvar_env g (Some (`(squash ((`#u) () == ())))));
  trefl ();
  exact (`())

let f (#[force_guard ()] y:unit) : unit = ()
let h (#[trefl_guard ()] y:unit) : unit = ()

let elab_then_exact (tm:term) : Tac unit =
  let t = cur_goal () in
  let g = cur_env () in
  let _ = tc_term g (`(let _ : unit = (`#tm) in ())) in
  exact (`(() <: (`#t)))

[@@expect_failure [19]]
let bad_force (x:int) : Lemma (x > 0) =
  assert (x > 0) by (elab_then_exact (`f))

[@@expect_failure [19]]
let bad_trefl (x:int) : Lemma (x > 0) =
  assert (x > 0) by (elab_then_exact (`h))

let good_force (x:int) : Lemma (requires x > 1) (ensures x > 0) =
  assert (x > 0) by (elab_then_exact (`f))

let good_trefl (x:int) : Lemma (requires x > 1) (ensures x > 0) =
  assert (x > 0) by (elab_then_exact (`h))
