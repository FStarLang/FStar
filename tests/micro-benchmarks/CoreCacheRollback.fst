module CoreCacheRollback

(* A guard that Core proves inside a tactic [try] is cached with a context
   mentioning the uvars solved there. When the [try] fails, its uvar
   solutions are rolled back, so the cached guard must be dropped too: here,
   [p 1] was proven from [x : squash (p 1)], and [x]'s type is a uvar again
   after the rollback. *)

open FStar.Tactics.V2

let p (n:int) : prop = n == 2

let k (q:prop) (a:Type) (f: a -> squash q) (w:a) : squash q = f w

let attempt (q:term) : Tac unit =
  apply (`(k (`#q) _));
  let x = intro () in
  let sq = `(squash (`#q)) in
  (try (
    let _ = unify x.sort sq in
    let g = cur_env () in
    let _ = with_policy SMTSync (fun () -> core_check_term g (`()) sq E_Total) in
    fail "rollback")
   with _ -> ());
  exact_with_ref (`());
  exact (`())

[@@expect_failure [19]]
let bad () : Lemma (p 1) =
  assert (p 1) by (attempt (`(p 1)))

(* A correct variant: [p 2] holds, so the guard is proven again. *)
let ok () : Lemma (p 2) =
  assert (p 2) by (attempt (`(p 2)))
