module TcImplicits

open FStar.Tactics.V2

let p (h:squash False) : Type0 = unit
let mk (#h:squash False) () : p h = ()

(* The type of [mk ()] mentions its implicit [#h], which nobody proved. *)
[@@expect_failure [19]]
let tc_squash () : Lemma False =
  assert False by (
    match collect_app (tc (cur_env ()) (`(mk ()))) with
    | _, [h, _] -> exact (`(id #(squash False) (`#h)))
    | _ -> fail "")

type void =
let absurd (#v:void) () : squash False = match v with

(* Same, with an implicit that is not a [squash]. *)
[@@expect_failure [217]]
let norm_term_void () : Lemma False =
  assert False by (exact (norm_term [] (`(absurd ()))))

let half (x:int) : Pure int (requires x % 2 == 0) (ensures fun _ -> True) = x / 2

let norm_term_ok (x:int{x % 4 == 0}) : int =
  _ by (exact (norm_term [] (`(half (`#(quote x))))))

(* A query does not have to prove the precondition. *)
let tc_ok () =
  assert True by (
    let _ = tc (cur_env ()) (`[half 3]) in
    trivial ();
    qed ())
