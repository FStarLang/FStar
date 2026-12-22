module CoreQuotedUvar

open FStar.Tactics.V2

(* [inspect_ln] does not look through a solved uvar, so Core must not
   identify a quotation of a solved uvar with a quotation of its solution. *)

let r (q:term) : Type0 =
  match inspect_ln q with
  | FStar.Stubs.Reflection.V2.Data.Tv_Uvar _ _ -> unit
  | _ -> squash False

let elim (x: r (`int)) : squash False = x

[@@expect_failure [19]]
let lemma_false () : Lemma False =
  assert False by (
    let tu = uvar_env (cur_env ()) (Some (`Type0)) in
    let q = quote tu in
    unshelve tu; exact (`int);
    exact (`(elim (() <: r (`#q)))))

(* A quotation of the solved uvar is still equal to itself. *)
let lemma_ok () : Lemma True =
  assert True by (
    let tu = uvar_env (cur_env ()) (Some (`Type0)) in
    let q = quote tu in
    unshelve tu; exact (`int);
    exact (`((fun (x : r (`#q)) -> ()) (() <: r (`#q)))))
