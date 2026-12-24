module ReflectionPushNamedv

open FStar.Stubs.Reflection.Types
open FStar.Stubs.Reflection.V2.Data
open FStar.Stubs.Reflection.V2.Builtins
module T = FStar.Tactics.V2

(* mkv (`1) == mkv (`int), as the sort is sealed, but vars_of_env returns
   the sort push_namedv stored: only tactics may compute push_namedv. *)

let mkv (s:term) : namedv =
  pack_namedv { uniq = 7; sort = FStar.Sealed.seal s; ppname = FStar.Sealed.seal "z" }

let rec has_fvar_sort7 (l:list binding) : bool =
  match l with
  | [] -> false
  | b :: tl -> (b.uniq = 7 && Tv_FVar? (inspect_ln b.sort)) || has_fvar_sort7 tl

let sk (e:env) (s:term) : bool = has_fvar_sort7 (vars_of_env (push_namedv e (mkv s)))

[@@expect_failure [228]]
let lem () : Lemma (exists (e:env). sk e (`1) == false /\ sk e (`int) == true) =
  assert (exists (e:env). sk e (`1) == false /\ sk e (`int) == true) by (
    let e = T.cur_env () in
    T.witness (quote e);
    T.norm [delta; zeta; iota; primops];
    T.trivial ())

(* The same in NBE, which also has the tactic steps. *)
[@@expect_failure [228]]
let lem_nbe () : Lemma (exists (e:env). sk e (`1) == false /\ sk e (`int) == true) =
  assert (exists (e:env). sk e (`1) == false /\ sk e (`int) == true) by (
    let e = T.cur_env () in
    T.witness (quote e);
    T.norm [nbe; delta; zeta; iota; primops];
    T.trivial ())

(* A tactic still computes push_namedv. *)
let _ = assert True by (if not (sk (T.cur_env ()) (`int)) then T.fail "push_namedv")
