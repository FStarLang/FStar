module NBELocalLetRec

(* NBE read back an unreduced local [let rec] with the sort of its bound
name unreduced but its [lbtyp] reduced, so [q] and [pack_ln (inspect_ln q)]
differed under [subst_term], and [False] was provable. *)

open FStar.Stubs.Reflection.Types
open FStar.Stubs.Reflection.V2.Data
open FStar.Stubs.Reflection.V2.Builtins
module T = FStar.Tactics.V2

let myid (a:Type) = a

let q : term = _ by (
  let t = quote (let rec f (x:myid nat) : Tot nat (decreases x) = if x = 0 then 0 else f (x - 1) in f) in
  let t = T.norm_term [nbe; delta] t in
  T.exact (quote t))

let s : subst_t = [UN 99 (pack_universe Uv_Zero)]

let is_app_sort (t:term) : bool =
  match inspect_ln t with
  | Tv_Let _ _ b _ _ ->
    (match inspect_ln (inspect_binder b).sort with
     | Tv_Arrow b' _ -> Tv_App? (inspect_ln (inspect_binder b').sort)
     | _ -> false)
  | _ -> false

[@@expect_failure [19]]
let boom () : Lemma False =
  assert_norm (is_app_sort (subst_term s q) = false);
  assert_norm (is_app_sort (subst_term s (pack_ln (inspect_ln q))) = true);
  FStar.Classical.forall_intro inspect_pack_inv;
  FStar.Classical.forall_intro inspect_pack_binder;
  assert (pack_ln (inspect_ln q) == q)

let _ = assert_norm (is_app_sort (subst_term s q) = is_app_sort (subst_term s (pack_ln (inspect_ln q))))
