module SubstNegativeIndex

(* [subst_term] with an [NM] or [UD] of negative index must not produce a
   bound variable of negative index: [inspect_bv] and [inspect_universe]
   expose that index as a [nat]. *)

open FStar.Stubs.Syntax.Syntax
open FStar.Reflection.V2

let x : namedv = pack_namedv { uniq = 5; sort = FStar.Sealed.seal (`int); ppname = as_ppname "x" }

let bvar_index (s : subst_t) : int =
  match inspect_ln (subst_term s (pack_ln (Tv_Var x))) with
  | Tv_BVar b -> (inspect_bv b).index
  | _ -> 42

[@@expect_failure [19]]
let neg_nm () : Lemma False =
  assert_norm (bvar_index [NM x (-1)] < 0)

let nm_negative_is_noop () : Lemma (bvar_index [NM x (-1)] == 42) =
  assert_norm (bvar_index [NM x (-1)] == 42)

let nm_closes () : Lemma (bvar_index [NM x 3] == 3) =
  assert_norm (bvar_index [NM x 3] == 3)

let u : univ_name = pack_ident ("u", FStar.Range.mk_range "u" 1 0 1 0)

let ubvar_index (s : subst_t) : int =
  match inspect_ln (subst_term s (pack_ln (Tv_Type (pack_universe (Uv_Name u))))) with
  | Tv_Type v -> (match inspect_universe v with Uv_BVar n -> n | _ -> 42)
  | _ -> 42

[@@expect_failure [19]]
let neg_ud () : Lemma False =
  assert_norm (ubvar_index [UD u (-1)] < 0)

let ud_closes () : Lemma (ubvar_index [UD u 2] == 2) =
  assert_norm (ubvar_index [UD u 2] == 2)
