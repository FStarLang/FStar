module ReflectionViews

(* The inspect/pack lemmas are assumed, and the normalizer evaluates the
   functions. So the lemmas must not be stated for views where they are false,
   and the functions must not crash. *)

open FStar.Stubs.Reflection.Types
open FStar.Stubs.Reflection.V2.Builtins
open FStar.Stubs.Reflection.V2.Data

module T = FStar.Tactics.V2

(* #4478: these views are not represented exactly. *)

let int_fv : fv = pack_fv ["Prims"; "int"]

[@@expect_failure [19]]
let empty_uinst () = inspect_pack_inv (Tv_UInst int_fv [])

[@@expect_failure [19]]
let unsupp () = inspect_pack_inv Tv_Unsupp

[@@expect_failure [19]]
let uvar (n:nat) (u:ctx_uvar_and_subst) = inspect_pack_inv (Tv_Uvar n u)

[@@expect_failure [19]]
let empty_uinst_denotation () = FStar.Reflection.TermSpec.denote_pack_uinst int_fv []

(* #4480: a packed inductive is a bundle, which has no view. *)

let ty : term = pack_ln (Tv_Type (pack_universe Uv_Zero))
let ind : sigelt_view = Sg_Inductive ["ReflectionViews"; "i"] [] [] ty []

let _ = assert_norm (Unk? (inspect_sigelt (pack_sigelt ind)))

[@@expect_failure [19]]
let inductive () = inspect_pack_sigelt ind

(* #4483: constants without a view. *)

let head (t:term) : term =
  match inspect_ln t with
  | Tv_App h _ -> h
  | _ -> t

#push-options "--warn_error -291"
let _ = assert_norm (Tv_Unsupp? (inspect_ln (`Effect)))
let _ = assert_norm (Tv_Unsupp? (inspect_ln (head (`(range_of 0)))))
let _ = assert_norm (Tv_Unsupp? (inspect_ln (head (head (`(set_range_of 0 FStar.Range.range_0))))))
#pop-options

(* All names round trip, also those that can not be written in the source. *)

let _ = assert_norm (inspect_fv (pack_fv []) == [])
let _ = assert_norm (inspect_fv (pack_fv [""]) == [""])
let _ = assert_norm (inspect_fv (pack_fv ["a"; ""]) == ["a"; ""])
let _ = assert_norm (inspect_fv (pack_fv ["\\"]) == ["\\"])
let _ = assert_norm (inspect_fv (pack_fv ["a.b"; "c"]) == ["a.b"; "c"])

let dotted_same () =
  assert (pack_ln (Tv_FVar (pack_fv ["a.b"; "c"])) == pack_ln (Tv_FVar (pack_fv ["a.b"; "c"])))
    by (T.norm []; T.trefl ())

(* Different names are different [fv]s. *)

[@@expect_failure [228]]
let dotted () =
  assert (pack_ln (Tv_FVar (pack_fv ["a.b"; "c"])) == pack_ln (Tv_FVar (pack_fv ["a"; "b"; "c"])))
    by (T.norm []; T.trefl ())

[@@expect_failure [228]]
let leading_empty () =
  assert (pack_ln (Tv_FVar (pack_fv [""; "a"])) == pack_ln (Tv_FVar (pack_fv ["a"])))
    by (T.norm []; T.trefl ())

[@@expect_failure [228]]
let backslash () =
  assert (pack_ln (Tv_FVar (pack_fv ["a\\.b"])) == pack_ln (Tv_FVar (pack_fv ["a\\"; "b"])))
    by (T.norm []; T.trefl ())

[@@expect_failure [228]]
let empty () =
  assert (pack_ln (Tv_FVar (pack_fv [])) == pack_ln (Tv_FVar (pack_fv ["\\"])))
    by (T.norm []; T.trefl ())

(* Universe names have ranges, which [univ_eq] ignores. *)

open FStar.Reflection.TermSpec

let univ_eq_is_same_denotation (u1 u2 : universe)
  : Lemma (requires FStar.Reflection.TermEq.univ_eq u1 u2)
          (ensures denote_universe u1 == denote_universe u2)
  = ()

[@@expect_failure [19]]
let univ_eq_is_not_equality (u1 u2 : universe)
  : Lemma (requires FStar.Reflection.TermEq.univ_eq u1 u2)
          (ensures u1 == u2)
  = ()

(* Unsupported terms have different denotations. Otherwise typing one of them
   would type all of them, no matter what they contain. *)

[@@expect_failure [19]]
let unsupp_denotation (a b : term)
  : Lemma (requires Tv_Unsupp? (inspect_ln a) /\ Tv_Unsupp? (inspect_ln b))
          (ensures denote_term a == denote_term b)
  = ()
