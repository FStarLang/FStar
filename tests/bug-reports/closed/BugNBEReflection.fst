module BugNBEReflection

(* Evaluating the reflection API with NBE must give the same results as the
   normal normalizer. *)

open FStar.Stubs.Reflection.Types
open FStar.Stubs.Reflection.V2.Data
open FStar.Stubs.Reflection.V2.Builtins

module T = FStar.Tactics.V2

let nbe () : T.Tac unit =
  T.norm [nbe; delta; primops; iota; zeta];
  T.trefl ()

(* The view of a computation ascription was [Tv_AscribedT], proving False. *)
let is_asc_c (t:term) : bool = Tv_AscribedC? (inspect_ln t)

let asc_c () : Lemma (is_asc_c (`(1 <: Tot int)) == true) =
  assert (is_asc_c (`(1 <: Tot int)) == true) by (nbe ())

[@@expect_failure [228]]
let asc_c_bad () : Lemma (Tv_AscribedT? (inspect_ln (`(1 <: Tot int))) == true) =
  assert (Tv_AscribedT? (inspect_ln (`(1 <: Tot int))) == true) by (nbe ())

(* The rest was stuck, or crashed. *)
let repack (t:term) : term_view = inspect_ln (pack_ln (inspect_ln t))

let asc_c_repack () =
  assert (Tv_AscribedC? (repack (`(1 <: Tot int)))) by (nbe ())

let asc_t_repack () =
  assert (Tv_AscribedT? (repack (`(1 <: int)))) by (nbe ())

let uinst (fv:fv) (us:universes) : term_view = inspect_ln (pack_ln (Tv_UInst fv us))

let uinst_repack () =
  assert (match uinst (pack_fv ["a"; "b"]) [pack_universe Uv_Zero] with
          | Tv_UInst fv [_] -> inspect_fv fv = ["a"; "b"]
          | _ -> false) by (nbe ())

let uinst_empty () =
  assert (match uinst (pack_fv ["a"; "b"]) [] with
          | Tv_FVar fv -> inspect_fv fv = ["a"; "b"]
          | _ -> false) by (nbe ())

let var_view () : namedv_view =
  { uniq = 42; sort = FStar.Sealed.seal (`int); ppname = FStar.Sealed.seal "x" }

let var () =
  assert (match inspect_ln (pack_ln (Tv_Var (pack_namedv (var_view ())))) with
          | Tv_Var v -> (inspect_namedv v).uniq = 42
          | _ -> false) by (nbe ())

let bvar () =
  assert (match inspect_ln (pack_ln (Tv_BVar (pack_bv
                  { index = 3; sort = FStar.Sealed.seal (`int); ppname = FStar.Sealed.seal "x" }))) with
          | Tv_BVar v -> (inspect_bv v).index = 3
          | _ -> false) by (nbe ())

let char_const () =
  assert (match repack (`'a') with
          | Tv_Const (C_Char 'a') -> true
          | _ -> false) by (nbe ())

let real_const () =
  assert (Tv_Const? (repack (`1.5R))) by (nbe ())

let lb () =
  assert (inspect_fv (inspect_lb (pack_lb
            { lb_fv = pack_fv ["a"; "b"]; lb_us = []; lb_typ = (`int); lb_def = (`1) })).lb_fv
          = ["a"; "b"]) by (nbe ())

let is_one (t:term) : bool =
  match inspect_ln t with
  | Tv_Const (C_Int 1 _) -> true
  | _ -> false

let subst_dt () =
  assert (is_one (subst_term [DT 0 (`1)] (pack_ln (Tv_BVar (pack_bv
            { index = 0; sort = FStar.Sealed.seal (`int); ppname = FStar.Sealed.seal "x" })))))
    by (nbe ())
