module PackLnRange

(* The view of a variable keeps no range, so packing it proves equal values
   with different ranges. [pack_ln] must not show them to [range_of_term]. *)

open FStar.Stubs.Reflection.Types
open FStar.Stubs.Reflection.V2.Data
open FStar.Stubs.Reflection.V2.Builtins
module R = FStar.Range

let line (t:term) : int =
  let (_, l, _, _, _) = R.explode (range_of_term t) in l

let body (t:term) : term_view =
  match inspect_ln t with
  | Tv_Abs _ b -> inspect_ln b
  | _ -> Tv_Unknown

(* bv *)
let b1 = body (`(fun (x:int) -> x))
let b2 = match b1 with Tv_BVar v -> Tv_BVar (pack_bv (inspect_bv v)) | _ -> Tv_Unknown

let _ = assert_norm (Tv_BVar? b1 /\ b1 == b2)
[@@expect_failure [19]]
let _ = assert_norm (line (pack_ln b1) <> line (pack_ln b2))
let _ = assert_norm (line (pack_ln b1) == line (pack_ln b2))

(* namedv *)
let x = pack_namedv { uniq = 42; sort = seal (`int); ppname = seal "x" }
let open_body (t:term) : term_view =
  match inspect_ln t with
  | Tv_Abs _ b -> inspect_ln (subst_term [DB 0 x] b)
  | _ -> Tv_Unknown

let n1 = open_body (`(fun (x:int) -> x))
let n2 = match n1 with Tv_Var v -> Tv_Var (pack_namedv (inspect_namedv v)) | _ -> Tv_Unknown

let _ = assert_norm (Tv_Var? n1 /\ n1 == n2)
[@@expect_failure [19]]
let _ = assert_norm (line (pack_ln n1) <> line (pack_ln n2))
let _ = assert_norm (line (pack_ln n1) == line (pack_ln n2))

(* fv *)
let f1 = inspect_ln (`Prims.int)
let f2 = match f1 with Tv_FVar v -> Tv_FVar (pack_fv (inspect_fv v)) | _ -> Tv_Unknown

let _ = assert_norm (Tv_FVar? f1 /\ f1 == f2)
[@@expect_failure [19]]
let _ = assert_norm (line (pack_ln f1) <> line (pack_ln f2))
let _ = assert_norm (line (pack_ln f1) == line (pack_ln f2))
