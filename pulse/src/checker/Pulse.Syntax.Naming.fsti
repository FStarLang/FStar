(*
   Copyright 2023 Microsoft Research

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CORT.NDITIONS OF ANY KIRT.ND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
*)

module Pulse.Syntax.Naming

open FStar.List.Tot
open Pulse.Syntax.Base
open Pulse.Common

module L = FStar.List.Tot

module RT = FStar.Reflection.Typing
module R = FStar.Reflection.V2
module RU = Pulse.RuntimeUtils
module U = Pulse.Syntax.Pure

(* Use these operators to abbreviate. But keep in mind
   the shape of the expressions, even if ++ is assoc,
   can affect the proofs. *)
unfold private let (++) (#a : eqtype) (s1 s2 : Set.set a) : Set.set a = Set.union s1 s2
unfold private let empty #a = Set.empty #a

(* ------------------------------------------------------------------------- *)
(* Host-term free variables and local-nameless predicate.
   After the term_spec re-index, FStar.Reflection.Typing's concrete
   freevars/ln' were deleted (their spec analogues freevars_spec/ln_spec' are
   GTot because term_spec is erasable). Pulse's checker uses these at RUNTIME
   (freshness checks etc.), so we reintroduce Tot structural recursions over the
   concrete reflection term here, mirroring the old RT definitions. *)
let rec r_freevars (e:R.term)
  : FStar.Set.set var
  = match R.inspect_ln e with
    | R.Tv_Uvar _ _ -> Set.complement Set.empty
    | R.Tv_UInst _ _
    | R.Tv_FVar _
    | R.Tv_Type _
    | R.Tv_Const _
    | R.Tv_Unknown
    | R.Tv_BVar _ -> Set.empty
    | R.Tv_Unsupp ->
      L.fold_right (fun x s -> Set.union (Set.singleton x) s)
                   (Pulse.RuntimeUtils.free_vars e) Set.empty
    | R.Tv_Var x -> Set.singleton (RT.namedv_uniq x)
    | R.Tv_App e1 (e2, _) ->
      Set.union (r_freevars e1) (r_freevars e2)
    | R.Tv_Abs b body ->
      Set.union (r_freevars_binder b) (r_freevars body)
    | R.Tv_Arrow b c ->
      Set.union (r_freevars_binder b) (r_freevars_comp c)
    | R.Tv_Refine b f ->
      r_freevars (RT.binder_sort b) `Set.union`
      r_freevars f
    | R.Tv_Let recf attrs b def body ->
      r_freevars_terms attrs `Set.union`
      r_freevars (RT.binder_sort b) `Set.union`
      r_freevars def `Set.union`
      r_freevars body
    | R.Tv_Match scr ret brs ->
      r_freevars scr `Set.union`
      r_freevars_opt ret r_freevars_match_returns `Set.union`
      r_freevars_branches brs
    | R.Tv_AscribedT e t tac b ->
      r_freevars e `Set.union`
      r_freevars t `Set.union`
      r_freevars_opt tac r_freevars
    | R.Tv_AscribedC e c tac b ->
      r_freevars e `Set.union`
      r_freevars_comp c `Set.union`
      r_freevars_opt tac r_freevars

and r_freevars_opt (#a:Type0) (o:option a) (f: (x:a { x << o } -> FStar.Set.set var))
  : FStar.Set.set var
  = match o with
    | None -> Set.empty
    | Some x -> f x

and r_freevars_comp (c:R.comp)
  : FStar.Set.set var
  = let cv = R.inspect_comp c in
    r_freevars cv.R.result_typ `Set.union`
    r_freevars_flags cv.R.flags

and r_freevars_flags (fs:list R.cflag)
  : FStar.Set.set var
  = match fs with
    | [] -> Set.empty
    | f::fs -> r_freevars_flag f `Set.union` r_freevars_flags fs

and r_freevars_flag (f:R.cflag)
  : FStar.Set.set var
  = match f with
    | R.SMTPAT t -> r_freevars t
    | R.DECREASES (R.Decreases_lex ts) -> r_freevars_terms ts
    | R.DECREASES (R.Decreases_wf rel e) -> r_freevars rel `Set.union` r_freevars e

and r_freevars_args (ts:list R.argv)
  : FStar.Set.set var
  = match ts with
    | [] -> Set.empty
    | (t,q)::ts ->
      r_freevars t `Set.union`
      r_freevars_args ts

and r_freevars_terms (ts:list R.term)
  : FStar.Set.set var
  = match ts with
    | [] -> Set.empty
    | t::ts ->
      r_freevars t `Set.union`
      r_freevars_terms ts

and r_freevars_binder (b:R.binder)
  : Tot (Set.set var) (decreases b)
  = let bndr = R.inspect_binder b in
    r_freevars bndr.sort `Set.union`
    r_freevars_terms bndr.attrs

and r_freevars_pattern (p:R.pattern)
  : Tot (Set.set var) (decreases p)
  = match p with
    | R.Pat_Constant _ -> Set.empty
    | R.Pat_Cons head univs subpats ->
      r_freevars_patterns subpats
    | R.Pat_Var bv s -> Set.empty
    | R.Pat_Dot_Term topt ->
      r_freevars_opt topt r_freevars

and r_freevars_patterns (ps:list (R.pattern & bool))
  : Tot (Set.set var) (decreases ps)
  = match ps with
    | [] -> Set.empty
    | (p, b)::ps ->
      r_freevars_pattern p `Set.union`
      r_freevars_patterns ps

and r_freevars_branch (br:R.branch)
  : Tot (Set.set var) (decreases br)
  = let p, t = br in
    r_freevars_pattern p `Set.union`
    r_freevars t

and r_freevars_branches (brs:list R.branch)
  : Tot (Set.set var) (decreases brs)
  = match brs with
    | [] -> Set.empty
    | hd::tl -> r_freevars_branch hd `Set.union` r_freevars_branches tl

and r_freevars_match_returns (m:R.match_returns_ascription)
  : Tot (Set.set var) (decreases m)
  = let b, (ret, as_, eq) = m in
    let b = r_freevars_binder b in
    let ret =
      match ret with
      | Inl t -> r_freevars t
      | Inr c -> r_freevars_comp c
    in
    let as_ = r_freevars_opt as_ r_freevars in
    b `Set.union` ret `Set.union` as_

let rec r_ln' (e:R.term) (n:int)
  : Tot bool (decreases e)
  = match R.inspect_ln e with
    | R.Tv_UInst _ _
    | R.Tv_FVar _
    | R.Tv_Type _
    | R.Tv_Const _
    | R.Tv_Unknown
    | R.Tv_Unsupp
    | R.Tv_Var _ -> true
    | R.Tv_BVar m -> RT.bv_index m <= n
    | R.Tv_App e1 (e2, _) -> r_ln' e1 n && r_ln' e2 n
    | R.Tv_Abs b body ->
      r_ln'_binder b n &&
      r_ln' body (n + 1)
    | R.Tv_Arrow b c ->
      r_ln'_binder b n &&
      r_ln'_comp c (n + 1)
    | R.Tv_Refine b f ->
      r_ln'_binder b n &&
      r_ln' f (n + 1)
    | R.Tv_Uvar _ _ -> false
    | R.Tv_Let recf attrs b def body ->
      r_ln'_terms attrs n &&
      r_ln'_binder b n &&
      (if recf then r_ln' def (n + 1) else r_ln' def n) &&
      r_ln' body (n + 1)
    | R.Tv_Match scr ret brs ->
      r_ln' scr n &&
      (match ret with
       | None -> true
       | Some m -> r_ln'_match_returns m n) &&
      r_ln'_branches brs n
    | R.Tv_AscribedT e t tac b ->
      r_ln' e n &&
      r_ln' t n &&
      (match tac with
       | None -> true
       | Some tac -> r_ln' tac n)
    | R.Tv_AscribedC e c tac b ->
      r_ln' e n &&
      r_ln'_comp c n &&
      (match tac with
       | None -> true
       | Some tac -> r_ln' tac n)

and r_ln'_comp (c:R.comp) (i:int)
  : Tot bool (decreases c)
  = let cv = R.inspect_comp c in
    r_ln' cv.R.result_typ i &&
    r_ln'_flags cv.R.flags i

and r_ln'_flags (fs:list R.cflag) (i:int)
  : Tot bool (decreases fs)
  = match fs with
    | [] -> true
    | f::fs -> r_ln'_flag f i && r_ln'_flags fs i

and r_ln'_flag (f:R.cflag) (i:int)
  : Tot bool (decreases f)
  = match f with
    | R.SMTPAT t -> r_ln' t i
    | R.DECREASES (R.Decreases_lex ts) -> r_ln'_terms ts i
    | R.DECREASES (R.Decreases_wf rel e) -> r_ln' rel i && r_ln' e i

and r_ln'_args (ts:list R.argv) (i:int)
  : Tot bool (decreases ts)
  = match ts with
    | [] -> true
    | (t,q)::ts ->
      r_ln' t i &&
      r_ln'_args ts i

and r_ln'_binder (b:R.binder) (n:int)
  : Tot bool (decreases b)
  = let bndr = R.inspect_binder b in
    r_ln' bndr.sort n &&
    r_ln'_terms bndr.attrs n

and r_ln'_terms (ts:list R.term) (n:int)
  : Tot bool (decreases ts)
  = match ts with
    | [] -> true
    | t::ts -> r_ln' t n && r_ln'_terms ts n

and r_ln'_patterns (ps:list (R.pattern & bool)) (i:int)
  : Tot bool (decreases ps)
  = match ps with
    | [] -> true
    | (p, b)::ps ->
      let b0 = r_ln'_pattern p i in
      let n = RT.binder_offset_pattern p in
      let b1 = r_ln'_patterns ps (i + n) in
      b0 && b1

and r_ln'_pattern (p:R.pattern) (i:int)
  : Tot bool (decreases p)
  = match p with
    | R.Pat_Constant _ -> true
    | R.Pat_Cons head univs subpats ->
      r_ln'_patterns subpats i
    | R.Pat_Var bv s -> true
    | R.Pat_Dot_Term topt ->
      (match topt with
       | None -> true
       | Some t -> r_ln' t i)

and r_ln'_branch (br:R.branch) (i:int)
  : Tot bool (decreases br)
  = let p, t = br in
    let b = r_ln'_pattern p i in
    let j = RT.binder_offset_pattern p in
    let b' = r_ln' t (i + j) in
    b && b'

and r_ln'_branches (brs:list R.branch) (i:int)
  : Tot bool (decreases brs)
  = match brs with
    | [] -> true
    | br::brs ->
      r_ln'_branch br i &&
      r_ln'_branches brs i

and r_ln'_match_returns (m:R.match_returns_ascription) (i:int)
  : Tot bool (decreases m)
  = let b, (ret, as_, eq) = m in
    let b = r_ln'_binder b i in
    let ret =
      match ret with
      | Inl t -> r_ln' t (i + 1)
      | Inr c -> r_ln'_comp c (i + 1)
    in
    let as_ =
      match as_ with
      | None -> true
      | Some t -> r_ln' t (i + 1)
    in
    b && ret && as_

let freevars (t:term) : Set.set var = r_freevars t

let freevars_st_comp (s:st_comp) : Set.set var =
  freevars s.res ++
  freevars s.pre ++
  freevars s.post

let freevars_comp (c:comp) : Tot (Set.set var) (decreases c) =
  match c with
  | C_Tot t -> freevars t
  | C_ST s -> freevars_st_comp s
  | C_STDiv s -> freevars_st_comp s
  | C_STGhost inames s
  | C_STAtomic inames _ s ->
    freevars inames ++ freevars_st_comp s
  | C_ST_Exn exn r s
  | C_STDiv_Exn exn r s ->
    freevars exn ++ freevars r ++ freevars_st_comp s

let freevars_opt (f: 'a -> Set.set var) (x:option 'a) : Set.set var =
  match x with
  | None -> empty
  | Some x -> f x

let freevars_term_opt (t:option term) : Set.set var =
  freevars_opt freevars t

let rec freevars_list (t:list term) : Set.set var =
  match t with
  | [] -> empty
  | hd::tl -> freevars hd ++ freevars_list tl

let rec freevars_pairs (pairs:list (term & term)) : Set.set var =
  match pairs with
  | [] -> empty
  | (t1, t2)::tl ->
    freevars t1 ++
    freevars t2 ++
    freevars_pairs tl

let freevars_proof_hint (ht:proof_hint_type) : Set.set var = 
  match ht with
  | ASSERT { p }
  | FOLD { p }
  | UNFOLD { p } -> freevars p
  | RENAME { pairs; goal; tac_opt } ->
    freevars_pairs pairs ++
    freevars_term_opt goal ++
    freevars_term_opt tac_opt
  | REWRITE { t1; t2; tac_opt } ->
    freevars t1 ++
    freevars t2 ++
    freevars_term_opt tac_opt
  | WILD
  | SHOW_PROOF_STATE _ -> empty

let freevars_ascription (c:comp_ascription) 
  : Set.set var
  = freevars_opt freevars_comp c.elaborated ++
    freevars_opt freevars_comp c.annotated

let rec freevars_st (t:st_term)
  : Set.set var
  = match t.term with
    | Tm_Return { expected_type; term } ->
      freevars expected_type ++
      freevars term
    | Tm_Abs { b; ascription; body } ->
      freevars b.binder_ty ++
      freevars_list b.binder_attrs ++
      freevars_st body ++
      freevars_ascription ascription
    | Tm_ST { t; args } -> freevars t ++ freevars_terms args
    | Tm_Bind { binder; head; body } ->
      freevars binder.binder_ty ++
      freevars_list binder.binder_attrs ++
      freevars_st head ++
      freevars_st body
    | Tm_TotBind { binder; head; body } ->
      freevars binder.binder_ty ++
      freevars_list binder.binder_attrs ++
      freevars head ++
      freevars_st body
    | Tm_If { b; then_; else_; pre; post } ->
      freevars_st b ++
      freevars_st then_ ++
      (freevars_st else_ ++ freevars_term_opt pre ++ freevars_term_opt post)

    | Tm_Match { sc ; returns_; brs } ->
      freevars_st sc ++
      freevars_term_opt returns_ ++
      freevars_branches brs

    | Tm_IntroPure { p }
    | Tm_ElimExists { p } ->
      freevars p
    | Tm_IntroExists { p; witnesses } ->
      freevars p ++
      freevars_list witnesses
    | Tm_While { invariant; loop_requires; meas; condition; body } ->
      freevars invariant ++
      freevars loop_requires ++
      freevars_list meas ++
      freevars_st condition ++
      freevars_st body

    | Tm_WithLocal { binder; initializer; body } ->
      freevars binder.binder_ty ++
      freevars_list binder.binder_attrs ++
      freevars_term_opt initializer ++
      freevars_st body

    | Tm_WithLocalArray { binder; initializer; length; body } ->
      freevars binder.binder_ty ++
      freevars_list binder.binder_attrs ++
      freevars_term_opt initializer ++
      freevars length ++
      freevars_st body

    | Tm_Rewrite { t1; t2; tac_opt } ->
      freevars t1 ++
      freevars t2 ++
      freevars_term_opt tac_opt

    | Tm_Admit { typ; post } ->
      freevars typ ++
      freevars_term_opt post

    | Tm_Unreachable {c} ->
      freevars_comp c

    | Tm_ProofHintWithBinders { binders; hint_type; t } ->
      (* Nothing about the binders? *)
      freevars_proof_hint hint_type ++
      freevars_st t

    | Tm_PragmaWithOptions { body } ->
      freevars_st body

    | Tm_ForwardJumpLabel { body; post } ->
      freevars_st body ++ freevars_comp post

    | Tm_Goto { lbl; arg } ->
      freevars lbl ++ freevars arg

    // Include contract terms, which can refer to surrounding owned resources.
    // A try's index-0 payload is bound (not a named free variable), so freevars
    // unions the handler directly; only depth-sensitive traversals shift there.
    | Tm_Raise { arg } -> freevars arg
    | Tm_NativeRaise { exn_ty; result_ty; arg } ->
      freevars exn_ty ++ freevars result_ty ++ freevars arg
    | Tm_NativeScope { exn_ty; result_ty; body } ->
      freevars exn_ty ++ freevars result_ty ++ freevars_st body

    | Tm_ExceptionScope { normal; exceptional; body } ->
      freevars_comp normal ++ freevars exceptional ++ freevars_st body

    | Tm_Try { normal; exceptional; body; handler } ->
      freevars_comp normal ++ freevars exceptional ++ freevars_st body ++ freevars_st handler

    | Tm_Defer { result_ty; handler_pre; handler; body } ->
      freevars result_ty ++ freevars handler_pre ++ freevars_st handler ++ freevars_st body

and freevars_branches (t:list branch) : Set.set var =
  match t with
  | [] -> empty
  | b::tl -> freevars_st b.e ++ freevars_branches tl

and freevars_terms (t:list st_term) : Set.set var =
  match t with
  | [] -> empty
  | t::ts -> freevars_st t ++ freevars_terms ts


let ln' (t:term) (i:int) : bool = r_ln' t i

let ln_st_comp (s:st_comp) (i:int) : bool =
  ln' s.res i &&
  ln' s.pre i &&
  ln' s.post (i + 1) (* post has 1 impliict abstraction *)


let ln_c' (c:comp) (i:int)
  : bool
  = match c with
    | C_Tot t -> ln' t i
    | C_ST s -> ln_st_comp s i
    | C_STDiv s -> ln_st_comp s i
    | C_STGhost inames s
    | C_STAtomic inames _ s ->
      ln' inames i &&
      ln_st_comp s i
    | C_ST_Exn exn r s
    | C_STDiv_Exn exn r s ->
      ln' exn i &&
      ln' r i &&
      ln_st_comp s i

let ln_opt' (f: ('a -> int -> bool)) (t:option 'a) (i:int) : bool =
  match t with
  | None -> true
  | Some t -> f t i

let rec ln_list' (t:list term) (i:int) : bool =
  match t with
  | [] -> true
  | hd::tl -> ln' hd i && ln_list' tl i

let rec ln_terms' (t:list (term & term)) (i:int) : bool =
  match t with
  | [] -> true
  | (t1, t2)::tl -> ln' t1 i && ln' t2 i && ln_terms' tl i

let ln_proof_hint' (ht:proof_hint_type) (i:int) : bool =
  match ht with
  | ASSERT { p }
  | UNFOLD { p }
  | FOLD   { p } -> ln' p i
  | RENAME { pairs; goal } ->
    ln_terms' pairs i &&
    ln_opt' ln' goal i
  | REWRITE { t1; t2 } ->
    ln' t1 i &&
    ln' t2 i
  | WILD
  | SHOW_PROOF_STATE _ -> true

let rec pattern_shift_n (p:pattern)
  : Tot nat
  = match p with
    | Pat_Constant _ 
    | Pat_Dot_Term _ -> 
      0
    | Pat_Var _ _ ->
      1
    | Pat_Cons fv l ->
      pattern_args_shift_n l
and pattern_args_shift_n (ps:list (pattern & bool))
  : Tot nat
  = match ps with
    | [] -> 0
    | (p, _)::tl ->
      pattern_shift_n p + pattern_args_shift_n tl

let rec ln_pattern' (p : pattern) (i:int)
  : Tot bool (decreases p)
  = match p with
    | Pat_Constant _ 
    | Pat_Var _ _ 
    | Pat_Dot_Term None ->
      true
    | Pat_Dot_Term (Some e) ->
      ln' e i
    | Pat_Cons fv l ->
      ln_pattern_args' l i
 
and ln_pattern_args' (p:list (pattern & bool)) (i:int)
  : Tot bool (decreases p)
  = match p with
    | [] ->
      true
    | (p, _)::tl ->
      ln_pattern' p i &&
      ln_pattern_args' tl (i + pattern_shift_n p)

let ln_ascription' (c:comp_ascription) (i:int)
  : bool
  = ln_opt' ln_c' c.elaborated i &&
    ln_opt' ln_c' c.annotated i

let rec ln_st' (t:st_term) (i:int)
  : Tot bool (decreases t)
  = match t.term with
    | Tm_Return { expected_type; term } ->
      ln' expected_type i &&
      ln' term i
      
    | Tm_Abs { b; ascription; body } ->
      ln' b.binder_ty i &&
      ln_st' body (i + 1) &&
      ln_ascription' ascription (i + 1)

    | Tm_ST { t=tm; args } -> ln' tm i && ln_st_list' t args i

    | Tm_Bind { binder; head; body } ->
      ln' binder.binder_ty i &&
      ln_st' head i &&
      ln_st' body (i + 1)

    | Tm_TotBind { binder; head; body } ->
      ln' binder.binder_ty i &&
      ln' head i &&
      ln_st' body (i + 1)

    | Tm_If { b; then_; else_; pre; post } ->
      ln_st' b i &&
      ln_st' then_ i &&
      ln_st' else_ i &&
      ln_opt' ln' pre i &&
      ln_opt' ln' post (i + 1)
  
    | Tm_Match {sc; returns_; brs } ->
      ln_st' sc i &&
      ln_opt' ln' returns_ i &&
      ln_branches' t brs i

    | Tm_IntroPure { p }
    | Tm_ElimExists { p } ->
      ln' p i

    | Tm_IntroExists { p; witnesses } ->
      ln' p i &&
      ln_list' witnesses i
  
    | Tm_While { invariant; loop_requires; meas; condition; body } ->
      ln' invariant i &&
      ln' loop_requires i &&
      ln_list' meas i &&
      ln_st' condition i &&
      ln_st' body i

    | Tm_WithLocal { binder; initializer; body } ->
      ln' binder.binder_ty i &&
      ln_opt' ln' initializer i &&
      ln_st' body (i + 1)

    | Tm_WithLocalArray { binder; initializer; length; body } ->
      ln' binder.binder_ty i &&
      ln_opt' ln' initializer i &&
      ln' length i &&
      ln_st' body (i + 1)

    | Tm_Rewrite { t1; t2 } ->
      ln' t1 i &&
      ln' t2 i

    | Tm_Admit { typ; post } ->
      ln' typ i &&
      ln_opt' ln' post (i + 1)

    | Tm_Unreachable {c} ->
      ln_c' c i

    | Tm_ProofHintWithBinders { binders; hint_type; t } ->
      let n = L.length binders in
      ln_proof_hint' hint_type (i + n) &&
      ln_st' t (i + n)

    | Tm_PragmaWithOptions { body } ->
      ln_st' body i

    | Tm_ForwardJumpLabel { lbl; body; post } ->
      ln_c' post i &&
      ln_st' body (i+1)

    | Tm_Goto { lbl; arg } ->
      ln' lbl i && ln' arg i

    // ExceptionScope creates no source binder. Try binds only its caught
    // payload in handler; the protected body and both contracts stay at depth i.
    | Tm_Raise { arg } -> ln' arg i
    | Tm_NativeRaise { exn_ty; result_ty; arg } ->
      ln' exn_ty i && ln' result_ty i && ln' arg i
    | Tm_NativeScope { exn_ty; result_ty; body } ->
      ln' exn_ty i && ln' result_ty i && ln_st' body i

    | Tm_ExceptionScope { normal; exceptional; body } ->
      ln_c' normal i && ln' exceptional i && ln_st' body i

    | Tm_Try { normal; exceptional; body; handler } ->
      ln_c' normal i && ln' exceptional i && ln_st' body i && ln_st' handler (i+1)

    | Tm_Defer { result_ty; handler_pre; handler; body } ->
      ln' result_ty i && ln' handler_pre i && ln_st' handler i && ln_st' body i

and ln_branch' (b : branch) (i:int) : Tot bool (decreases b) =
  ln_pattern' b.pat i &&
  ln_st' b.e (i + pattern_shift_n b.pat)

and ln_branches' (t:st_term) (brs : list branch{brs << t}) (i:int) : Tot bool (decreases brs) =
  for_all_dec t brs (fun b -> ln_branch' b i)

and ln_st_list' (t:st_term) (ts : list st_term { ts << t }) (i:int) : Tot bool (decreases ts) =
  for_all_dec t ts (fun t -> ln_st' t i)

let ln (t:term) = ln' t (-1)
let ln_st (t:st_term) = ln_st' t (-1)
let ln_c (c:comp) = ln_c' c (-1)

type subst_elt = RT.subst_elt

let shift_subst_elt = RT.shift_subst_elt

let subst = RT.subst

let shift_subst_n (n:nat) = RT.shift_subst_n n

let shift_subst = RT.shift_subst

val subst_host_term (t:term) (ss:subst)
  : Tot term

let subst_term (t:term) (ss:subst) : term = subst_host_term t ss

let open_term' (t:term) (v:term) (i:index) =
  subst_term t [ RT.DT i v ]

let subst_st_comp (s:st_comp) (ss:subst)
 : st_comp =

 { s with res = subst_term s.res ss;
          pre = subst_term s.pre ss;
          post = subst_term s.post (shift_subst ss) }

let open_st_comp' (s:st_comp) (v:term) (i:index) : st_comp =
  subst_st_comp s [ RT.DT i v ]

let subst_comp (c:comp) (ss:subst)
  : comp
  = match c with
    | C_Tot t ->
      C_Tot (subst_term t ss)

    | C_ST s -> C_ST (subst_st_comp s ss)

    | C_STDiv s -> C_STDiv (subst_st_comp s ss)

    | C_STAtomic inames obs s ->
      C_STAtomic (subst_term inames ss) obs
                 (subst_st_comp s ss)

    | C_STGhost inames s ->
      C_STGhost (subst_term inames ss) (subst_st_comp s ss)

    | C_ST_Exn exn r s ->
      C_ST_Exn (subst_term exn ss) (subst_term r ss) (subst_st_comp s ss)

    | C_STDiv_Exn exn r s ->
      C_STDiv_Exn (subst_term exn ss) (subst_term r ss) (subst_st_comp s ss)

let open_comp' (c:comp) (v:term) (i:index) : comp =
  subst_comp c [ RT.DT i v ]

let subst_term_opt (t:option term) (ss:subst)
  : Tot (option term)
  = match t with
    | None -> None
    | Some t -> Some (subst_term t ss)

let open_term_opt' (t:option term) (v:term) (i:index)
  : Tot (option term) = subst_term_opt t [ RT.DT i v ]

let rec subst_term_list (t:list term) (ss:subst)
  : Tot (list term)
  = match t with
    | [] -> []
    | hd::tl -> subst_term hd ss :: subst_term_list tl ss

let open_term_list' (t:list term) (v:term) (i:index)
  : Tot (list term) = subst_term_list t [ RT.DT i v ]

(* Binder attributes may mention variables bound further out (e.g.
   [@@@rename_let ("positionAfter" ^ name)], where [name] is a parameter of the
   enclosing [fn]), so they must be substituted just like the binder type.
   NB: unlike in the standalone Pulse repo, [binder_attrs] is a plain [list term]
   here, so this is just [subst_term_list]; no sealing is involved. *)
let subst_binder_attrs (attrs:list term) (ss:subst)
  : Tot (list term)
  = subst_term_list attrs ss

let subst_binder b ss = 
  {b with binder_ty=subst_term b.binder_ty ss;
          binder_attrs=subst_binder_attrs b.binder_attrs ss}

let open_binder b v i = 
  {b with binder_ty=open_term' b.binder_ty v i;
          binder_attrs=subst_binder_attrs b.binder_attrs [ RT.DT i v ]}

let rec subst_term_pairs (t:list (term & term)) (ss:subst)
  : Tot (list (term & term))
  = match t with
    | [] -> []
    | (t1, t2)::tl -> (subst_term t1 ss, subst_term t2 ss) :: subst_term_pairs tl ss 

let subst_proof_hint (ht:proof_hint_type) (ss:subst) 
  : proof_hint_type
  = match ht with
    | ASSERT { p; elaborated } -> ASSERT { p=subst_term p ss; elaborated }
    | UNFOLD { names; p } -> UNFOLD {names; p=subst_term p ss}
    | FOLD { names; p } -> FOLD { names; p=subst_term p ss }
    | RENAME { pairs; goal; tac_opt; elaborated } ->
      RENAME { pairs=subst_term_pairs pairs ss;
               goal=subst_term_opt goal ss;
               tac_opt=subst_term_opt tac_opt ss;
               elaborated;
             }
    | REWRITE { t1; t2; tac_opt; elaborated } ->
      REWRITE { t1=subst_term t1 ss;
                t2=subst_term t2 ss;
                tac_opt = subst_term_opt tac_opt ss;
                elaborated;
              }
    | WILD
    | SHOW_PROOF_STATE _ -> ht

let open_term_pairs' (t:list (term & term)) (v:term) (i:index) =
  subst_term_pairs t [RT.DT i v]

let close_term_pairs' (t:list (term & term)) (x:var) (i:index) =
  subst_term_pairs t [RT.ND x i]

let open_proof_hint'  (ht:proof_hint_type) (v:term) (i:index) =
  subst_proof_hint ht [RT.DT i v]

let close_proof_hint' (ht:proof_hint_type) (x:var) (i:index) =
  subst_proof_hint ht [RT.ND x i]

let rec subst_pat (p:pattern) (ss:subst)
  : Tot pattern (decreases p)
  = match p with
    | Pat_Constant _
    | Pat_Dot_Term None ->
      p
    | Pat_Var n t -> 
      let t = RU.map_seal t (fun t -> subst_host_term t ss) in
      Pat_Var n t
    | Pat_Dot_Term (Some e) ->
      Pat_Dot_Term (Some (subst_host_term e ss))
    | Pat_Cons d args ->
      let args = subst_pat_args args ss in
      Pat_Cons d args
and subst_pat_args (args:list (pattern & bool)) (ss:subst)
  : Tot (list (pattern & bool)) (decreases args)
  = match args with
    | [] -> []
    | (arg, b)::tl ->
      let arg' = subst_pat arg ss in
      let tl = subst_pat_args tl (shift_subst_n (pattern_shift_n arg) ss) in
      (arg', b)::tl

let map2_opt (f: 'a -> 'b -> 'c) (x:option 'a) (y:'b)
  : option 'c
  = match x with
    | None -> None
    | Some x -> Some (f x y)

let subst_ascription (c:comp_ascription) (ss:subst)
  : comp_ascription
  = { elaborated = map2_opt subst_comp c.elaborated ss;
       annotated = map2_opt subst_comp c.annotated ss }

let rec subst_st_term (t:st_term) (ss:subst)
  : Tot st_term (decreases t)
  = let t' =
    match t.term with
    | Tm_Return { expected_type; insert_eq; term } ->
      Tm_Return { expected_type=subst_term expected_type ss;
                  insert_eq;
                  term=subst_term term ss }

    | Tm_Abs { b; q; ascription; body } ->
      Tm_Abs { b=subst_binder b ss;
               q;
               ascription=subst_ascription ascription (shift_subst ss);
               body=subst_st_term body (shift_subst ss) }

    | Tm_ST { t=tm; args } -> Tm_ST { t=subst_term tm ss; args=subst_st_term_list t ss args }
    
    | Tm_Bind { binder; head; body } ->
      Tm_Bind { binder = subst_binder binder ss;
                head = subst_st_term head ss;
                body = subst_st_term body (shift_subst ss) }

    | Tm_TotBind { binder; head; body } ->
      Tm_TotBind { binder = subst_binder binder ss;
                   head = subst_term head ss;
                   body = subst_st_term body (shift_subst ss) }

    | Tm_If { b; then_; else_; pre; post } ->
      Tm_If { b = subst_st_term b ss;
              then_ = subst_st_term then_ ss;
              else_ = subst_st_term else_ ss;
              pre = subst_term_opt pre ss;
              post = subst_term_opt post (shift_subst ss) }

    | Tm_Match { sc; returns_; brs } ->
      Tm_Match { sc = subst_st_term sc ss;
                 returns_ = subst_term_opt returns_ ss;
                 brs = subst_branches t ss brs }

    | Tm_IntroPure { p } ->
      Tm_IntroPure { p = subst_term p ss }

    | Tm_ElimExists { p } ->
      Tm_ElimExists { p = subst_term p ss }
      
    | Tm_IntroExists { p; witnesses } ->
      Tm_IntroExists { p = subst_term p ss;
                       witnesses = subst_term_list witnesses ss }                             

    | Tm_While { invariant; loop_requires; meas; condition; body } ->
      Tm_While { invariant = subst_term invariant ss;
                    loop_requires = subst_term loop_requires ss;
                    meas = subst_term_list meas ss;
                    condition = subst_st_term condition ss;
                    body = subst_st_term body ss }

    | Tm_WithLocal { binder; initializer; body } ->
      Tm_WithLocal { binder = subst_binder binder ss;
                     initializer = subst_term_opt initializer ss;
                     body = subst_st_term body (shift_subst ss) }

    | Tm_WithLocalArray { binder; initializer; length; body } ->
      Tm_WithLocalArray { binder = subst_binder binder ss;
                          initializer = subst_term_opt initializer ss;
                          length = subst_term length ss;
                          body = subst_st_term body (shift_subst ss) }

    | Tm_Rewrite { t1; t2; tac_opt; elaborated } ->
      Tm_Rewrite { t1 = subst_term t1 ss;
                   t2 = subst_term t2 ss;
                   tac_opt = subst_term_opt tac_opt ss;
                   elaborated }

    | Tm_Admit { ctag; u; typ; post } ->
      Tm_Admit { ctag;
                 u; 
                 typ=subst_term typ ss;
                 post=subst_term_opt post (shift_subst ss) }

    | Tm_Unreachable {c} -> Tm_Unreachable {c=subst_comp c ss}

    | Tm_ProofHintWithBinders { hint_type; binders; t} ->
      let n = L.length binders in
      let ss = shift_subst_n n ss in
      Tm_ProofHintWithBinders { binders;
                                hint_type=subst_proof_hint hint_type ss; 
                                t = subst_st_term t ss }

    | Tm_PragmaWithOptions { options; body } ->
      Tm_PragmaWithOptions { options; body=subst_st_term body ss }

    | Tm_ForwardJumpLabel { lbl; body; post } ->
      Tm_ForwardJumpLabel { lbl; body=subst_st_term body (shift_subst ss); post=subst_comp post ss }

    | Tm_Goto { lbl; arg } ->
      Tm_Goto { lbl=subst_term lbl ss; arg=subst_term arg ss }

    // Keep this binder convention aligned with ln_st' and the closing proofs:
    // only the try handler needs a shifted substitution. The exception label
    // is generated later by the checker, not bound by either source node.
    | Tm_Raise { arg } ->
      Tm_Raise { arg=subst_term arg ss }
    | Tm_NativeRaise { exn_ty; result_ty; arg } ->
      Tm_NativeRaise { exn_ty=subst_term exn_ty ss; result_ty=subst_term result_ty ss; arg=subst_term arg ss }
    | Tm_NativeScope { exn_ty; result_ty; body } ->
      Tm_NativeScope { exn_ty=subst_term exn_ty ss; result_ty=subst_term result_ty ss;
                       body=subst_st_term body ss }

    | Tm_ExceptionScope { normal; exceptional; body } ->
      Tm_ExceptionScope { normal=subst_comp normal ss; exceptional=subst_term exceptional ss;
                          body=subst_st_term body ss }

    | Tm_Try { normal; exceptional; body; handler } ->
      Tm_Try { normal=subst_comp normal ss; exceptional=subst_term exceptional ss;
               body=subst_st_term body ss; handler=subst_st_term handler (shift_subst ss) }

    | Tm_Defer { result_ty; handler_pre; handler; body } ->
      Tm_Defer { result_ty=subst_term result_ty ss; handler_pre=subst_term handler_pre ss; handler=subst_st_term handler ss; body=subst_st_term body ss }

    in
    { t with term = t' }

and subst_st_term_list (t:st_term) (ss:subst) (ts : list st_term{ts << t})
: Tot (list st_term) (decreases ts)
= map_dec t ts (fun t -> subst_st_term t ss)

and subst_branches (t:st_term) (ss:subst) (brs : list branch{brs << t})
: Tot (list branch) (decreases brs)
= map_dec t brs (fun br -> subst_branch ss br)

and subst_branch (ss:subst) (b : branch) : Tot branch (decreases b) =
  let {pat; e; norw} = b in
  let pat = subst_pat pat ss in
  let ss = shift_subst_n (pattern_shift_n pat) ss in
  { pat; e=subst_st_term e ss; norw }


let open_st_term' (t:st_term) (v:term) (i:index) : st_term =
  subst_st_term t [ RT.DT i v ]

let open_term_nv t nv =
    open_term' t (U.term_of_nvar nv) 0

// Can use this no-name version in specs only
let open_term t v : GTot term =
    open_term_nv t (v_as_nv v)

let open_st_term_nv t nv =
    open_st_term' t (U.term_of_nvar nv) 0

// Can use this no-name version in specs only
let open_st_term t v : GTot st_term =
    open_st_term_nv t (v_as_nv v)

let open_comp_with (c:comp) (x:term) = open_comp' c x 0

let open_comp_nv c nv =
    open_comp' c (U.term_of_nvar nv) 0

let close_term' (t:term) (v:var) (i:index) : term =
  subst_term t [ RT.ND v i ]

let close_st_comp' (s:st_comp) (v:var) (i:index) : st_comp =
  subst_st_comp s [ RT.ND v i ]

let close_comp' (c:comp) (v:var) (i:index) : comp =
  subst_comp c [ RT.ND v i ]

let close_term_opt' (t:option term) (v:var) (i:index) : option term =
  subst_term_opt t [ RT.ND v i ]

let close_term_list' (t:list term) (v:var) (i:index) : list term =
  subst_term_list t [ RT.ND v i ]

let close_binder b v i =
  subst_binder b [ RT.ND v i ]
             
let close_st_term' (t:st_term) (v:var) (i:index) : st_term =
  subst_st_term t [ RT.ND v i ]
      
let close_term t v = close_term' t v 0
let close_st_term t v = close_st_term' t v 0
let close_comp t v = close_comp' t v 0

let close_n (x:'a) (f:'a -> var -> index -> 'a) (vs:list var) : 'a =
  let rec aux (i:nat) (vs:list var) (x:'a) : Tot 'a (decreases vs) =
    match vs with
    | [] -> x
    | v::vs -> aux (i+1) vs (f x v i)
  in
  aux 0 (List.rev vs) x

let close_term_n t vs = close_n t close_term' vs
let close_st_term_n t vs = close_n t close_st_term' vs
let close_comp_n (c:comp) vs : comp = close_n c close_comp' vs

val close_open_inverse' (t:term) 
                        (x:var { ~(x `Set.mem` freevars t) } )
                        (i:index)
  : Lemma (ensures close_term' (open_term' t (U.term_of_no_name_var x) i) x i == t)

val close_open_inverse_comp' (c:comp)
                             (x:var { ~(x `Set.mem` freevars_comp c) } )
                             (i:index)
  : Lemma (ensures close_comp' (open_comp' c (U.term_of_no_name_var x) i) x i == c)

val close_open_inverse_opt' (t:option term)
                            (x:var { ~(x `Set.mem` freevars_term_opt t) })
                            (i:index)
  : Lemma (ensures close_term_opt' (open_term_opt' t (U.term_of_no_name_var x) i) x i == t)

val close_open_inverse_list' (t:list term)
                             (x:var { ~(x `Set.mem` freevars_list t) })
                             (i:index)
  : Lemma (ensures close_term_list' (open_term_list' t (U.term_of_no_name_var x) i) x i == t)

val close_open_inverse_st' (t:st_term) 
                           (x:var { ~(x `Set.mem` freevars_st t) } )
                           (i:index)
  : Lemma (ensures close_st_term' (open_st_term' t (U.term_of_no_name_var x) i) x i == t)

val close_open_inverse (t:term) (x:var { ~(x `Set.mem` freevars t) } )
  : Lemma (ensures close_term (open_term t x) x == t)
          (decreases t)

val close_open_inverse_st (t:st_term) (x:var { ~(x `Set.mem` freevars_st t) } )
  : Lemma (ensures close_st_term (open_st_term t x) x == t)
          (decreases t)

val open_with_gt_ln (e:term) (i:int) (t:term) (j:nat)
  : Lemma
      (requires ln' e i /\ i < j)
      (ensures open_term' e t j == e)

val open_with_gt_ln_st (s:st_comp) (i:int) (t:term) (j:nat)
  : Lemma (requires ln_st_comp s i /\ i < j)
          (ensures open_st_comp' s t j == s)

val open_with_gt_ln_comp (c:comp) (i:int) (t:term) (j:nat)
  : Lemma (requires ln_c' c i /\ i < j)
          (ensures open_comp' c t j == c)

val close_with_non_freevar (e:term) (x:var) (i:nat)
  : Lemma
      (requires ~ (x `Set.mem` freevars e))
      (ensures close_term' e x i == e)

val close_with_non_freevar_st (s:st_comp) (x:var) (i:nat)
  : Lemma
    (requires ~ (x `Set.mem` freevars_st_comp s))
    (ensures close_st_comp' s x i == s)

val close_comp_with_non_free_var (c:comp) (x:var) (i:nat)
  : Lemma
    (requires ~ (x `Set.mem` freevars_comp c))
    (ensures close_comp' c x i == c)

val close_binders (bs:list binder) (vs:list var { L.length bs == L.length vs })
  : list binder

val bvs_as_subst (vars:list var) : subst
