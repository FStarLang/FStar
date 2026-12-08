(*
   Copyright 2023 Microsoft Research

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
*)

module Pulse.Syntax.Base
module RT = FStar.Reflection.Typing
module R = FStar.Reflection.V2
module T = FStar.Tactics.V2
open FStar.List.Tot

let allow_invert (#a:Type) (x:a) : Lemma (inversion a) = allow_inversion a

type constant = R.vconst

let var = nat
let index = nat

type universe = R.universe

(* locally nameless. *)
let range = FStar.Range.range

let range_0 : range = FStar.Range.range_0

noeq
type ppname0 = {
  name : RT.pp_name_t;
  range : range
}

let ppname_default =  {
    // This used to be "_", but that is a *null binder* and behaves very magically
    name = FStar.Sealed.seal "__";
    range = range_0
}

let ppname = ppname0
let mk_ppname (name:RT.pp_name_t) (range:range) : ppname = {
    name = name;
    range = range
}

let mk_ppname_no_range (s:string) : ppname = {
  name = FStar.Sealed.seal s;
  range = range_0;
}

noeq
type bv = {
  bv_index  : index;
  bv_ppname : ppname;
}

noeq
type nm = {
  nm_index  : var;
  nm_ppname : ppname;
}

noeq
type qualifier =
  | Implicit
  | TcArg
  | Meta of R.term

noeq
type fv = {
  fv_name : R.name;
  fv_range : range;
}
let as_fv l = { fv_name = l; fv_range = range_0 }

type term = R.term
type slprop = term
type typ = term

noeq
type binder = {
  binder_ty     : term;
  binder_ppname : ppname;
  binder_attrs  : list term
}

noeq
type st_comp = { (* ST pre (x:res) post ... x is free in post *)
  u:universe;
  res:term;
  pre:slprop;
  post:slprop
}

type observability =
  | Neutral
  | Observable

noeq
type comp =
  | C_Tot      : term -> comp
  | C_ST       : st_comp -> comp
  | C_STDiv    : st_comp -> comp
  | C_STAtomic : inames:term -> obs:observability -> st_comp -> comp
  | C_STGhost  : inames:term -> st_comp -> comp
  // Computations with two exits, written `fn ... raises r`. The st_comp
  // describes the normal exit: its result type, precondition, and normal
  // postcondition. A raise exits with a payload e:exn and transfers r e, where
  // raises is a total exn -> slprop term. There are no ghost or atomic
  // variants. exn is unknown in desugared syntax; the checker infers it from
  // raises. Both elaborate to Pulse.Lib.Outcome.stt[_div]_raises, which unfold
  // to stt[_div] (outcome exn res) pre (exit_post q raises): at runtime these
  // functions return ordinary outcome data.
  //
  // These are NOT comp_st: binding, framing, joining, and proving never see
  // them. They appear only in function types. The checker converts a call
  // into an outcome-valued C_ST/C_STDiv followed by a match on the outcome
  // (Pulse.Checker.Exceptions.unwrap), and checks a function body in an
  // exception scope (Tm_ExceptionScope) whose raises are exact gotos. See
  // Pulse.Typing.exn_comp_as_st for the conversion.
  | C_ST_Exn    : exn:term -> raises:term -> st_comp -> comp
  | C_STDiv_Exn : exn:term -> raises:term -> st_comp -> comp

val range_of_st_comp (st:st_comp) : range
val range_of_comp (c:comp) : range


let stateful_comp (c:comp) = C_ST? c || C_STDiv? c || C_STAtomic? c || C_STGhost? c
let comp_st = c:comp { stateful_comp c }
let exn_comp (c:comp) = C_ST_Exn? c || C_STDiv_Exn? c

noeq
type pattern =
  | Pat_Cons     : fv -> list (pattern & bool) -> pattern
  | Pat_Constant : constant -> pattern
  | Pat_Var      : RT.pp_name_t -> ty:RT.sort_t -> pattern
  | Pat_Dot_Term : option term -> pattern

type ctag =
  | STT
  | STT_Div
  | STT_Atomic
  | STT_Ghost

let effect_hint = option ctag
let default_effect_hint : effect_hint = None
let as_effect_hint (c:ctag) : effect_hint = Some c

let ctag_of_comp_st (c:comp_st) : ctag =
  match c with
  | C_ST _ -> STT
  | C_STDiv _ -> STT_Div
  | C_STAtomic _ _ _ -> STT_Atomic
  | C_STGhost _ _ -> STT_Ghost

noeq
type effect_annot =
  | EffectAnnotSTT
  | EffectAnnotSTTDiv
  | EffectAnnotGhost { opens:term }
  | EffectAnnotAtomic { opens:term }
  | EffectAnnotAtomicOrGhost { opens:term }

let effect_annot_of_comp (c:comp_st)
: effect_annot
= match c with
  | C_ST _ -> EffectAnnotSTT
  | C_STDiv _ -> EffectAnnotSTTDiv
  | C_STGhost opens _ -> EffectAnnotGhost { opens }
  | C_STAtomic opens _ _ -> EffectAnnotAtomic { opens }

let ctag_of_effect_annot (x:effect_annot) : option ctag =
  match x with
  | EffectAnnotSTT -> Some STT
  | EffectAnnotSTTDiv -> Some STT_Div
  | EffectAnnotGhost _ -> Some STT_Ghost
  | EffectAnnotAtomic _ -> Some STT_Atomic
  | EffectAnnotAtomicOrGhost _ -> None

noeq
type proof_hint_type =
  | ASSERT {
      p:slprop;
      elaborated: bool; (* internally created by the checker, don't purify *)
    }
  | FOLD { 
      names:option (list string);
      p:slprop;
    }
  | UNFOLD {
      names:option (list string);
      p:slprop
    }
  | RENAME { //rename e as e' [in p]
      pairs:list (term & term);
      goal: option term;
      tac_opt : option term; (* optional tactic *)
      elaborated: bool; (* internally created by the checker, don't purify *)
    }
  | REWRITE {
      t1:slprop;
      t2:slprop;
      tac_opt : option term; (* optional tactic *)
      elaborated: bool; (* internally created by the checker, don't purify *)
    }
    (* NB: A REWRITE proof hint will elaborate to a Tm_Rewrite
    after solving all of the binders (if any). Tm_Rewrite is what
    really changes the context. *)
  | WILD //with p q r. _
  | SHOW_PROOF_STATE of range //print the proof state and exit

noeq
type comp_ascription = {
  annotated:option comp;
  elaborated:option comp
}
let empty_ascription = { annotated=None; elaborated=None }  

(* terms with STT types *)
noeq
type st_term' =
  | Tm_Return { 
      expected_type:term;
      insert_eq:bool;
      term: term;
    }
  | Tm_Abs {
      b:binder;
      q:option qualifier;
      ascription: comp_ascription;
      body:st_term;
    }    
  | Tm_ST { //promote a pure term with an stt/stt_ghost/stt_atomic type to an st_term
      t:term;
      args:list st_term;
    }
  | Tm_Bind { 
      binder:binder;
      head:st_term;
      body:st_term;
    }
  | Tm_TotBind {  // tot here means non-stateful, head could also be ghost, we should rename it
      binder:binder;
      head:term;
      body:st_term;
    }
  | Tm_If {
      b:st_term;
      then_:st_term;
      else_:st_term;
      pre:option slprop;   // an explicit `requires`, if any; the remaining
                           // context is framed out and added to `post`
      post:option slprop;
    }
  | Tm_Match {
      sc:st_term;
      returns_:option slprop;
      brs: list branch;
    }
  | Tm_IntroPure {
      p:term;
    }
  | Tm_ElimExists {
      p:slprop;
    }
  | Tm_IntroExists {
      p:slprop;
      witnesses:list term;
    }
   | Tm_While {
      invariant:term;
      loop_requires:term;
      meas:list term;
      condition:st_term;
      body:st_term;
    }
  | Tm_WithLocal {
      binder:binder;
      initializer:option term;
      body:st_term;
    }
  | Tm_WithLocalArray {
      binder:binder;
      initializer:option term;
      length:term;
      body:st_term;
    }
  | Tm_Rewrite {
      t1:term;
      t2:term;
      tac_opt : option term;
      elaborated: bool; (* internally created by the checker, don't purify *)
    } 
  | Tm_Admit {
      ctag:ctag;
      u:universe;
      typ:term;
      post:option term;
    }
  | Tm_Unreachable {
      c: comp;
    }
  | Tm_ProofHintWithBinders {
      hint_type:proof_hint_type;
      binders:list binder;
      t:st_term
  }
  | Tm_PragmaWithOptions {
      options: string;
      body: st_term
    }
  | Tm_ForwardJumpLabel {
      lbl: ppname;
      body: st_term;
      post: comp_st; // pre & post condition for the whole block, not the goto
    }
  | Tm_Goto {
      lbl: term; // either var or named
      arg: term;
    }
  // Transient exception syntax: Pulse.Checker.Exceptions eliminates all three
  // nodes before extraction. No lexical label is bound here; the checker
  // creates one after validating the two-exit contract.
  | Tm_Raise {
      // May contain stateful syntax until the checker's hoisting pass runs.
      arg: term;
    }
  | Tm_ExceptionScope {
      // The unwrapped result/post; the scope itself returns an outcome.
      // Created by the function checker for a body with an exception comp.
      normal: comp_st;
      // A total payload -> slprop expression, not a closed spatial assertion.
      exceptional: term;
      body: st_term;
    }
  | Tm_Try {
      // Shared normal result/post for the protected body and catch clauses.
      normal: comp_st;
      exceptional: term;
      body: st_term;
      // Payload bound at index 0 ONLY in handler. Desugaring supplies an
      // ordered match and a fallback raise; the checker checks this outside
      // the protected body's exception label so clauses can re-raise outward.
      handler: st_term;
    }
  // Scoped cleanup: run [body], then always run [handler], which consumes
  // [handler_pre], including when [body] exits early via return/break/continue
  // or an exception.
  //
  // Surface syntax: a [defer] statement covers the rest of its block, e.g.
  //
  //   let bx = Box.alloc 0;
  //   defer live bx { Box.free bx };   // handler_pre = live bx
  //   if (b) { return };               // handler = Box.free bx
  //   bx := 1;                         // body = everything after the defer
  //
  // desugars to Tm_Defer { handler_pre = live bx; handler = Box.free bx;
  // body = (if (b) { return }; bx := 1) }. A bare [defer] with no
  // following statement is rejected.
  //
  // Checking (Pulse.Checker.Defer) needs an annotated post-condition [post]:
  //  - [body] is checked against [post ** handler_pre], in an env extended
  //    with [BindingPost handler_pre]. A goto that leaves the body
  //    (lookup_goto) must therefore also provide [handler_pre], so an early
  //    exit cannot skip the cleanup obligation.
  //  - [handler] is checked from [handler_pre] to [emp], returning unit,
  //    under a [BindingCleanupBoundary]. Gotos and raises from the handler
  //    to labels outside it are rejected, since the handler does not own the
  //    resources reserved for the pending exit. Loops and try/catch inside
  //    the handler may still exit locally.
  //  - The result has the body's computation kind (e.g. C_STDiv stays
  //    C_STDiv), with precondition [pre] and postcondition [post]. The
  //    checker records the body's result type in [result_ty].
  //
  // Extraction: once ElimGoto has turned gotos into flag writes, [body]
  // finishes normally, and the node extracts as [let _ = body in handler].
  // In a function using native exceptions, [body] is also wrapped in a
  // runtime try: an escaping exception runs [handler] and is re-raised.
  | Tm_Defer {
      result_ty: term; // unknown in source; filled by the checker
      handler_pre: slprop;
      handler: st_term;
      body: st_term;
    }
  // Checked runtime nodes. The checker first discharges the two-exit/goto
  // obligations; these nodes preserve host control flow for extraction.
  // A native raise transfers control to the innermost enclosing NativeScope
  // of the SAME function body; it never unwinds across a function boundary.
  | Tm_NativeRaise { exn_ty:term; result_ty:term; arg:term }
  // body computes outcome exn result_ty, ending in Normal. At runtime the
  // scope also converts a raise targeting it into Raised, so every native
  // function and try body yields ordinary outcome data at its boundary.
  | Tm_NativeScope { exn_ty:term; result_ty:term; body:st_term }
and st_term = {
    term : st_term';
    range : range;
    effect_tag: effect_hint;
    source : bool; (* was this term in the user-written source code? false for anything generated by the checker. *)
    seq_lhs : bool; (* was this s1; ..? if so check that it types to unit *)
} 

and branch = {
  pat : pattern;
  e : st_term;
  norw: bool; (* do not automatically rewrite strutinee to the pattern. *)
}

(* Create a term with default fields *)
let mk_term (s : st_term') (r : range) : st_term =
  { term = s;
    range = r;
    effect_tag = default_effect_hint;
    source = false;
    seq_lhs = false;
  }

noeq
type fn_defn = {
  (* A function definition. This will be mostly checked as a nested
  Tm_Abs with bs and body, especially if non-recursive. *)
  id : R.ident;
  isrec : bool;
  us : list R.univ_name;
  bs : list (option qualifier & binder & bv);
  comp : comp; (* bs in scope *)
  meas : (meas:option term{Some? meas ==> isrec}); (* bs in scope *)
  body : st_term; (* bs in scope *)
}

noeq
type fn_decl = {
  (* A function declaration, without a body. *)
  id : R.ident;
  us : list R.univ_name;
  bs : list (option qualifier & binder & bv);
  comp : (c:comp { stateful_comp c || exn_comp c }); (* bs in scope *)
}

noeq
type slprop_defn = {
  id : R.ident;
  // isrec : bool;
  // us : list R.univ_name;
  bs : list (option qualifier & binder & bv);
  // meas : (meas:option term{Some? meas ==> isrec}); (* bs in scope *)
  body : term; (* bs in scope *)
}


noeq
type decl' =
  | FnDefn of fn_defn
  | FnDecl of fn_decl
  | SlpropDefn of slprop_defn

and decl = {
  d : decl';
  range : range;
}

let mk_binder_with_attrs (binder_ty:term) (binder_ppname:ppname) binder_attrs : binder =
  {binder_ty;binder_ppname;binder_attrs}

let binder_attrs_default = []

let null_binder (t:term) : binder =
  mk_binder_with_attrs t ppname_default binder_attrs_default

let mk_binder (s:string) (r:range) (t:term) : binder =
  mk_binder_with_attrs t (mk_ppname (RT.seal_pp_name s) r) binder_attrs_default

let mk_binder_ppname (binder_ty:term) (binder_ppname:ppname) : binder =
  mk_binder_with_attrs binder_ty binder_ppname binder_attrs_default

val eq_univ (u1 u2:universe)
  : b:bool { b <==> (u1 == u2) }

val eq_tm (t1 t2:term) 
  : b:bool { b <==> (t1 == t2) }

val eq_st_comp (s1 s2:st_comp)  
  : b:bool { b <==> (s1 == s2) }

val eq_comp (c1 c2:comp) 
  : b:bool { b <==> (c1 == c2) }

val eq_tm_opt (t1 t2:option term)
  : b:bool { b <==> (t1 == t2) }

val eq_tm_list (t1 t2:list term)
  : b:bool { b <==> (t1 == t2) }

val eq_st_term (t1 t2:st_term) 
  : bool

let comp_res (c:comp) : term =
  match c with
  | C_Tot ty -> ty
  | C_ST s
  | C_STDiv s
  | C_STAtomic _ _ s
  | C_STGhost _ s
  // The normal result. The outcome type is comp_res (exn_comp_as_st c).
  | C_ST_Exn _ _ s
  | C_STDiv_Exn _ _ s -> s.res

let st_comp_of_comp (c:comp_st) : st_comp =
  match c with
  | C_ST s
  | C_STDiv s
  | C_STAtomic _ _ s
  | C_STGhost _ s -> s

let with_st_comp (c:comp_st) (s:st_comp) : comp =
  match c with
  | C_ST _ -> C_ST s
  | C_STDiv _ -> C_STDiv s
  | C_STAtomic inames obs _ -> C_STAtomic inames obs s
  | C_STGhost inames _ -> C_STGhost inames s

let comp_u (c:comp_st) = (st_comp_of_comp c).u

let universe_of_comp (c:comp_st) =
  match c with
  | C_ST _
  | C_STDiv _ -> RT.u_zero
  | _ -> Pulse.Reflection.Util.u_atomic_ghost (comp_u c)

let comp_pre (c:comp { stateful_comp c }) = (st_comp_of_comp c).pre

let comp_post (c:comp { stateful_comp c }) = (st_comp_of_comp c).post

let comp_inames (c:comp { C_STAtomic? c || C_STGhost? c }) : term =
  match c with
  | C_STGhost inames _
  | C_STAtomic inames _ _ -> inames

let nvar = ppname & var 
let v_as_nv x : nvar = ppname_default, x
let as_binder (t:term) = null_binder t

let ppname_for_uvar (p : ppname) : T.Tac ppname =
  {
    p with name = T.seal ("?" ^ T.unseal p.name);
  }
