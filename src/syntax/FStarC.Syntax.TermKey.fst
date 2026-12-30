(*
   Copyright 2026 Microsoft Research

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
module FStarC.Syntax.TermKey

open FStarC
open FStarC.Effect
open FStarC.Const
open FStarC.Ident
open FStarC.Range.Type
open FStarC.Syntax.Syntax

module SB = FStarC.StringBuffer
module SS = FStarC.Syntax.Subst
module UF = FStarC.Syntax.Unionfind

(* The key is a prefix code, which is what makes it injective: every value is
   written so that its end can be told without looking at what follows.
   Constructors are single characters, integers are terminated, and strings and
   lists are preceded by their length. *)

type ctx = {
  buf : SB.t;
  (* Are we in a quotation? *)
  quoted : bool;
  (* Set when the term contains an embedded value that we cannot write. *)
  failed : ref bool;
}

let w_tag (b:ctx) (s:string) : ML unit = ignore (SB.add s b.buf)

let w_int (b:ctx) (i:int) : ML unit = w_tag b (string_of_int i); w_tag b ";"

let w_str (b:ctx) (s:string) : ML unit = w_int b (String.length s); w_tag b s

let w_bool (b:ctx) (x:bool) : ML unit = w_tag b (if x then "t" else "f")

let w_list (f:ctx -> 'a -> ML unit) (b:ctx) (l:list 'a) : ML unit =
  w_int b (List.length l);
  List.iter (f b) l

let w_opt (f:ctx -> 'a -> ML unit) (b:ctx) (o:option 'a) : ML unit =
  match o with
  | None -> w_tag b "n"
  | Some x -> w_tag b "s"; f b x

let w_lid (b:ctx) (l:lident) : ML unit = w_str b (string_of_lid l)
let w_fvar (b:ctx) (fv:fv) : ML unit = w_lid b fv.fv_name

let w_rng (b:ctx) (r:rng) : ML unit =
  w_str b (file_of_rng r);
  w_int b (int_of_pos (start_of_rng r));
  w_int b (int_of_pos (end_of_rng r))

let w_range (b:ctx) (r:range) : ML unit = w_rng b (def_range r); w_rng b (use_range r)

(* A position that can be observed in quotations only. *)
let w_pos (b:ctx) (r:range) : ML unit = if b.quoted then w_range b r

let w_ident (b:ctx) (i:ident) : ML unit =
  w_str b (string_of_id i);
  w_pos b (range_of_id i)

let rec is_range_of (t:term) : ML bool =
  match (SS.compress t).n with
  | Tm_constant Const_range_of -> true
  | Tm_meta {tm} -> is_range_of tm
  | _ -> false

let w_constant (b:ctx) (c:sconst) : ML unit =
  match c with
  | Const_effect -> w_tag b "e"
  | Const_unit -> w_tag b "u"
  | Const_bool x -> w_tag b "b"; w_bool b x
  (* The base of a literal is presentation only, see FStarC.Const.eq_const. *)
  | Const_int (v, _) -> w_tag b "i"; w_int b v
  | Const_machine_int (v, _, s, w) ->
    w_tag b "m";
    w_int b v;
    w_tag b (match s with Unsigned -> "u" | Signed -> "s");
    w_tag b (match w with Int8 -> "1" | Int16 -> "2" | Int32 -> "3" | Int64 -> "4" | Sizet -> "5")
  | Const_char x -> w_tag b "c"; w_int b (FStar.Char.int_of_char x)
  | Const_real r -> w_tag b "r"; w_int b (Real.mantissa r); w_int b (Real.exponent r)
  | Const_string (s, _) -> w_tag b "s"; w_str b s
  | Const_range_of -> w_tag b "o"
  | Const_set_range_of -> w_tag b "p"
  | Const_range r -> w_tag b "g"; w_range b r
  | Const_reify l -> w_tag b "y"; w_opt w_lid b l
  | Const_reflect l -> w_tag b "l"; w_lid b l

let rec w_univ (b:ctx) (u:universe) : ML unit =
  match SS.compress_univ u with
  | U_zero -> w_tag b "z"
  | U_succ u -> w_tag b "s"; w_univ b u
  | U_max us -> w_tag b "m"; w_list w_univ b us
  | U_bvar i -> w_tag b "b"; w_int b i
  | U_name x -> w_tag b "n"; w_ident b x
  | U_unif u -> w_tag b "u"; w_int b (UF.univ_uvar_id u)
  | U_unknown -> w_tag b "k"

let rec w_term (b:ctx) (t:term) : ML unit =
  let t = SS.compress t in
  w_pos b t.pos;
  match t.n with
  | Tm_bvar x -> w_tag b "b"; w_int b x.index
  | Tm_name x -> w_tag b "n"; w_int b x.index
  | Tm_fvar f -> w_tag b "f"; w_fvar b f
  | Tm_uinst (t, us) -> w_tag b "i"; w_term b t; w_list w_univ b us
  | Tm_constant c -> w_tag b "c"; w_constant b c
  | Tm_type u -> w_tag b "t"; w_univ b u
  | Tm_abs {b=x; body; rc_opt} -> w_tag b "l"; w_binder b x; w_term b body; w_opt w_residual_comp b rc_opt
  | Tm_arrow {b=x; comp=c} -> w_tag b "a"; w_binder b x; w_comp b c
  | Tm_refine {b=x; phi} -> w_tag b "r"; w_term b x.sort; w_term b phi
  (* The value of [range_of e] is the position of [e]. *)
  | Tm_app {hd; arg=a} when is_range_of hd ->
    w_tag b "@"; w_term b hd; w_arg b a; w_range b (fst a).pos
  | Tm_app {hd; arg=a} -> w_tag b "@"; w_term b hd; w_arg b a
  | Tm_match {scrutinee; ret_opt; brs; rc_opt} ->
    w_tag b "m";
    w_term b scrutinee;
    w_opt w_match_returns b ret_opt;
    w_list w_branch b brs;
    w_opt w_residual_comp b rc_opt
  | Tm_ascribed {tm; asc; eff_opt} -> w_tag b ":"; w_term b tm; w_ascription b asc; w_opt w_lid b eff_opt
  | Tm_let {lbs=(is_rec, lbs); body} -> w_tag b "="; w_bool b is_rec; w_list w_letbinding b lbs; w_term b body
  | Tm_uvar (u, s) ->
    w_tag b "?";
    w_int b (UF.uvar_id u.ctx_uvar_head);
    w_list (w_list w_subst_elt) b (SS.subst_lists_of s)
  | Tm_meta {tm} -> if b.quoted then w_tag b "#"; w_term b tm
  | Tm_lazy i ->
    if lazy_is_complete i.lkind
    then w_term b (Option.must !lazy_chooser i.lkind i)
    else b.failed := true
  | Tm_quoted (t, {qkind; antiquotations=(shift, aqs)}) ->
    w_tag b "q";
    w_term ({b with quoted = true}) t;
    w_bool b (Quote_static? qkind);
    w_int b shift;
    w_list w_term b aqs
  | Tm_unknown -> w_tag b "_"
  | Tm_delayed _ -> failwith "Impossible: delayed substitution after compress"

and w_arg (b:ctx) (a:arg) : ML unit =
  let t, q = a in
  w_term b t;
  w_bool b (Q_Implicit? q)

and w_binder (b:ctx) (x:binder) : ML unit =
  w_term b x.binder_bv.sort;
  (match x.binder_qual with
   | BQ_Explicit -> w_tag b "e"
   | BQ_Implicit -> w_tag b "i"
   | BQ_Meta t -> w_tag b "m"; w_term b t
   | BQ_Equality -> w_tag b "q"
   | BQ_TcArg -> w_tag b "t");
  (* Part of the attributes in the view of a binder. *)
  if b.quoted then
    w_tag b (match x.binder_positivity with
             | None -> "n"
             | Some BinderStrictlyPositive -> "p"
             | Some BinderUnused -> "u");
  w_list w_term b x.binder_attrs

and w_comp (b:ctx) (c:comp) : ML unit =
  match c.n with
  | Comp ct ->
    w_lid b ct.effect_name;
    if b.quoted then w_lid b ct.source_effect_name;
    w_term b ct.result_typ;
    w_list w_flag b ct.flags

and w_flag (b:ctx) (f:cflag) : ML unit =
  match f with
  | SMTPAT t -> w_tag b "p"; w_term b t
  | DECREASES (Decreases_lex ts) -> w_tag b "l"; w_list w_term b ts
  | DECREASES (Decreases_wf rel e) -> w_tag b "w"; w_term b rel; w_term b e

and w_residual_comp (b:ctx) (rc:residual_comp) : ML unit =
  w_lid b rc.residual_effect;
  w_opt w_term b rc.residual_typ;
  w_list w_flag b rc.residual_flags

and w_ascription (b:ctx) (a:ascription) : ML unit =
  let tc, tac, use_eq = a in
  (match tc with
   | Inl t -> w_tag b "t"; w_term b t
   | Inr c -> w_tag b "c"; w_comp b c);
  w_opt w_term b tac;
  w_bool b use_eq

and w_match_returns (b:ctx) (r:match_returns_ascription) : ML unit =
  let x, asc = r in
  w_binder b x;
  w_ascription b asc

and w_branch (b:ctx) (br:branch) : ML unit =
  let p, w, e = br in
  w_pat b p;
  w_opt w_term b w;
  w_term b e

and w_pat (b:ctx) (p:pat) : ML unit =
  match p.v with
  | Pat_constant c -> w_tag b "c"; w_constant b c
  | Pat_cons (f, us, ps) ->
    w_tag b "f";
    w_fvar b f;
    w_opt (w_list w_univ) b us;
    w_list w_sub_pat b ps
  (* The sort is sealed in the view of a pattern. *)
  | Pat_var x -> w_tag b "v"; if not b.quoted then w_term b x.sort
  | Pat_dot_term t -> w_tag b "d"; w_opt w_term b t

and w_sub_pat (b:ctx) (p:(pat & bool)) : ML unit =
  w_pat b (fst p);
  w_bool b (snd p)

and w_letbinding (b:ctx) (lb:letbinding) : ML unit =
  (match lb.lbname with
   | Inl _ -> w_tag b "x"
   | Inr f -> w_tag b "f"; w_fvar b f);
  w_list w_ident b lb.lbunivs;
  w_term b lb.lbtyp;
  w_lid b lb.lbeff;
  w_term b lb.lbdef;
  w_list w_term b lb.lbattrs

and w_subst_elt (b:ctx) (s:subst_elt) : ML unit =
  match s with
  | DB (i, x) -> w_tag b "a"; w_int b i; w_int b x.index
  | DT (i, t) -> w_tag b "b"; w_int b i; w_term b t
  | NM (x, i) -> w_tag b "c"; w_int b x.index; w_int b i
  | NT (x, t) -> w_tag b "d"; w_int b x.index; w_term b t
  | UN (i, u) -> w_tag b "e"; w_int b i; w_univ b u
  | UD (x, i) -> w_tag b "f"; w_ident b x; w_int b i

let key (quoted:bool) (t:term) : ML (option string) =
  let b = { buf = SB.create 1024; quoted; failed = mk_ref false } in
  w_term b t;
  if !b.failed then None else Some (SB.contents b.buf)

let term_key (t:term) : ML (option string) = key false t

let quoted_term_key (t:term) : ML (option string) = key true t

let equal_quoted_term (t1 t2:term) : ML bool =
  if FStarC.Util.physical_equality t1 t2 then true else
  if t1.pos <> t2.pos then false else
  match quoted_term_key t1 with
  | None -> false
  | Some k1 -> quoted_term_key t2 = Some k1
