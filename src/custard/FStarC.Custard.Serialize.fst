(*
   Copyright 2008-2026 Microsoft Research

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
module FStarC.Custard.Serialize

open FStarC
open FStarC.Effect
open FStarC.Const
open FStarC.Serialize
open FStarC.Class.Deq
open FStarC.Class.Hashable
open FStarC.Custard.Syntax
module H = FStarC.Hash

(* The constructor tags below are part of the format: append new ones, and
   bump [FStarC.Custard.Unit.current_version] when changing anything.

   The fields of a constructor are read with one [let] each: the arguments of
   an application may be evaluated in any order. *)

(* Names *)

let deq_name : deq name = { (=?) = (fun n1 n2 -> n1 = n2) }
let hashable_name : hashable name = {
  hash = (fun n ->
    let h = H.of_string n.id in
    let h = List.fold_left (fun h s -> H.mix h (H.of_string s)) h n.ns in
    match n.spec with
    | Some s -> H.mix h (H.of_string s)
    | None -> h)
}

let name_slot = new_slot "custard_name"

instance serializable_name : serializable name =
  shared #name #deq_name #hashable_name name_slot {
    ser = (fun w n -> ser w n.ns; ser w n.id; ser w n.spec);
    deser = (fun r ->
      let ns : list string = deser r in
      let id : string = deser r in
      let spec : option string = deser r in
      { ns; id; spec });
  }

(* Scalars *)

instance serializable_eff : serializable eff = {
  ser = (fun w e ->
    write_tag w (match e with E_Ghost -> 0uy | E_Pure -> 1uy | E_Impure -> 2uy));
  deser = (fun r ->
    match read_tag r with
    | 0uy -> E_Ghost | 1uy -> E_Pure | 2uy -> E_Impure
    | t -> bad_tag "eff" t);
}

instance serializable_iwidth : serializable iwidth = {
  ser = (fun w x ->
    write_tag w (match x with
                 | W8 -> 0uy | W16 -> 1uy | W32 -> 2uy | W64 -> 3uy
                 | W128 -> 4uy | WSizet -> 5uy));
  deser = (fun r ->
    match read_tag r with
    | 0uy -> W8 | 1uy -> W16 | 2uy -> W32 | 3uy -> W64
    | 4uy -> W128 | 5uy -> WSizet
    | t -> bad_tag "iwidth" t);
}

instance serializable_fwidth : serializable fwidth = {
  ser = (fun w x ->
    write_tag w (match x with
                 | Float32 -> 0uy | Float64 -> 1uy | Float16 -> 2uy | BFloat16 -> 3uy));
  deser = (fun r ->
    match read_tag r with
    | 0uy -> Float32 | 1uy -> Float64 | 2uy -> Float16 | 3uy -> BFloat16
    | t -> bad_tag "fwidth" t);
}

instance serializable_signedness : serializable signedness = {
  ser = (fun w s -> write_tag w (match s with Unsigned -> 0uy | Signed -> 1uy));
  deser = (fun r ->
    match read_tag r with
    | 0uy -> Unsigned | 1uy -> Signed
    | t -> bad_tag "signedness" t);
}

instance serializable_int_base : serializable int_base = {
  ser = (fun w b ->
    write_tag w (match b with Dec -> 0uy | Hex -> 1uy | Oct -> 2uy | Bin -> 3uy));
  deser = (fun r ->
    match read_tag r with
    | 0uy -> Dec | 1uy -> Hex | 2uy -> Oct | 3uy -> Bin
    | t -> bad_tag "int_base" t);
}

instance serializable_float_lit : serializable float_lit = {
  ser = (fun w f ->
    match f with
    | FLNum (neg, x) ->
      write_tag w 0uy; ser w neg; ser w (Real.mantissa x); ser w (Real.exponent x)
    | FLNan -> write_tag w 1uy
    | FLInf neg -> write_tag w 2uy; ser w neg);
  deser = (fun r ->
    match read_tag r with
    | 0uy ->
      let neg : bool = deser r in
      let m : int = deser r in
      let e : int = deser r in
      FLNum (neg, Real.mk m e)
    | 1uy -> FLNan
    | 2uy -> FLInf (deser r)
    | t -> bad_tag "float_lit" t);
}

instance serializable_constant : serializable constant = {
  ser = (fun w c ->
    match c with
    | CUnit -> write_tag w 0uy
    | CBool b -> write_tag w 1uy; ser w b
    | CInt (i, b, sw) -> write_tag w 2uy; ser w i; ser w b; ser w sw
    | CFloat (f, x) -> write_tag w 3uy; ser w f; ser w x
    | CChar c -> write_tag w 4uy; ser w c
    | CString s -> write_tag w 5uy; ser w s);
  deser = (fun r ->
    match read_tag r with
    | 0uy -> CUnit
    | 1uy -> CBool (deser r)
    | 2uy ->
      let i : int = deser r in
      let b : int_base = deser r in
      let sw : option (signedness & iwidth) = deser r in
      CInt (i, b, sw)
    | 3uy ->
      let f : float_lit = deser r in
      let x : fwidth = deser r in
      CFloat (f, x)
    | 4uy -> CChar (deser r)
    | 5uy -> CString (deser r)
    | t -> bad_tag "constant" t);
}

instance serializable_ref_kind : serializable ref_kind = {
  ser = (fun w k -> write_tag w (match k with RManual -> 0uy | RGc -> 1uy));
  deser = (fun r ->
    match read_tag r with
    | 0uy -> RManual | 1uy -> RGc
    | t -> bad_tag "ref_kind" t);
}

(* Types *)

let rec ser_cty (w:writer) (t:cty) : ML unit =
  match t with
  | TVar a -> write_tag w 0uy; ser w a
  | TInt (s, x) -> write_tag w 1uy; ser w s; ser w x
  | TFloat x -> write_tag w 2uy; ser w x
  | TArrow (a, e, b) -> write_tag w 3uy; ser_cty w a; ser w e; ser_cty w b
  | TApp (n, ts) -> write_tag w 4uy; ser w n; ser_list ser_cty w ts
  | TConst c -> write_tag w 5uy; ser w c
  | TBuf t -> write_tag w 6uy; ser_cty w t
  | TInline t -> write_tag w 7uy; ser_cty w t
  | TRef (k, t) -> write_tag w 8uy; ser w k; ser_cty w t
  | TExn -> write_tag w 9uy
  | TTuple ts -> write_tag w 10uy; ser_list ser_cty w ts
  | TUnit -> write_tag w 11uy
  | TAny -> write_tag w 12uy

let rec deser_cty (r:reader) : ML cty =
  match read_tag r with
  | 0uy -> TVar (deser r)
  | 1uy ->
    let s : signedness = deser r in
    let x : iwidth = deser r in
    TInt (s, x)
  | 2uy -> TFloat (deser r)
  | 3uy ->
    let a = deser_cty r in
    let e : eff = deser r in
    let b = deser_cty r in
    TArrow (a, e, b)
  | 4uy ->
    let n : name = deser r in
    let ts = deser_list deser_cty r in
    TApp (n, ts)
  | 5uy -> TConst (deser r)
  | 6uy -> TBuf (deser_cty r)
  | 7uy -> TInline (deser_cty r)
  | 8uy ->
    let k : ref_kind = deser r in
    let t = deser_cty r in
    TRef (k, t)
  | 9uy -> TExn
  | 10uy -> TTuple (deser_list deser_cty r)
  | 11uy -> TUnit
  | 12uy -> TAny
  | t -> bad_tag "cty" t

instance serializable_cty : serializable cty = { ser = ser_cty; deser = deser_cty }

(* Patterns *)

let rec ser_pat (w:writer) (p:pat) : ML unit =
  match p with
  | PWild -> write_tag w 0uy
  | PVar x -> write_tag w 1uy; ser w x
  | PConst c -> write_tag w 2uy; ser w c
  | PCtor (n, ps) -> write_tag w 3uy; ser w n; ser_list ser_pat w ps
  | PRecord (n, fs) ->
    write_tag w 4uy; ser w n;
    ser_list (fun w (f, p) -> ser w f; ser_pat w p) w fs
  | PTuple ps -> write_tag w 5uy; ser_list ser_pat w ps
  | POr ps -> write_tag w 6uy; ser_list ser_pat w ps

let rec deser_pat (r:reader) : ML pat =
  match read_tag r with
  | 0uy -> PWild
  | 1uy -> PVar (deser r)
  | 2uy -> PConst (deser r)
  | 3uy ->
    let n : name = deser r in
    let ps = deser_list deser_pat r in
    PCtor (n, ps)
  | 4uy ->
    let n : name = deser r in
    let fs = deser_list (fun r -> let f : string = deser r in let p = deser_pat r in (f, p)) r in
    PRecord (n, fs)
  | 5uy -> PTuple (deser_list deser_pat r)
  | 6uy -> POr (deser_list deser_pat r)
  | t -> bad_tag "pat" t

instance serializable_pat : serializable pat = { ser = ser_pat; deser = deser_pat }

instance serializable_binder : serializable binder = {
  ser = (fun w b -> ser w b.b_name; ser w b.b_ty);
  deser = (fun r ->
    let b_name : string = deser r in
    let b_ty : cty = deser r in
    { b_name; b_ty });
}

(* Primitive operations *)

instance serializable_lifetime : serializable lifetime = {
  ser = (fun w l -> write_tag w (match l with LStack -> 0uy | LHeap -> 1uy));
  deser = (fun r ->
    match read_tag r with
    | 0uy -> LStack | 1uy -> LHeap
    | t -> bad_tag "lifetime" t);
}

instance serializable_op : serializable op = {
  ser = (fun w o ->
    match o with
    | Add -> write_tag w 0uy
    | AddW -> write_tag w 1uy
    | Sub -> write_tag w 2uy
    | SubW -> write_tag w 3uy
    | Mult -> write_tag w 4uy
    | MultW -> write_tag w 5uy
    | Div -> write_tag w 6uy
    | DivW -> write_tag w 7uy
    | Mod -> write_tag w 8uy
    | BOr -> write_tag w 9uy
    | BAnd -> write_tag w 10uy
    | BXor -> write_tag w 11uy
    | BShiftL -> write_tag w 12uy
    | BShiftR -> write_tag w 13uy
    | BNot -> write_tag w 14uy
    | Eq -> write_tag w 15uy
    | Neq -> write_tag w 16uy
    | Lt -> write_tag w 17uy
    | Lte -> write_tag w 18uy
    | Gt -> write_tag w 19uy
    | Gte -> write_tag w 20uy
    | And -> write_tag w 21uy
    | Or -> write_tag w 22uy
    | Not -> write_tag w 23uy
    | BufCreate l -> write_tag w 24uy; ser w l
    | BufRead -> write_tag w 25uy
    | BufWrite -> write_tag w 26uy
    | BufSub -> write_tag w 27uy
    | BufFree -> write_tag w 28uy
    | BufNull -> write_tag w 29uy
    | BufIsNull -> write_tag w 30uy
    | BufBlit -> write_tag w 31uy
    | BufLit -> write_tag w 32uy
    | BufUnconst -> write_tag w 33uy
    | Commented (a, b) -> write_tag w 34uy; ser w a; ser w b
    | RcInc -> write_tag w 35uy
    | RcDec -> write_tag w 36uy
    | RefNew -> write_tag w 37uy
    | RefGet -> write_tag w 38uy
    | RefSet -> write_tag w 39uy
    | RefPeek -> write_tag w 40uy
    | RefUnpeek -> write_tag w 41uy
    | Reset (n, bs) -> write_tag w 42uy; ser w n; ser w bs
    | Reuse (a, b) -> write_tag w 43uy; ser w a; ser w b
    | ResetFree -> write_tag w 44uy
    | Update (n, is) -> write_tag w 45uy; ser w n; ser w is
    | IArr s -> write_tag w 46uy; ser w s
    | Dyn s -> write_tag w 47uy; ser w s
    | PBuf s -> write_tag w 48uy; ser w s
    | ExnRaise -> write_tag w 49uy
    | ExnPending -> write_tag w 50uy
    | ExnTake -> write_tag w 51uy
    | ExnExit -> write_tag w 52uy
    | ClosureNew -> write_tag w 53uy
    | ClosureCall -> write_tag w 54uy);
  deser = (fun r ->
    match read_tag r with
    | 0uy -> Add
    | 1uy -> AddW
    | 2uy -> Sub
    | 3uy -> SubW
    | 4uy -> Mult
    | 5uy -> MultW
    | 6uy -> Div
    | 7uy -> DivW
    | 8uy -> Mod
    | 9uy -> BOr
    | 10uy -> BAnd
    | 11uy -> BXor
    | 12uy -> BShiftL
    | 13uy -> BShiftR
    | 14uy -> BNot
    | 15uy -> Eq
    | 16uy -> Neq
    | 17uy -> Lt
    | 18uy -> Lte
    | 19uy -> Gt
    | 20uy -> Gte
    | 21uy -> And
    | 22uy -> Or
    | 23uy -> Not
    | 24uy -> BufCreate (deser r)
    | 25uy -> BufRead
    | 26uy -> BufWrite
    | 27uy -> BufSub
    | 28uy -> BufFree
    | 29uy -> BufNull
    | 30uy -> BufIsNull
    | 31uy -> BufBlit
    | 32uy -> BufLit
    | 33uy -> BufUnconst
    | 34uy ->
      let a : string = deser r in
      let b : string = deser r in
      Commented (a, b)
    | 35uy -> RcInc
    | 36uy -> RcDec
    | 37uy -> RefNew
    | 38uy -> RefGet
    | 39uy -> RefSet
    | 40uy -> RefPeek
    | 41uy -> RefUnpeek
    | 42uy ->
      let n : name = deser r in
      let bs : list bool = deser r in
      Reset (n, bs)
    | 43uy ->
      let a : name = deser r in
      let b : name = deser r in
      Reuse (a, b)
    | 44uy -> ResetFree
    | 45uy ->
      let n : name = deser r in
      let is : list int = deser r in
      Update (n, is)
    | 46uy -> IArr (deser r)
    | 47uy -> Dyn (deser r)
    | 48uy -> PBuf (deser r)
    | 49uy -> ExnRaise
    | 50uy -> ExnPending
    | 51uy -> ExnTake
    | 52uy -> ExnExit
    | 53uy -> ClosureNew
    | 54uy -> ClosureCall
    | t -> bad_tag "op" t);
}

instance serializable_prim_ty : serializable prim_ty = {
  ser = (fun w p ->
    match p with
    | PInt (s, x) -> write_tag w 0uy; ser w s; ser w x
    | PFloat x -> write_tag w 1uy; ser w x);
  deser = (fun r ->
    match read_tag r with
    | 0uy ->
      let s : signedness = deser r in
      let x : iwidth = deser r in
      PInt (s, x)
    | 1uy -> PFloat (deser r)
    | t -> bad_tag "prim_ty" t);
}

instance serializable_prim_op : serializable prim_op = {
  ser = (fun w p -> ser w p.po_op; ser w p.po_ty);
  deser = (fun r ->
    let po_op : op = deser r in
    let po_ty : option prim_ty = deser r in
    { po_op; po_ty });
}

(* Expressions *)

let rec ser_expr (w:writer) (e:expr) : ML unit =
  ser_expr' w e.e; ser w e.ty; ser w e.eff

and ser_expr' (w:writer) (e:expr') : ML unit =
  match e with
  | EConst c -> write_tag w 0uy; ser w c
  | EVar x -> write_tag w 1uy; ser w x
  | EQual (n, ts) -> write_tag w 2uy; ser w n; ser w ts
  | ELet (x, t, e1, e2) -> write_tag w 3uy; ser w x; ser w t; ser_expr w e1; ser_expr w e2
  | EApp (f, args) -> write_tag w 4uy; ser_expr w f; ser_list ser_expr w args
  | EFun (bs, body) -> write_tag w 5uy; ser w bs; ser_expr w body
  | EMatch (s, brs) -> write_tag w 6uy; ser_expr w s; ser_list ser_branch w brs
  | EIf (c, t, f) -> write_tag w 7uy; ser_expr w c; ser_expr w t; ser_expr w f
  | ESeq (a, b) -> write_tag w 8uy; ser_expr w a; ser_expr w b
  | ECtor (n, args) -> write_tag w 9uy; ser w n; ser_list ser_expr w args
  | ETuple es -> write_tag w 10uy; ser_list ser_expr w es
  | ERecord (n, fs) ->
    write_tag w 11uy; ser w n;
    ser_list (fun w (f, e) -> ser w f; ser_expr w e) w fs
  | EProj (e, n, f) -> write_tag w 12uy; ser_expr w e; ser w n; ser w f
  | EDiscrim (e, n) -> write_tag w 13uy; ser_expr w e; ser w n
  | ECoerce (e, t) -> write_tag w 14uy; ser_expr w e; ser w t
  | ECast (e, t) -> write_tag w 15uy; ser_expr w e; ser w t
  | EAny -> write_tag w 16uy
  | EAbort s -> write_tag w 17uy; ser w s
  | EUnreachable s -> write_tag w 18uy; ser w s
  | EOp (o, args) -> write_tag w 19uy; ser w o; ser_list ser_expr w args
  | EWhile (c, b) -> write_tag w 20uy; ser_expr w c; ser_expr w b
  | ERaise e -> write_tag w 21uy; ser_expr w e
  | ETry (e, brs) -> write_tag w 22uy; ser_expr w e; ser_list ser_branch w brs

and ser_branch (w:writer) (b:branch) : ML unit =
  let (p, g, e) = b in
  ser w p; ser_option ser_expr w g; ser_expr w e

let rec deser_expr (r:reader) : ML expr =
  let e = deser_expr' r in
  let ty : cty = deser r in
  let eff : eff = deser r in
  { e; ty; eff }

and deser_expr' (r:reader) : ML expr' =
  match read_tag r with
  | 0uy -> EConst (deser r)
  | 1uy -> EVar (deser r)
  | 2uy ->
    let n : name = deser r in
    let ts : list cty = deser r in
    EQual (n, ts)
  | 3uy ->
    let x : string = deser r in
    let t : cty = deser r in
    let e1 = deser_expr r in
    let e2 = deser_expr r in
    ELet (x, t, e1, e2)
  | 4uy ->
    let f = deser_expr r in
    let args = deser_list deser_expr r in
    EApp (f, args)
  | 5uy ->
    let bs : list binder = deser r in
    let body = deser_expr r in
    EFun (bs, body)
  | 6uy ->
    let s = deser_expr r in
    let brs = deser_list deser_branch r in
    EMatch (s, brs)
  | 7uy ->
    let c = deser_expr r in
    let t = deser_expr r in
    let f = deser_expr r in
    EIf (c, t, f)
  | 8uy ->
    let a = deser_expr r in
    let b = deser_expr r in
    ESeq (a, b)
  | 9uy ->
    let n : name = deser r in
    let args = deser_list deser_expr r in
    ECtor (n, args)
  | 10uy -> ETuple (deser_list deser_expr r)
  | 11uy ->
    let n : name = deser r in
    let fs = deser_list (fun r -> let f : string = deser r in let e = deser_expr r in (f, e)) r in
    ERecord (n, fs)
  | 12uy ->
    let e = deser_expr r in
    let n : name = deser r in
    let f : string = deser r in
    EProj (e, n, f)
  | 13uy ->
    let e = deser_expr r in
    let n : name = deser r in
    EDiscrim (e, n)
  | 14uy ->
    let e = deser_expr r in
    let t : cty = deser r in
    ECoerce (e, t)
  | 15uy ->
    let e = deser_expr r in
    let t : cty = deser r in
    ECast (e, t)
  | 16uy -> EAny
  | 17uy -> EAbort (deser r)
  | 18uy -> EUnreachable (deser r)
  | 19uy ->
    let o : prim_op = deser r in
    let args = deser_list deser_expr r in
    EOp (o, args)
  | 20uy ->
    let c = deser_expr r in
    let b = deser_expr r in
    EWhile (c, b)
  | 21uy -> ERaise (deser_expr r)
  | 22uy ->
    let e = deser_expr r in
    let brs = deser_list deser_branch r in
    ETry (e, brs)
  | t -> bad_tag "expr'" t

and deser_branch (r:reader) : ML branch =
  let p : pat = deser r in
  let g = deser_option deser_expr r in
  let e = deser_expr r in
  (p, g, e)

instance serializable_expr : serializable expr = { ser = ser_expr; deser = deser_expr }

(* Declarations *)

instance serializable_flag : serializable flag = {
  ser = (fun w f ->
    match f with
    | Rec ns -> write_tag w 0uy; ser w ns
    | Private -> write_tag w 1uy
    | Root -> write_tag w 2uy
    | Entrypoint -> write_tag w 3uy
    | NoNewtype -> write_tag w 4uy
    | Inline -> write_tag w 5uy
    | Erased -> write_tag w 6uy
    | Comment s -> write_tag w 7uy; ser w s
    | Prologue s -> write_tag w 8uy; ser w s
    | Epilogue s -> write_tag w 9uy; ser w s
    | ClosurePrologue s -> write_tag w 10uy; ser w s
    | ClosureGuard s -> write_tag w 11uy; ser w s
    | Guard s -> write_tag w 12uy; ser w s
    | IfDef s -> write_tag w 13uy; ser w s
    | CMacro -> write_tag w 14uy
    | CIfDef -> write_tag w 15uy
    | CReference -> write_tag w 16uy
    | CInline -> write_tag w 17uy
    | Deriving s -> write_tag w 18uy; ser w s
    | Realized -> write_tag w 19uy
    | Modelled -> write_tag w 20uy
    | NoUnfold -> write_tag w 21uy
    | Extern (a, b) -> write_tag w 22uy; ser w a; ser w b
    | SourceRecord -> write_tag w 23uy
    | CherryBoxed -> write_tag w 24uy
    | Existential (a, b) -> write_tag w 25uy; ser w a; ser w b
    | Imported (u, h) -> write_tag w 26uy; ser w u; ser w h
    | CallArity bs -> write_tag w 27uy; ser w bs
    | Member (n, s) -> write_tag w 28uy; ser w n; ser w s
    | CherryConv bs -> write_tag w 29uy; ser w bs
    | CherryMode ms -> write_tag w 30uy; ser w ms
    | CName s -> write_tag w 31uy; ser w s
    | DeclareInCHeader -> write_tag w 32uy
    | StaticAssert s -> write_tag w 33uy; ser w s);
  deser = (fun r ->
    match read_tag r with
    | 0uy -> Rec (deser r)
    | 1uy -> Private
    | 2uy -> Root
    | 3uy -> Entrypoint
    | 4uy -> NoNewtype
    | 5uy -> Inline
    | 6uy -> Erased
    | 7uy -> Comment (deser r)
    | 8uy -> Prologue (deser r)
    | 9uy -> Epilogue (deser r)
    | 10uy -> ClosurePrologue (deser r)
    | 11uy -> ClosureGuard (deser r)
    | 12uy -> Guard (deser r)
    | 13uy -> IfDef (deser r)
    | 14uy -> CMacro
    | 15uy -> CIfDef
    | 16uy -> CReference
    | 17uy -> CInline
    | 18uy -> Deriving (deser r)
    | 19uy -> Realized
    | 20uy -> Modelled
    | 21uy -> NoUnfold
    | 22uy ->
      let a : option string = deser r in
      let b : option string = deser r in
      Extern (a, b)
    | 23uy -> SourceRecord
    | 24uy -> CherryBoxed
    | 25uy ->
      let a : string = deser r in
      let b : string = deser r in
      Existential (a, b)
    | 26uy ->
      let u : string = deser r in
      let h : option string = deser r in
      Imported (u, h)
    | 27uy -> CallArity (deser r)
    | 28uy ->
      let n : name = deser r in
      let s : string = deser r in
      Member (n, s)
    | 29uy -> CherryConv (deser r)
    | 30uy -> CherryMode (deser r)
    | 31uy -> CName (deser r)
    | 32uy -> DeclareInCHeader
    | 33uy -> StaticAssert (deser r)
    | t -> bad_tag "flag" t);
}

instance serializable_tydef : serializable tydef = {
  ser = (fun w d ->
    match d with
    | TAbbrev t -> write_tag w 0uy; ser w t
    | TRecord fs -> write_tag w 1uy; ser w fs
    | TVariant cs -> write_tag w 2uy; ser w cs
    | TAbstract -> write_tag w 3uy);
  deser = (fun r ->
    match read_tag r with
    | 0uy -> TAbbrev (deser r)
    | 1uy -> TRecord (deser r)
    | 2uy -> TVariant (deser r)
    | 3uy -> TAbstract
    | t -> bad_tag "tydef" t);
}

instance serializable_dtype : serializable dtype = {
  ser = (fun w d -> ser w d.dt_name; ser w d.dt_params; ser w d.dt_body; ser w d.dt_flags);
  deser = (fun r ->
    let dt_name : name = deser r in
    let dt_params : list string = deser r in
    let dt_body : tydef = deser r in
    let dt_flags : list flag = deser r in
    { dt_name; dt_params; dt_body; dt_flags });
}

instance serializable_dlet : serializable dlet = {
  ser = (fun w d ->
    ser w d.dl_name; ser w d.dl_typars; ser w d.dl_binders; ser w d.dl_ret;
    ser w d.dl_eff; ser w d.dl_body; ser w d.dl_flags);
  deser = (fun r ->
    let dl_name : name = deser r in
    let dl_typars : list string = deser r in
    let dl_binders : list binder = deser r in
    let dl_ret : cty = deser r in
    let dl_eff : eff = deser r in
    let dl_body : expr = deser r in
    let dl_flags : list flag = deser r in
    { dl_name; dl_typars; dl_binders; dl_ret; dl_eff; dl_body; dl_flags });
}

instance serializable_dexternal : serializable dexternal = {
  ser = (fun w d ->
    ser w d.dx_name; ser w d.dx_typars; ser w d.dx_ty; ser w d.dx_target;
    ser w d.dx_header; ser w d.dx_flags);
  deser = (fun r ->
    let dx_name : name = deser r in
    let dx_typars : list string = deser r in
    let dx_ty : cty = deser r in
    let dx_target : option string = deser r in
    let dx_header : option string = deser r in
    let dx_flags : list flag = deser r in
    { dx_name; dx_typars; dx_ty; dx_target; dx_header; dx_flags });
}

instance serializable_dexn : serializable dexn = {
  ser = (fun w d -> ser w d.de_name; ser w d.de_args; ser w d.de_flags);
  deser = (fun r ->
    let de_name : name = deser r in
    let de_args : list cty = deser r in
    let de_flags : list flag = deser r in
    { de_name; de_args; de_flags });
}

instance serializable_dmodule : serializable dmodule = {
  ser = (fun w d ->
    ser w d.dm_name; ser w d.dm_functor; ser w d.dm_types; ser w d.dm_values;
    ser w d.dm_flags);
  deser = (fun r ->
    let dm_name : name = deser r in
    let dm_functor : string = deser r in
    let dm_types : list (string & cty) = deser r in
    let dm_values : list (string & name) = deser r in
    let dm_flags : list flag = deser r in
    { dm_name; dm_functor; dm_types; dm_values; dm_flags });
}

instance serializable_decl : serializable decl = {
  ser = (fun w d ->
    match d with
    | DType d -> write_tag w 0uy; ser w d
    | DLet d -> write_tag w 1uy; ser w d
    | DExternal d -> write_tag w 2uy; ser w d
    | DExn d -> write_tag w 3uy; ser w d
    | DModule d -> write_tag w 4uy; ser w d);
  deser = (fun r ->
    match read_tag r with
    | 0uy -> DType (deser r)
    | 1uy -> DLet (deser r)
    | 2uy -> DExternal (deser r)
    | 3uy -> DExn (deser r)
    | 4uy -> DModule (deser r)
    | t -> bad_tag "decl" t);
}

(* Layouts *)

instance serializable_slot : serializable slot = {
  ser = (fun w s ->
    match s with
    | S_erased -> write_tag w 0uy
    | S_at i -> write_tag w 1uy; ser w i);
  deser = (fun r ->
    match read_tag r with
    | 0uy -> S_erased
    | 1uy -> S_at (deser r)
    | t -> bad_tag "slot" t);
}

instance serializable_ctor_layout : serializable ctor_layout = {
  ser = (fun w c ->
    ser w c.cl_name; ser w c.cl_tag; ser w c.cl_slots; ser w c.cl_arity; ser w c.cl_fields);
  deser = (fun r ->
    let cl_name : name = deser r in
    let cl_tag : option int = deser r in
    let cl_slots : list slot = deser r in
    let cl_arity : int = deser r in
    let cl_fields : list (string & cty) = deser r in
    { cl_name; cl_tag; cl_slots; cl_arity; cl_fields });
}

instance serializable_newtype_layout : serializable newtype_layout = {
  ser = (fun w n -> ser w n.nt_ctor; ser w n.nt_field; ser w n.nt_index; ser w n.nt_ty);
  deser = (fun r ->
    let nt_ctor : name = deser r in
    let nt_field : string = deser r in
    let nt_index : int = deser r in
    let nt_ty : cty = deser r in
    { nt_ctor; nt_field; nt_index; nt_ty });
}

instance serializable_layout : serializable layout = {
  ser = (fun w l ->
    match l with
    | L_erased -> write_tag w 0uy
    | L_newtype n -> write_tag w 1uy; ser w n
    | L_struct cs -> write_tag w 2uy; ser w cs
    | L_abbrev t -> write_tag w 3uy; ser w t
    | L_opaque -> write_tag w 4uy);
  deser = (fun r ->
    match read_tag r with
    | 0uy -> L_erased
    | 1uy -> L_newtype (deser r)
    | 2uy -> L_struct (deser r)
    | 3uy -> L_abbrev (deser r)
    | 4uy -> L_opaque
    | t -> bad_tag "layout" t);
}

instance serializable_expansion : serializable expansion = {
  ser = (fun w x ->
    ser w x.ex_ty; ser w x.ex_type; ser w x.ex_ctor; ser w x.ex_src; ser w x.ex_dst);
  deser = (fun r ->
    let ex_ty : cty = deser r in
    let ex_type : name = deser r in
    let ex_ctor : option name = deser r in
    let ex_src : list (string & cty) = deser r in
    let ex_dst : list (string & cty) = deser r in
    { ex_ty; ex_type; ex_ctor; ex_src; ex_dst });
}

instance serializable_type_info : serializable type_info = {
  ser = (fun w t ->
    ser w t.ti_erased; ser w t.ti_layout; ser w t.ti_ctors; ser w t.ti_record;
    ser w t.ti_plans);
  deser = (fun r ->
    let ti_erased : bool = deser r in
    let ti_layout : layout = deser r in
    let ti_ctors : list ctor_layout = deser r in
    let ti_record : bool = deser r in
    let ti_plans : list (name & fplan) = deser r in
    { ti_erased; ti_layout; ti_ctors; ti_record; ti_plans });
}
