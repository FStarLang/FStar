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

module FStarC.Custard.Rename

open FStarC
open FStarC.Effect
open FStarC.List
open FStarC.Class.Show
open FStarC.Custard.Syntax

module B = FStarC.Custard.Builtins
module HashTable = FStarC.HashTable
module String = FStarC.String
module Util = FStarC.Util

(* Everything a local name may need to be looked up against: the renaming in
   force, and the names already taken in the enclosing scope. *)
type scope = {
  sub:  list (string & string);
  used: list string;
}

let empty_scope : scope = { sub = []; used = [] }

(* The name a binder should ideally get.  [Syntax.base_name] removes the
   uniquifying suffix that extraction added; what is left is the [ppname] the
   programmer wrote, except for the [uu____NNN] that F* invents for a binder
   the programmer wrote as [_], whose digits are just as volatile as the
   suffix we are removing and are collapsed too.

   The [uu__] prefix also marks a temporary the compiler introduced and would
   rather not see in the output (Custard's own ANF temporaries, and a local
   [let] marked [CInline]): [uu__tmp] is spelled [tmp] and [uu___break] is
   spelled [_break].  For karamel the prefix is not noise but the contract:
   karamel attempts to inline every binder whose name starts with [uu__]
   ([Helpers.is_uu]), and renumbers them itself, so there it is kept. *)
let keeps_uu_prefix () : ML bool =
  match Options.codegen_name () with
  | "KrmlC" | "KrmlRust" -> true
  | _ -> false

let is_digits (s:string) : ML bool =
  let digits = String.list_of_string "0123456789" in
  s <> "" && (String.list_of_string s |> List.for_all (fun c -> List.mem c digits))

(* [uu__] followed by nothing a programmer wrote: F*'s [uu____NNN], and the
   [uu__tmp] of Custard's own ANF pass. *)
let is_anonymous_uu (b:string) : ML bool =
  let chars = String.list_of_string "_0123456789" in
  b = "uu__tmp" ||
  (Util.starts_with b "uu__" &&
   String.list_of_string (String.substring b 4 (String.length b - 4))
   |> List.for_all (fun c -> List.mem c chars))

(* A name invented for a [let] the programmer did not write: [__anf<n>] for a
   stateful subexpression Pulse hoists (Pulse.Checker.Base.fresh_anf_name),
   [_letpattern] for the scrutinee of [let (x, y) = e], an anonymous [uu__]
   name, and the scrutinee of an [if] or [match] with a monadic operator. *)
let is_generated (b:string) : ML bool =
  b = "_letpattern" ||
  (Util.starts_with b "__anf" &&
   is_digits (String.substring b 5 (String.length b - 5))) ||
  (not (keeps_uu_prefix ()) &&
   (is_anonymous_uu b || b = "uu___if_op_head" || b = "uu___match_op_head"))

let preferred (x:string) : ML string =
  let b = base_name x in
  if b = "" then "x"
  else if is_generated b then "tmp"
  else if Util.starts_with b "uu__" && not (keeps_uu_prefix ())
  then String.substring b 4 (String.length b - 4)
  else b

let taken (s:scope) (x:string) : ML bool =
  List.existsb (fun u -> u = x) s.used

let rec pick (s:scope) (b:string) (i:int) : ML string =
  let cand = if i = 0 then b else b ^ show i in
  if taken s cand then pick s b (i + 1) else cand

let bind_as (s:scope) (x:string) (want:string) : ML (string & scope) =
  let n = pick s want 0 in
  (n, { sub = (x, n) :: s.sub; used = n :: s.used })

(* Bind [x], returning the name it gets and the scope its body sees. *)
let bind (s:scope) (x:string) : ML (string & scope) =
  bind_as s x (preferred x)

let lookup (s:scope) (x:string) : ML string =
  match List.tryFind (fun (a, _) -> a = x) s.sub with
  | Some (_, n) -> n
  (* Not bound here: either a type variable used inside a value scope, or --
     if this ever fires -- a bug.  Falling back on the preferred name keeps
     the output free of uniquifying suffixes either way. *)
  | None -> preferred x

let rec bind_all (s:scope) (xs:list string) : ML (list string & scope) =
  match xs with
  | [] -> ([], s)
  | x :: xs ->
    let n, s = bind s x in
    let ns, s = bind_all s xs in
    (n :: ns, s)

(* -------------------------------------------------------------------- *)
(* Types                                                                *)
(* -------------------------------------------------------------------- *)

let rec rn_cty (ts:scope) (c:cty) : ML cty =
  match c with
  | TVar x -> TVar (lookup ts x)
  | TArrow (a, e, b) -> TArrow (rn_cty ts a, e, rn_cty ts b)
  | TApp (n, args) -> TApp (n, args |> List.map (rn_cty ts))
  | TBuf t -> TBuf (rn_cty ts t)
  | TRef (k, t) -> TRef (k, rn_cty ts t)
  | TInline t -> TInline (rn_cty ts t)
  | TTuple cs -> TTuple (cs |> List.map (rn_cty ts))
  | c -> c

(* -------------------------------------------------------------------- *)
(* Expressions                                                          *)
(* -------------------------------------------------------------------- *)

(* Field names live in their constructor's namespace, not the enclosing term's,
   so they are renamed once per declaration and the result recorded here for
   the [ERecord]/[EProj] nodes that mention them. *)
let field_key (n:name) (f:string) : ML string = string_of_name n ^ "." ^ f

let rn_field (fields:HashTable.t string string) (n:name) (f:string) : ML string =
  match HashTable.try_find fields (field_key n f) with
  | Some f' -> f'
  | None -> preferred f

let rec rn_pat (fields:HashTable.t string string) (s:scope) (p:pat) : ML (pat & scope) =
  match p with
  | PWild
  | PConst _ -> (p, s)
  | PVar x ->
    let n, s = bind s x in
    (PVar n, s)
  | PCtor (n, ps) ->
    let ps, s = rn_pats fields s ps in
    (PCtor (n, ps), s)
  | PRecord (n, fs) ->
    (* The field names are renamed the same way [ERecord]'s are: keyed on the
       type, because that is where the declaration puts them. *)
    let fs, s = List.fold_left (fun (acc, s) (f, q) ->
      let q, s = rn_pat fields s q in
      (acc @ [(rn_field fields n f, q)], s)) ([], s) fs in
    (PRecord (n, fs), s)
  | PTuple ps ->
    let ps, s = rn_pats fields s ps in
    (PTuple ps, s)
  (* The alternatives of an or-pattern bind the same names, so threading the
     scope through them is the same as renaming each separately. *)
  | POr ps ->
    let ps, s = rn_pats fields s ps in
    (POr ps, s)

and rn_pats (fields:HashTable.t string string) (s:scope) (ps:list pat) : ML (list pat & scope) =
  match ps with
  | [] -> ([], s)
  | p :: ps ->
    let p, s = rn_pat fields s p in
    let ps, s = rn_pats fields s ps in
    (p :: ps, s)

(* Past this length a derived name is harder to read than what it describes. *)
let max_hint_length : int = 40

(* The first [n] characters of [s], less any [_] the cut leaves at the end. *)
let truncate_hint (n:int) (s:string) : ML string =
  let rec trim_end (s:string) : ML string =
    if Util.ends_with s "_"
    then trim_end (String.substring s 0 (String.length s - 1)) else s in
  if String.length s <= n then s else trim_end (String.substring s 0 n)

(* [a_b], cut to [max_hint_length].  [a] is cut first, and [b] only past half
   of the length.  Falling back on [a] alone would not do: that is the name of
   something else, such as the function whose result this is. *)
let join_hint (a b:string) : ML string =
  let rec trim (s:string) : ML string =
    if Util.starts_with s "_"
    then trim (String.substring s 1 (String.length s - 1)) else s in
  let b = trim b in
  let room (s:string) : ML int = max_hint_length - 1 - String.length s in
  let half = max_hint_length / 2 in
  let b = truncate_hint (if room a > half then room a else half) b in
  truncate_hint (room b) a ^ "_" ^ b

let value_hint (a:string) : ML string =
  if Util.ends_with a "_val" then a else join_hint a "val"

(* [s.(i)] at a type whose indexing is a function, such as a slice. *)
let is_index_op (n:name) : bool =
  n.id = "op_Dot_Lparen_Rparen" || n.id = "op_Array_Access"

(* A name describing the value of [x]: [a_i] for [a[i]], [p_f] for [p.f],
   [f_result] for a call of [f], and [r] for [!r], so that [a[!i]] is [a_i]
   too.  [None] for anything without an obvious description.  [x] has already
   been renamed, so its variables are spelled as the reader sees them. *)
let rec hint (x:expr) : ML (option string) =
  match x.e with
  | EVar v -> Some v
  | EConst (CInt (n, _, _)) when n >= 0 -> Some (show n)
  | EQual (n, _) when not (Util.starts_with n.id "op_") -> Some n.id
  | ECast (e, _) | ECoerce (e, _) -> hint e
  | EProj (e, _, f) ->
    (match hint e with
     | Some h -> Some (join_hint h f)
     | None -> None)
  | EOp ({ po_op = BufRead }, [b; i]) ->
    (match hint b, b.ty, hint i with
     | None, _, _ -> None
     | Some h, TRef _, _
     | Some h, _, None -> Some h
     | Some h, _, Some i -> Some (join_hint h i))
  | EApp ({ e = EQual (n, _) }, [b; i]) when is_index_op n ->
    (match hint b, hint i with
     | Some h, Some i -> Some (join_hint h i)
     | h, _ -> h)
  | EApp (f, _) ->
    (match f.e with
     | EVar _ | EQual _ ->
       (match hint f with
        | Some h -> Some (join_hint h "result")
        | None -> None)
     | _ -> None)
  | _ -> None

(* Whether [hint] describes [x] by the name of something in scope alone. *)
let rec is_bare (x:expr) : ML bool =
  match x.e with
  | EVar _ | EQual _ -> true
  | ECast (e, _) | ECoerce (e, _) -> is_bare e
  | EOp ({ po_op = BufRead }, [b; i]) ->
    (match b.ty with
     | TRef _ -> true
     | _ -> None? (hint i))
  | EApp ({ e = EQual (n, _) }, [_; i]) when is_index_op n -> None? (hint i)
  | _ -> false

let op_hint (o:op) : option string =
  match o with
  | Add | AddW -> Some "add"
  | Sub | SubW -> Some "sub"
  | Mult | MultW -> Some "mul"
  | Div | DivW -> Some "div"
  | Mod -> Some "mod"
  | BOr | Or -> Some "or"
  | BAnd | And -> Some "and"
  | BXor -> Some "xor"
  | BShiftL -> Some "shl"
  | BShiftR -> Some "shr"
  | BNot | Not -> Some "not"
  | Eq -> Some "eq"
  | Neq -> Some "ne"
  | Lt -> Some "lt"
  | Lte -> Some "lte"
  | Gt -> Some "gt"
  | Gte -> Some "gte"
  | _ -> None

(* [plus_result] for [x + y].  Separate from [hint] so that it only names a
   whole initializer: [a[i + 1]] is [a_val] and not [a_plus_result]. *)
let rec operator_hint (x:expr) : ML (option string) =
  let result (h:string) : ML (option string) = Some (join_hint h "result") in
  match x.e with
  | ECast (e, _) | ECoerce (e, _) -> operator_hint e
  | EOp (o, _) ->
    (match op_hint o.po_op with
     | Some h -> result h
     | None -> None)
  | EApp ({ e = EQual (n, _) }, _) when Util.starts_with n.id "op_" ->
    result (String.lowercase (String.substring n.id 3 (String.length n.id - 3)))
  | _ -> None

(* The name for a [let] of [x] to the renamed [e1].  A read of [r] is [r_val]
   and not [r]: that variable is in scope, so the result would be [r1], which
   looks like a second reference. *)
let preferred_let (x:string) (e1:expr) : ML string =
  if is_generated (base_name x) then
    match hint e1, operator_hint e1 with
    (* A bare literal is no name. *)
    | Some h, _ when not (is_digits h) ->
      if is_bare e1 then value_hint h else h
    | _, Some h -> h
    | _ -> preferred x
  else preferred x

let rec rn_expr (fields:HashTable.t string string) (ts:scope) (s:scope) (x:expr) : ML expr =
  let go = rn_expr fields ts s in
  let ty = rn_cty ts x.ty in
  let e =
    match x.e with
    | EConst _
    | EAny
    | EAbort _ | EUnreachable _ -> x.e

    | EVar v -> EVar (lookup s v)
    | EQual (n, args) -> EQual (n, args |> List.map (rn_cty ts))

    | ELet (v, t, e1, e2) ->
      let t = rn_cty ts t in
      let e1 = go e1 in
      let v', s' = bind_as s v (preferred_let v e1) in
      ELet (v', t, e1, rn_expr fields ts s' e2)

    | EFun (bs, body) ->
      let bs, s' = rn_binders ts s bs in
      EFun (bs, rn_expr fields ts s' body)

    | EApp (h, args) -> EApp (go h, args |> List.map go)
    | EMatch (scrut, brs) ->
      EMatch (go scrut, brs |> List.map (rn_branch fields ts s))
    | EIf (c, t1, t2) -> EIf (go c, go t1, go t2)
    | ESeq (e1, e2) -> ESeq (go e1, go e2)
    | ECtor (n, es) -> ECtor (n, es |> List.map go)
    | ETuple es -> ETuple (es |> List.map go)
    | ERecord (n, fs) ->
      ERecord (n, fs |> List.map (fun (f, e) -> (rn_field fields n f, go e)))
    | EProj (e1, n, f) -> EProj (go e1, n, rn_field fields n f)
    | EDiscrim (e1, n) -> EDiscrim (go e1, n)
    | ECast (e1, t) -> ECast (go e1, rn_cty ts t)
    | ECoerce (e1, t) -> ECoerce (go e1, rn_cty ts t)
    | EOp (o, es) -> EOp (o, es |> List.map go)
    | EWhile (c, b) -> EWhile (go c, go b)
    | ERaise e1 -> ERaise (go e1)
    | ETry (e1, brs) -> ETry (go e1, brs |> List.map (rn_branch fields ts s))
  in
  { x with e = e; ty = ty }

and rn_branch (fields:HashTable.t string string) (ts:scope) (s:scope) (br:branch) : ML branch =
  let p, g, b = br in
  let p, s = rn_pat fields s p in
  (p, (match g with None -> None | Some g -> Some (rn_expr fields ts s g)),
   rn_expr fields ts s b)

and rn_binders (ts:scope) (s:scope) (bs:list binder) : ML (list binder & scope) =
  match bs with
  | [] -> ([], s)
  | b :: bs ->
    let t = rn_cty ts b.b_ty in
    let n, s = bind s b.b_name in
    let bs, s = rn_binders ts s bs in
    ({ b_name = n; b_ty = t } :: bs, s)

(* -------------------------------------------------------------------- *)
(* Declarations                                                         *)
(* -------------------------------------------------------------------- *)

(* A constructor's fields are a scope of their own, so they are renamed in one
   pass over the declaration and the result is published in [fields] for the
   accessors elsewhere in the program to find. *)
let rn_fields (fields:HashTable.t string string) (n:name) (ts:scope)
              (fs:list (string & cty)) : ML (list (string & cty)) =
  let rec go (s:scope) (fs:list (string & cty)) : ML (list (string & cty)) =
    match fs with
    | [] -> []
    | (f, c) :: fs ->
      let f', s = bind s f in
      HashTable.add fields (field_key n f) f';
      (f', rn_cty ts c) :: go s fs in
  go empty_scope fs

let rn_tydef (fields:HashTable.t string string) (self:name) (ts:scope) (b:tydef) : ML tydef =
  match b with
  | TAbbrev c -> TAbbrev (rn_cty ts c)
  | TRecord fs -> TRecord (rn_fields fields self ts fs)
  | TVariant cs -> TVariant (cs |> List.map (fun (cn, fs) -> (cn, rn_fields fields cn ts fs)))
  | TAbstract -> TAbstract

(* Types have to be renamed before terms: a term that reads a field needs the
   field's new name, and the declaration it belongs to may come later in the
   program order. *)
let rn_types (fields:HashTable.t string string) (d:decl) : ML decl =
  match d with
  | DType t ->
    let params, ts = bind_all empty_scope t.dt_params in
    DType { t with dt_params = params; dt_body = rn_tydef fields t.dt_name ts t.dt_body }
  | d -> d

(* The type variables a definition mentions, in order of first occurrence. *)
let free_tvars_decl (bs:list binder) (ret:cty) (body:expr) : ML (list string) =
  let acc : ref (list string) = alloc [] in
  let add (x:string) : ML unit =
    if not (List.existsb (fun y -> y = x) !acc) then acc := !acc @ [x] in
  let rec ty (c:cty) : ML unit =
    match c with
    | TVar x -> add x
    | TArrow (a, _, b) -> ty a; ty b
    | TApp (_, args) | TTuple args -> List.iter ty args
    | TBuf t | TRef (_, t) | TInline t -> ty t
    | _ -> () in
  let rec ex (x:expr) : ML unit =
    ty x.ty;
    (match x.e with
     | EQual (_, args) -> List.iter ty args
     | ELet (_, t, _, _) | ECast (_, t) | ECoerce (_, t) -> ty t
     | EFun (bs, _) -> bs |> List.iter (fun b -> ty b.b_ty)
     | _ -> ());
    iter_children ex x in
  bs |> List.iter (fun b -> ty b.b_ty);
  ty ret;
  ex body;
  !acc

(* The names a definition's locals must avoid because it refers to a global so
   called.  karamel prints a local verbatim, and a global without its module in
   Rust and under [-no-prefix] in C, so a local of that name captures it.  The
   other backends rename locals away from globals when printing. *)
let captured_globals (body:expr) : ML (list string) =
  let is_krml = match Options.codegen_name () with
                | "KrmlC" | "KrmlRust" -> true
                | _ -> false in
  if not is_krml then []
  else begin
    let acc : ref (list string) = alloc [] in
    let add (x:string) : ML unit =
      if not (List.existsb (fun y -> y = x) !acc) then acc := x :: !acc in
    let rec go (x:expr) : ML unit =
      (match x.e with
       | EQual (n, _) ->
         (* As [PrintKrml.lident_of_name] spells it. *)
         let _, id = B.krml_compat_name n.ns n.id in
         add (match n.spec with
              | None -> id
              | Some s -> id ^ "__" ^ s)
       | _ -> ());
      iter_children go x in
    go body;
    !acc
  end

let rn_terms (fields:HashTable.t string string) (d:decl) : ML decl =
  match d with
  | DType _ -> d
  | DLet l ->
    let typars, ts = bind_all empty_scope l.dl_typars in
    (* A specialization may mention type variables it does not bind: without
       --custard_monomorphize_types, a monomorphized argument's type keeps
       the caller's type parameters free.  They are bound after the
       declaration's own, so that the two cannot end up with the same
       name. *)
    let free = free_tvars_decl l.dl_binders l.dl_ret l.dl_body |> List.filter (fun x ->
                 not (List.existsb (fun y -> y = x) l.dl_typars)) in
    let _, ts = bind_all ts free in
    let scope0 = { empty_scope with used = captured_globals l.dl_body } in
    (* Type and value names share a namespace in neither backend, so a value
       binder is free to reuse a type variable's name. *)
    let binders, s = rn_binders ts scope0 l.dl_binders in
    DLet { l with dl_typars = typars;
                  dl_binders = binders;
                  dl_ret = rn_cty ts l.dl_ret;
                  dl_body = rn_expr fields ts s l.dl_body }
  | DExternal x ->
    let typars, ts = bind_all empty_scope x.dx_typars in
    DExternal { x with dx_typars = typars; dx_ty = rn_cty ts x.dx_ty }
  | DExn e -> DExn { e with de_args = e.de_args |> List.map (rn_cty empty_scope) }
  | DModule m ->
    DModule { m with dm_types = m.dm_types |> List.map (fun (f, c) -> (f, rn_cty empty_scope c)) }

(* The verdicts are rewritten after [rn_types] has published every renaming,
   so that [ti_ctors] spells the field names the generated source spells. *)
let rn_type_info (fields:HashTable.t string string) (ti:type_info) : ML type_info =
  let rn_cl (cl:ctor_layout) : ML ctor_layout =
    { cl with cl_fields = cl.cl_fields |> List.map (fun (f, c) ->
                            (rn_field fields cl.cl_name f, c)) } in
  { ti with
    ti_ctors = ti.ti_ctors |> List.map rn_cl;
    ti_layout =
      match ti.ti_layout with
      | L_newtype nt ->
        L_newtype { nt with nt_field = rn_field fields nt.nt_ctor nt.nt_field }
      | L_struct cls -> L_struct (cls |> List.map rn_cl)
      | l -> l }

let run (infos:list (name & type_info)) (prog:program) : ML (program & list (name & type_info)) =
  let fields : HashTable.t string string = HashTable.create 50 in
  let prog = prog |> List.map (rn_types fields) in
  let prog = prog |> List.map (rn_terms fields) in
  (prog, infos |> List.map (fun (n, ti) -> (n, rn_type_info fields ti)))
