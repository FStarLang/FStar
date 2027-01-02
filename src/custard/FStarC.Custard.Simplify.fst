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

module FStarC.Custard.Simplify

open FStarC
open FStarC.Effect
open FStarC.List
open FStarC.Class.Show
open FStarC.Custard.Syntax
open FStarC.Errors.Msg

module E      = FStarC.Errors
module Builtins = FStarC.Custard.Builtins
module HashTable = FStarC.HashTable
module GenSym = FStarC.GenSym
module Format = FStarC.Format
module Prof   = FStarC.Custard.Prof
module Options = FStarC.Options

(* [occurs] is {!FStarC.Custard.Syntax.occurs}. *)

(* -------------------------------------------------------------------- *)
(* ANF                                                                  *)
(* -------------------------------------------------------------------- *)

(* Section 6, pass 1.  The invariant this establishes is: *every operand is
   pure*.  An impure computation may only appear as the right-hand side of an
   [ELet], the left of an [ESeq], or in tail position -- never as an argument,
   a constructor field, a scrutinee or a cast operand.

   That is what the purity discipline of section 7.3 is written against.
   Without it, "may I reorder these?" is a question about arbitrary subterm
   positions, and the answer has to be rediscovered by every rewrite that
   moves anything.  Three places in the existing passes show what that costs:

   - [Layout.hoist] sequences a dropped erased argument before the *whole*
     node it was dropped from, which steps over the arguments to its left;
   - [ctor_args_pure] refuses to fire iota at all when any field of the
     scrutinee is impure, because it cannot tell which fields the pattern
     discards;
   - [inline_call] can only substitute a pure argument, so an impure one
     blocks the beta-reduction that would have consumed it.

   After ANF all three become unconditional: the operands are variables, so
   they are pure, so nothing is ever moved past an effect.  The last two get
   strictly stronger as a result.

   Note that F* has already done most of this work.  An application whose
   arguments have an F* effect arrives in monadic normal form, because that is
   how the typechecker elaborates it; what does *not* arrive normalized is
   everything Custard alone considers impure -- the arrows promoted by
   [extract_as_impure_effect] (section 7.2), which F* sees as [Tot] -- plus
   whatever the extractor and the rules build. *)

(* Hoisting is only sound into a position that is evaluated unconditionally,
   exactly once, at the point the operand was.  So the traversal stops at
   every delayed position: the body of a lambda, the arms of an [EIf], the
   branches of an [EMatch] or [ETry], both parts of an [EWhile] (the condition
   is re-evaluated per iteration), and -- because the backends short-circuit
   them -- every operand but the first of [And] and [Or].

   The [po_ty] guard is the whole point of taking a [prim_op] rather than an
   [op]: *at a width* [And] and [Or] are the bitwise operators, which are
   strict.  Treating those as delayed would leave an impure second operand in
   an operand position, and OCaml would then evaluate [logand a b] right to
   left -- exactly the reordering this pass exists to prevent. *)
let delayed_operands (o:prim_op) : bool =
  match o.po_ty, o.po_op with
  | None, And
  | None, Or -> true
  | _ -> false

let anf_expr (x0:expr) : ML expr =
  (* Pending bindings for the operand group currently being normalized, most
     recent first. *)
  let rec norm (x:expr) : ML expr =
    match x.e with
    (* Statement and tail positions: nothing is hoisted *out* of these, since
       they are already where an effect is allowed to be. *)
    | ELet (v, t, e1, e2) ->
      let e1 = norm e1 in
      let e2 = norm e2 in
      { x with e = ELet (v, t, e1, e2) }
    | ESeq (a, b) ->
      let a = norm a in
      let b = norm b in
      { x with e = ESeq (a, b) }
    | EFun (bs, b) -> { x with e = EFun (bs, norm b) }
    | EWhile (c, b) ->
      let c = norm c in
      let b = norm b in
      { x with e = EWhile (c, b) }
    | EConst _ | EVar _ | EQual _ | EAny | EAbort _ | EUnreachable _ -> x

    (* Everything else has operand positions, so it needs an accumulator. *)
    | _ ->
      let acc : ref (list (string & cty & expr)) = mk_ref [] in
      (* Section 36.4.  A name is not a computation.  [EQual], [EVar] and a
         constant denote without evaluating, so there is nothing for a
         binding to sequence and naming one only obscures the output: a
         hoisted [EQual] turns a direct call into a call through a function
         pointer.  Ordinarily the effect on such a node is pure and this never
         arises; a rule (section 8) builds its own nodes, and labelling the
         *function's* effect on the node that names it is an easy slip to
         make and not one worth punishing with worse C. *)
      let atomic (e:expr) : ML bool =
        match e.e with
        | EQual _ | EVar _ | EConst _ | EAny -> true
        | _ -> false in
      let operand (e:expr) : ML expr =
        let e = norm e in
        if is_pure e.eff || atomic e then e
        else begin
          let v = uniq "uu__tmp" (GenSym.next_id ()) in
          acc := (v, e.ty, e) :: !acc;
          { e with e = EVar v; eff = E_Pure }
        end in
      (* [List.map] is not usable here: the order in which the accumulator is
         filled *is* the evaluation order being fixed, and it must be left to
         right whatever the host language does with the argument of a cons. *)
      let rec ops (es:list expr) : ML (list expr) =
        match es with
        | [] -> []
        | e :: es ->
          let e = operand e in
          let rest = ops es in
          e :: rest in
      let rec fields (fs:list (string & expr)) : ML (list (string & expr)) =
        match fs with
        | [] -> []
        | (f, e) :: fs ->
          let e = operand e in
          let rest = fields fs in
          (f, e) :: rest in
      let body =
        match x.e with
        | EApp (h, es) ->
          let h = operand h in
          let es = ops es in
          { x with e = EApp (h, es) }
        | ECtor (n, es)  -> { x with e = ECtor (n, ops es) }
        | ETuple es      -> { x with e = ETuple (ops es) }
        | ERaise e1 -> { x with e = ERaise (norm e1) }
        | ERecord (n, fs) -> { x with e = ERecord (n, fields fs) }
        | EOp (o, es) ->
          if delayed_operands o
          then
            (match es with
             | e :: rest ->
               let e = operand e in
               let rest = rest |> List.map norm in
               { x with e = EOp (o, e :: rest) }
             | [] -> x)
          else { x with e = EOp (o, ops es) }
        | EProj (e, n, f)  -> { x with e = EProj (operand e, n, f) }
        | EDiscrim (e, n)  -> { x with e = EDiscrim (operand e, n) }
        | ECast (e, c)     -> { x with e = ECast (operand e, c) }
        | ECoerce (e, c)   -> { x with e = ECoerce (operand e, c) }
        | EIf (c, a, b) ->
          let c = operand c in
          let a = norm a in
          let b = norm b in
          { x with e = EIf (c, a, b) }
        | EMatch (s, brs) ->
          let s = operand s in
          { x with e = EMatch (s, brs |> List.map norm_branch) }
        | ETry (e, brs) ->
          { x with e = ETry (norm e, brs |> List.map norm_branch) }
        | _ -> x in
      List.fold_left (fun acc (v, t, e) ->
        { x with e = ELet (v, t, e, acc) }) body !acc

  and norm_branch (br:branch) : ML branch =
    let p, g, b = br in
    (* A guard is evaluated before the branch is chosen, so it is delayed too;
       [reduce] already refuses to fire iota through one. *)
    (p, (match g with None -> None | Some g -> Some (norm g)), norm b) in
  norm x0

let anf (prog:program) : ML program =
  prog |> List.map (fun d ->
    match d with
    | DLet dl -> DLet { dl with dl_body = anf_expr dl.dl_body }
    | d -> d)

(* [if c then a else b] reaches the IR as a match on a boolean, because that
   is how F* desugars it: [match c with | true -> a | _ -> b].  Left alone it
   stays a match, and karamel then has to emit a switch with an unreachable
   default -- noisy in the C, and a missed opportunity, since the IR has an
   [EIf] that every pass and both backends already handle.  Nothing else
   builds one. *)
let bool_alt (p:pat) (body:expr) : ML (option (option bool)) =
  match p with
  | PConst (CBool b) -> Some (Some b)
  | PWild -> Some None
  (* A catch-all that *names* the scrutinee would need the name bound to it;
     when the name is unused, which is the only shape F* produces here, there
     is nothing to bind. *)
  | PVar v -> if occurs v body then None else Some None
  | _ -> None

(* [Some (then_branch, else_branch)] when the branches are a boolean test. *)
let as_if (brs:list branch) : ML (option (expr & expr)) =
  match brs with
  | [(p1, None, b1); (p2, None, b2)] ->
    (match bool_alt p1 b1, bool_alt p2 b2 with
     (* The first branch has to be a literal: a catch-all there makes the
        second one dead, and two catch-alls are no evidence that the scrutinee
        is a boolean at all. *)
     | Some (Some c1), Some alt2 ->
       let complementary = match alt2 with
                           | None -> true
                           | Some c2 -> c1 <> c2 in
       if not complementary then None
       else if c1 then Some (b1, b2) else Some (b2, b1)
     | _ -> None)
  | _ -> None

(* Let-floating.  ANF hoists every impure operand into a binding of its own,
   and an operand that was itself an application arrives already carrying the
   bindings *its* operands needed, so the definiens of a binding is very often
   another binding: [let x = (let y = (let z = ... in ...) in ...) in ...],
   nested as deep as the original expression was.  That is the same program as
   [let z = ... in let y = ... in let x = ... in ...] -- the bindings run in
   that order either way -- and the flat spelling is the one a reader can
   follow, which is why the C backend has always emitted it.

   [k] receives the definiens with its leading bindings stripped and builds
   whatever the caller was going to build; the spine is rebuilt around the
   result.  Every rebuilt node reuses [x], so it carries the type of the whole
   original expression (which is what each of these nodes now returns) and its
   effect (an over-approximation for the inner ones, in the safe direction).

   This relies on variable names being unique within a definition, which they
   are (see {!sub}): floating [y] outward extends its scope over the outer
   body, and a *different* [y] there would be captured. *)
let rec float_lets (x:expr) (e1:expr) (k : expr -> ML expr) : ML expr =
  match e1.e with
  | ELet (w, t, a, b) -> { x with e = ELet (w, t, a, float_lets x b k) }
  | ESeq (a, b) -> { x with e = ESeq (a, float_lets x b k) }
  | _ -> k e1

(* A substitution of expressions for variables, plus the renaming that keeps
   the copy's own bound variables distinct from the ones at the call site.
   Both are string maps because Custard variable names are already unique per
   definition; only *copying* a definition can break that.

   Above the simplifier rather than with the inliner it was written for:
   section 102's copy propagation is a substitution too, and the smallest one
   there is. *)
let subst = HashTable.t string expr

let rename (x:string) : ML string = uniq (base_name x) (GenSym.next_id ())

let rec sub (sm:subst) (x:expr) : ML expr =
  let g = sub sm in
  match x.e with
  | EVar v ->
    (match HashTable.try_find sm v with
     (* A pattern binder's entry is a *rename* and not a substitution:
        [sub_pat] has no type to give it, so it writes [TAny], and taking
        that entry whole would erase the type the occurrence records.  That
        type is read: [TRef] versus [TBuf] is what decides whether a write
        prints as [r := v] or as [b.(i) <- v] on every backend, and the
        pattern is where a [ref] inside a tuple gets bound.  So a
        [TAny]-typed rename keeps the occurrence's type and effect, exactly
        as [rename_var] below does, and every other entry -- which [sub],
        [ELet] and [EFun] all give a real type -- is taken as it stands. *)
     | Some ({ e = EVar v' ; ty = TAny }) -> { x with e = EVar v' }
     | Some e -> e
     | None -> x)
  | EConst _ | EQual _ | EAny | EAbort _ | EUnreachable _ -> x
  | ELet (v, ty, e1, e2) ->
    let v' = rename v in
    let e1 = g e1 in
    HashTable.add sm v { x with e = EVar v'; ty; eff = E_Pure };
    let e2 = sub sm e2 in
    { x with e = ELet (v', ty, e1, e2) }
  | EFun (bs, b) ->
    let bs = bs |> List.map (fun b ->
      let n = rename b.b_name in
      HashTable.add sm b.b_name { e = EVar n; ty = b.b_ty; eff = E_Pure };
      { b with b_name = n }) in
    { x with e = EFun (bs, sub sm b) }
  (* The four binding forms are written out because they rebind, and
     [map_children] deliberately does not look at binders: [ELet] and [EFun]
     above rename theirs, and a branch's pattern is renamed by
     [sub_branch].  Everything else is the identity traversal. *)
  | EMatch (s, brs) -> { x with e = EMatch (g s, brs |> List.map (sub_branch sm)) }
  | ETry (a, brs) -> { x with e = ETry (g a, brs |> List.map (sub_branch sm)) }
  | _ -> map_children g x

and sub_branch (sm:subst) (br:branch) : ML branch =
  let p, guard, b = br in
  let p = sub_pat sm p in
  (p, (match guard with None -> None | Some e -> Some (sub sm e)), sub sm b)

and sub_pat (sm:subst) (p:pat) : ML pat =
  match p with
  | PWild | PConst _ -> p
  | PVar v ->
    let v' = rename v in
    (* No type is available here -- a pattern carries none -- so the entry is
       [TAny], which [sub] reads as "rename, and keep what the occurrence
       already knows".  Occurrences *are* read for their type. *)
    HashTable.add sm v { e = EVar v'; ty = TAny; eff = E_Pure };
    PVar v'
  | PCtor (n, ps) -> PCtor (n, ps |> List.map (sub_pat sm))
  | PRecord (n, fs) -> PRecord (n, fs |> List.map (fun (f, q) -> (f, sub_pat sm q)))
  | PTuple ps -> PTuple (ps |> List.map (sub_pat sm))
  | POr ps -> POr (ps |> List.map (sub_pat sm))

(* Section 102.  [w] for [v], leaving every node otherwise alone -- in
   particular its recorded type, which is what separates this from [sub].
   Names are unique within a definition, so nothing below can rebind [v] and
   there is no binder to avoid. *)
let rec rename_var (v w : string) (x:expr) : ML expr =
  match x.e with
  | EVar u -> if u = v then { x with e = EVar w } else x
  | _ -> map_children (rename_var v w) x

(* Issue 4612.  The same traversal with a constant for [v].  Only the [e] of
   each use node changes, so every use keeps its recorded type and effect --
   the caveat [rename_var] exists for -- rather than taking the literal's.
   A use recorded at [TAny] knows nothing, so it gets the binding's type. *)
let rec subst_const (v:string) (ty:cty) (c:constant) (x:expr) : ML expr =
  match x.e with
  | EVar u ->
    if u = v then { x with e = EConst c; ty = (match x.ty with TAny -> ty | t -> t) }
    else x
  | _ -> map_children (subst_const v ty c) x

(* A constant worth propagating: a scalar, which costs nothing to repeat.  A
   string literal is left bound, since each copy of it is another literal. *)
let propagable_const (e:expr) : option constant =
  match e.e with
  | EConst (CString _) -> None
  | EConst c -> Some c
  | _ -> None

(* Two tables about a type's constructors, filled by [run] and read by the
   rewrites below.  Both are empty until then, which makes a rewrite that
   consults one a no-op rather than a wrong answer.

   [one_ctor]: a constructor or type name -> its fields in declaration order,
   for the single-constructor types only.  Section 104 needs the names
   because the term does not carry them yet.

   [ctor_family]: a constructor name -> every constructor of its type, in
   declaration order.  Section 105 needs it to ask whether a set of branches
   covers a type, which is the multiple-constructor form of the single
   constructor that carried section 102's argument. *)
let one_ctor : HashTable.t string (list string) = HashTable.create 100
let ctor_family : HashTable.t string (list string) = HashTable.create 100

let record_ctor_tables (prog:program) : ML unit =
  prog |> List.iter (fun d ->
    match d with
    | DType t ->
      let put (n:name) (fs : list (string & cty)) : ML unit =
        HashTable.add one_ctor (string_of_name n) (fs |> List.map fst) in
      (match t.dt_body with
       | TRecord fs -> put t.dt_name fs
       | TVariant cs ->
         let all = cs |> List.map (fun (cn, _) -> string_of_name cn) in
         cs |> List.iter (fun (cn, _) -> HashTable.add ctor_family (string_of_name cn) all);
         (match cs with
          | [(cn, fs)] -> put t.dt_name fs; put cn fs
          | _ -> ())
       | _ -> ())
    | _ -> ())

let fields_of (n:name) : ML (option (list string)) =
  HashTable.try_find one_ctor (string_of_name n)

(* Section 102.  [match s with C(x1,...,xn) -> C(x1,...,xn)] is [s]: the
   constructor's eta law, for the one shape where the IR states it and then
   does not use it.  Pulse has no multiple return, so a two-result [fn]
   returns a tuple, and every wrapper that names the two components and hands
   them back writes [let a, b = f () in (a, b)] -- which extracts to exactly
   this, one layer per wrapper.

   *One* branch and no guard is what makes the rewrite sound without a table
   of constructors: a match with a single constructor pattern is exhaustive
   only if that constructor is the type's only one, so the pattern cannot
   fail and the scrutinee cannot be anything else.  [s] is evaluated once
   either way, so its effect does not enter into it.

   The scrutinee keeps its *own* type and is not given the match node's,
   which is the trap [reduce]'s comment on beta already records: the node
   being replaced does not always carry the more precise type, and on the
   OCaml path a [ref] that lost its type became an [any], which prints as an
   array.  Here the two denote the same type and the scrutinee's is the one
   the rest of the program was built against. *)
let same_vars (ps : list pat) (es : list expr) : ML bool =
  List.length ps = List.length es &&
  List.zip ps es |> List.for_all (fun (q, (e:expr)) ->
    match q, e.e with
    | PVar a, EVar b -> a = b
    | _ -> false)

(* Does this branch hand the scrutinee back unchanged?  Either by rebuilding
   the constructor it just took apart, or -- section 105 -- by being the
   catch-all that names the scrutinee outright, which is how the identity is
   spelled for the constructors the earlier branches did not mention.  The
   answer is [None] for "not an identity" and [Some c] for "an identity, and
   it accounted for constructor [c]"; the catch-all accounts for all of them
   and so answers [Some ""]. *)
let id_branch (s:expr) (br:branch) : ML (option string) =
  let scrut_var (w:string) : ML bool =
    match s.e with EVar v -> v = w | _ -> false in
  match br with
  | (p, None, body) ->
    (match p, body.e with
     | PCtor (cn, ps), ECtor (dn, es)
       when string_of_name cn = string_of_name dn && same_vars ps es ->
       Some (string_of_name cn)
     (* The same law for a record, which is what a named two-result type is
        written as and reaches the IR as. *)
     | PRecord (tn, fps), ERecord (rn, fes)
       when string_of_name tn = string_of_name rn
         && List.length fps = List.length fes
         && List.zip fps fes |> List.for_all (fun ((f, _), (g, _)) -> f = g)
         && same_vars (fps |> List.map snd) (fes |> List.map snd) ->
       Some (string_of_name tn)
     (* [| _ -> c], and [| x -> x], which are the same branch written two
        ways.  The first needs the scrutinee to be a variable, because that
        is the only way the body can name it; the second does not, the
        pattern having bound it. *)
     | PWild, EVar w when scrut_var w -> Some ""
     | PVar u, EVar w when u = w || scrut_var w -> Some ""
     | _ -> None)
  | _ -> None

(* Section 105.  Do these branches, between them, account for every
   constructor of the type?  A catch-all does on its own.  Otherwise the
   named ones have to cover the family -- which is the general form of
   section 102's argument, where a lone constructor pattern was exhaustive
   because the type had no other constructor to be. *)
let covers_type (cs : list string) : ML bool =
  List.existsb (fun c -> c = "") cs ||
  (match cs with
   | [] -> false
   | c0 :: _ ->
     (match HashTable.try_find ctor_family c0 with
      | Some all -> all |> List.for_all (fun c -> List.existsb (fun d -> d = c) cs)
      (* Not a variant, so section 102's case: one constructor, and a single
         branch naming it is exhaustive.  Kept as its own answer rather than
         folded into the table, so a type the table happens not to hold is
         still rewritten exactly as it was before section 105. *)
      | None -> List.length cs = 1))

let rebuild_id (s:expr) (brs:list branch) : ML (option expr) =
  let rec go (bs : list branch) (acc : list string) : ML (option (list string)) =
    match bs with
    | [] -> Some acc
    | b :: rest ->
      (match id_branch s b with
       | Some c -> go rest (c :: acc)
       | None -> None) in
  match go brs [] with
  | Some cs -> if covers_type cs then Some s else None
  | None -> None

(* Section 104.  The same law in its *projection* form: a value taken apart
   field by field and put straight back together is the value.

   It is not a second law and not a peephole.  The shape above is the one a
   programmer writes as a destructuring [let]; this is the one nobody writes
   at all.  [{c with f = e}] elaborates to a *full* construction in which
   every field other than [f] is a projection of [c], so when [f] is ghost,
   section 5.3 deletes it and what is left is a record built entirely out of
   its own argument's fields.  A partial update has become a total one, and
   the residue has no pattern in it anywhere -- there never was a destructure
   to match on, which is why the law above cannot see it.  EverParse's
   [cbor_string_reset_perm] and its four neighbours are this and nothing else.

   The field names do here what the pattern does there.  Each component must
   be the projection of the field it is being stored under, which is what
   makes the rewrite an identity rather than a permutation -- [{p_a = c.p_b;
   p_b = c.p_a}] has the same shape and is a swap -- and every projection
   must name the thing being built, which is what stops two types that happen
   to share a field name from being confused.

   Soundness is the same argument in the same place, and it is [one_ctor]
   that carries it: only a type with a single constructor is entered in the
   table, so a match on the whole value could not have gone anywhere else.

   [s] must be a variable.  The rewrite turns [n] reads of [s] into one,
   which is a change unless reading it is free, and it is the only form the
   elaboration produces: [{c with ...}] evaluates [c] once and binds it.  A
   fieldless constructor is excluded for the same reason it has to be --
   there is nothing left to read [s] from, so no evidence the value was ever
   there. *)

(* [es] are the components of a value of the type [n] names, in field order
   [fs].  Are they that value's own fields, read back out of one variable? *)
let proj_spine (n:name) (fs : list string) (es : list expr) : ML (option expr) =
  if Nil? fs || List.length fs <> List.length es then None else
  let base : ref (option expr) = mk_ref None in
  let ok = List.zip fs es |> List.for_all (fun (f, (e:expr)) ->
    match e.e with
    | EProj (s, pn, g) ->
      g = f && string_of_name pn = string_of_name n &&
      (match s.e, !base with
       | EVar v, None -> base := Some s; true
       | EVar v, Some b -> (match b.e with EVar w -> v = w | _ -> false)
       | _ -> false)
    | _ -> false) in
  if ok then !base else None

let rebuild_proj_id (x:expr) : ML (option expr) =
  match x.e with
  (* Before the [records] pass a single-constructor value is still an
     [ECtor], which is the form this actually fires on; after it, an
     [ERecord].  Both are here because both reach [simpl] -- the layout
     analysis builds the second directly (section 5.7). *)
  | ECtor (n, es) ->
    (match fields_of n with
     | Some fs -> proj_spine n fs es
     | None -> None)
  | ERecord (n, fs) ->
    (* A record expression names its own labels, so the declaration order is
       the one written here and no table is needed. *)
    proj_spine n (fs |> List.map fst) (fs |> List.map snd)
  (* A tuple component's field name is its position. *)
  | ETuple es ->
    (match es with
     | [] -> None
     | e0 :: _ ->
       (match e0.e with
        | EProj (_, n, _) ->
          proj_spine n (es |> List.mapi (fun i _ -> "_" ^ string_of_int (i + 1))) es
        | _ -> None))
  | _ -> None

let keeps_unused_named_lets () : ML bool =
  match Options.codegen_name () with
  | "KrmlC" | "KrmlRust" -> true
  | _ -> false

(* Section 8.2's realizations are hand-written OCaml (and F#) declarations.
   C prints every type from its IR declaration, so a realized type is a
   struct like any other there.  Not Cherry: a match on a dying tuple moves
   its fields out, where projections would borrow and count them. *)
let projects_realized () : ML bool = Options.codegen_name () = "C"

let gc_target () : ML bool =
  match Options.codegen_name () with
  | "OCaml" | "FSharp" -> true
  | _ -> false

(* A chain of projections out of a variable: a path to a value that never
   changes, so naming it costs a copy and repeating it costs nothing.  Not
   under Cherry, which reads a field out of a counted value because the value
   may be released before the field is used. *)
let rec is_path (e:expr) : ML bool =
  match e.e with
  | EVar _ -> true
  | EProj (a, _, _) -> is_path a
  | _ -> false

let propagable_path (e:expr) : ML bool =
  Options.codegen_name () <> "Cherry" &&
  (match e.e with EProj _ -> is_path e | _ -> false)

(* [path] for [v], keeping each use node's recorded type, as [rename_var] and
   [subst_const] do. *)
let rec subst_path (v:string) (path:expr) (x:expr) : ML expr =
  match x.e with
  | EVar u ->
    if u = v then { x with e = path.e; ty = (match x.ty with TAny -> path.ty | t -> t) }
    else x
  | _ -> map_children (subst_path v path) x

let is_programmer_name (v:string) : ML bool =
  let b = base_name v in
  not (b = "" || b = "_" || (String.length b >= 4 && String.substring b 0 4 = "uu__"))

(* Discard before floating an initializer's lets, so their liveness reflects
   the discarded result. Comments retain their text, not a droppable operand. *)
let rec discard_value (e:expr) : ML expr =
  match e.e with
  | ELet (v, ty, e1, e2) ->
    let e2 = discard_value e2 in
    { e with e = ELet (v, ty, e1, e2); ty = e2.ty }
  | ESeq (e1, e2) ->
    let e2 = discard_value e2 in
    { e with e = ESeq (e1, e2); ty = e2.ty }
  | EOp (op, [body])
      when (match op.po_op with Commented _ -> true | _ -> false) && is_droppable body ->
    { e with e = EOp (op, [unit_expr]); ty = TUnit }
  | _ when is_droppable e -> unit_expr
  | _ -> e

(* An [if] or a [match] all of whose arms are [()] chooses between identical
   values, so only the condition's or scrutinee's effect is left -- and none
   at all when it can be dropped.  An erased ghost call leaves exactly this
   behind.  A guard is pure in F*, but one Custard cannot drop is kept by
   leaving the match alone. *)
let is_unit_const (e:expr) : bool = match e.e with EConst CUnit -> true | _ -> false

let only_effect (x:expr) (c:expr) : ML expr =
  if is_droppable c then { x with e = EConst CUnit }
  else { x with e = ESeq (c, { x with e = EConst CUnit }) }

let mk_if (x:expr) (c:expr) (a:expr) (b:expr) : ML expr =
  if is_unit_const a && is_unit_const b then only_effect x c
  else { x with e = EIf (c, a, b) }

let unit_branch (br:branch) : ML bool =
  let _, g, b = br in
  is_unit_const b && (match g with None -> true | Some g -> is_droppable g)

let all_unit_branches (brs:list branch) : ML bool =
  Cons? brs && List.for_all unit_branch brs

(* The arms at the end of a match that do nothing run for whatever values the
   arms before them did not take, so one wildcard arm says the same.  Only a
   run of two or more is merged: [| B -> ()] is clearer than [| _ -> ()].  A
   backend that can leave a match without a default arm -- C's [if] chain --
   drops the one that is left (see [PrintC.emit_match]). *)
let merge_unit_tail (brs:list branch) : ML (list branch) =
  let rec split (acc:list branch) (rbs:list branch) : ML (list branch & list branch) =
    match rbs with
    | br :: rest when unit_branch br -> split (br :: acc) rest
    | _ -> (rbs, acc) in
  let rrest, tail = split [] (List.rev brs) in
  match tail with
  | (_, _, b) :: _ :: _ -> List.rev rrest @ [(PWild, None, b)]
  | _ -> brs

(* Section 19.8.  A cell that is written and never read.  Pulse's loop measure
   is one: [fn while] carries a decreasing value the checker needs and the
   program does not, so it arrives as a [let mut] whose type has erased to
   [custard_unit] and whose writes assign a constant.  Pulse's [goto]
   elimination leaves another, a flag for a label nothing jumps back to.  C
   says -Wunused-but-set-variable, Rust says unused_assignments, and both are
   right.

   [cell_dead] is the side condition, and it has to be stricter than "never
   read".  Every occurrence of the name must be the cell operand of a write,
   which rules out the two ways a cell can be used without being read: an
   address taken and passed somewhere, and a read the surrounding term does
   something else with.  The written values must be droppable as well, since
   dropping the write drops them, and the index must be too.  A binder that
   reuses the name makes the answer [false]: [drop_writes] does not track
   scope, and a write to the inner variable is not ours to drop.

   This used to be done while printing C, after this pass.  An arm whose only
   effect was such a write then became [()] too late for [simpl] to remove
   the conditional around it. *)
let rec pat_binds (x:string) (p:pat) : ML bool =
  match p with
  | PVar v -> v = x
  | PWild | PConst _ -> false
  | PCtor (_, ps) | PTuple ps | POr ps -> List.existsb (pat_binds x) ps
  | PRecord (_, fs) -> List.existsb (fun (_, p) -> pat_binds x p) fs

let rec cell_dead (x:string) (e:expr) : ML bool =
  match e.e with
  | EVar y -> y <> x
  | EOp ({ po_op = BufWrite }, [{ e = EVar y }; i; v]) when y = x ->
    is_droppable i && is_droppable v && cell_dead x i && cell_dead x v
  | ELet (y, _, a, b) -> cell_dead x a && y <> x && cell_dead x b
  | EFun (bs, b) -> not (List.existsb (fun (b:binder) -> b.b_name = x) bs) && cell_dead x b
  | EMatch (sc, brs) -> cell_dead x sc && List.for_all (cell_dead_branch x) brs
  | ETry (a, brs) -> cell_dead x a && List.for_all (cell_dead_branch x) brs
  | _ -> for_all_children (cell_dead x) e

and cell_dead_branch (x:string) (br:branch) : ML bool =
  let p, g, b = br in
  not (pat_binds x p) &&
  (match g with Some g -> cell_dead x g | None -> true) && cell_dead x b

(* The writes [cell_dead] licensed, replaced by the unit they evaluate to. *)
let rec drop_writes (x:string) (e:expr) : ML expr =
  match e.e with
  | EOp ({ po_op = BufWrite }, [{ e = EVar y }; _; _]) when y = x -> { e with e = EConst CUnit }
  | _ -> map_children (drop_writes x) e

let dead_cell (x:string) (e1:expr) (e2:expr) : ML bool =
  match e1.e with
  | EOp ({ po_op = BufCreate LStack }, [init; { e = EConst (CInt (1, _, _)) }]) ->
    is_droppable init && cell_dead x e2
  | _ -> false

(* A garbage-collected target never frees an allocation, so one nothing uses
   can be deleted like any other value -- provided computing its size and
   fill can be. *)
let droppable (e:expr) : ML bool =
  is_droppable e ||
  (gc_target () &&
   (match e.e with
    | EOp ({ po_op = BufCreate _ }, args) -> List.for_all is_droppable args
    | _ -> false))

(* [e1] in place of the one use of [v] in [e2], when [e1] can get there
   without passing an effect: every term evaluated alongside the use, before
   it, or in place of it is droppable, so the order -- which C and OCaml leave
   unspecified among operands -- does not matter.  [e1] is a read, so moving
   it past other reads is free.  The use may not sit under a
   branch, a loop or a lambda, where it would run some other number of
   times.  None if [v] occurs anywhere else. *)
(* Only a read: a pure computation the programmer named keeps its name.  Under
   Cherry, only a read of a machine number: Cherry peeks rather than counts a
   counted value read into a [let] that [peek_ok] approves, and has no such
   rule for a read in an operand, while a number is not counted at all.  Nor
   out of an ML reference, which Cherry reads with a call it names again. *)
let is_read (e:expr) : ML bool =
  let cherry = Options.codegen_name () = "Cherry" in
  (not cherry || TInt? e.ty || TFloat? e.ty) &&
  (match e.e with
   | EOp ({ po_op = BufRead }, r :: _) ->
     not (cherry && (match r.ty with TRef (RGc, _) -> true | _ -> false)) && is_droppable e
   | _ -> false)

let rec sink (v:string) (e1:expr) (e2:expr) : ML (option expr) =
  let alone (a:expr) : ML bool = not (occurs v a) && is_droppable a in
  let rec among (es:list expr) : ML (option (list expr)) =
    match es with
    | [] -> None
    | a :: rest ->
      if occurs v a then
        (if List.for_all alone rest
         then (match sink v e1 a with Some a -> Some (a :: rest) | None -> None)
         else None)
      else if is_droppable a then
        (match among rest with Some rest -> Some (a :: rest) | None -> None)
      else None in
  match e2.e with
  | EVar w when w = v -> Some e1
  | EOp (o, args) ->
    (match among args with Some args -> Some { e2 with e = EOp (o, args) } | None -> None)
  | EApp (hd, args) when EQual? hd.e ->
    (match among args with Some args -> Some { e2 with e = EApp (hd, args) } | None -> None)
  | ECast (a, t) ->
    (match sink v e1 a with Some a -> Some { e2 with e = ECast (a, t) } | None -> None)
  | EProj (a, n, f) ->
    (match sink v e1 a with Some a -> Some { e2 with e = EProj (a, n, f) } | None -> None)
  | ELet (y, t, a, b) ->
    if occurs v a then
      (if occurs v b then None else
       match sink v e1 a with Some a -> Some { e2 with e = ELet (y, t, a, b) } | None -> None)
    else if is_droppable a then
      (match sink v e1 b with Some b -> Some { e2 with e = ELet (y, t, a, b) } | None -> None)
    else None
  | EIf (c, t, f) when not (occurs v t || occurs v f) ->
    (match sink v e1 c with Some c -> Some { e2 with e = EIf (c, t, f) } | None -> None)
  | EMatch (sc, brs) when not (brs |> List.existsb (fun (_, g, b) ->
                                 occurs v b || (match g with Some g -> occurs v g | None -> false))) ->
    (match sink v e1 sc with Some sc -> Some { e2 with e = EMatch (sc, brs) } | None -> None)
  | _ -> None

let rec simpl (x:expr) : ML expr =
  match x.e with
  | ELet (v, ty, e1, e2) ->
    let e2 = simpl e2 in
    (* After [e2] is simplified: deleting a read can leave a cell write-only. *)
    if dead_cell v e1 e2 then simpl (drop_writes v e2) else
    let used = occurs v e2 in
    let keep = used || (keeps_unused_named_lets () && is_programmer_name v) in
    let e1 = simpl (if keep then e1 else discard_value e1) in
    float_lets x e1 (fun e1 ->
    (* [let x = e in x] is just [e], whatever [e]'s effect: nothing moves. *)
    if (match e2.e with EVar w -> w = v | _ -> false) then e1
    (* Section 102.  Copy propagation: [let v = w in e] is [e] with [w] for
       [v].  Reading a variable is pure and free, so this neither moves work
       nor duplicates it, and it is what turns a collapsed chain of wrappers
       back into a single name.  Without it the rewrite above leaves
       [let p1 = p in let p2 = p1 in p2._1], which is the same three lines
       with the constructors taken out.

       A *renaming* and not a substitution, which is why it does not go
       through [sub].  Substituting replaces each use node with the definiens
       node, so every use takes the definiens' recorded type; renaming leaves
       each use node exactly as it was and changes only the string.  The two
       differ whenever the two types are spelled differently for the same
       thing, and that difference is not academic: it printed a [bool ref] as
       an OCaml array and stopped Custard from extracting the F\* compiler. *)
    else if (match e1.e with EVar w -> w <> v | _ -> false) then
      let w = (match e1.e with EVar w -> w | _ -> v) in
      rename_var v w e2
    (* Issue 4612.  Constant propagation, on the same justification: a
       constant is a value, so substituting it neither moves work nor
       duplicates it.  Without it an extraction rule that matches [EConst]
       sees the name instead, and fires or not depending on whether the
       source happened to bind the literal. *)
    else if Some? (propagable_const e1) then
      subst_const v ty (Some?.v (propagable_const e1)) e2
    (* Section 19.10.  A path is propagated for the same reason a variable is:
       the copy is dead weight, and on C it is a struct copy. *)
    else if propagable_path e1 then subst_path v e1 e2
    (* A [unit] binding names the only value of its type: the right-hand side
       runs for its effect, and the variable is the constant. *)
    else if used && (TUnit? ty || TUnit? e1.ty) then
      let e2 = subst_const v TUnit CUnit e2 in
      if droppable e1 then e2 else { x with e = ESeq (e1, e2) }
    (* A read named once and used straight away is the read in place: the
       loop condition Pulse writes as [let vi = !i in vi < n]. *)
    else if used && is_read e1 && Some? (sink v e1 e2) then Some?.v (sink v e1 e2)
    else if used then { x with e = ELet (v, ty, e1, e2) }
    (* Section 7.3: an unused binding may only be deleted if evaluating it is
       unobservable; otherwise it becomes a statement, which keeps its effect
       and its position.  Section 99: the question here is deletion and not
       motion, so the test is [is_droppable] and not [is_pure] -- a read whose
       value nothing wants goes, rather than becoming a [(void)] of itself. *)
    else if droppable e1 then e2
    (* karamel keeps an unused binding the programmer named, as a variable
       marked unused, and turns one it may inline -- a [uu__] name -- into a
       discarded expression; an [ESeq] would lose the name and so the
       distinction. *)
    else if keeps_unused_named_lets () && is_programmer_name v then
      { x with e = ELet (v, ty, e1, e2) }
    else { x with e = ESeq (e1, e2) })

  | ESeq (e1, e2) ->
    let e1 = simpl (discard_value e1) in
    let e2 = simpl e2 in
    float_lets x e1 (fun e1 ->
      (* Section 99.  The same question, and the same answer: a sequenced term
         is there for its effect, and a read has none worth a statement. *)
      if droppable e1 then e2 else { x with e = ESeq (e1, e2) })

  | EMatch (s, brs) ->
    let s = simpl s in
    let brs = brs |> List.map simpl_branch in
    if all_unit_branches brs then only_effect x s else
    (match rebuild_id s brs with
     | Some r -> r
     | None ->
    match as_if brs with
     | Some (t, f) -> mk_if x s t f
     | None -> { x with e = EMatch (s, merge_unit_tail brs) })
  | EIf (c, a, b) -> mk_if x (simpl c) (simpl a) (simpl b)
  | ECtor (n, es) ->
    let r = { x with e = ECtor (n, es |> List.map simpl) } in
    (match rebuild_proj_id r with Some s -> s | None -> r)
  | ETuple es ->
    let r = { x with e = ETuple (es |> List.map simpl) } in
    (match rebuild_proj_id r with Some s -> s | None -> r)
  | ERecord (n, fs) ->
    let r = { x with e = ERecord (n, fs |> List.map (fun (f, e) -> (f, simpl e))) } in
    (match rebuild_proj_id r with Some s -> s | None -> r)
  (* Section 118.  An integer literal converted to a float is a float literal.

     [FStar.Float32.of_int] is the derived path to a float constant, and it is
     the only one ulib has: [zero] and [one] are [inline_for_extraction let]s
     over it, so they inline away before the vocabulary can recognize the
     names, and section 64.1's rule for them fires only for a library that
     declares them abstract instead.  What survived was an [ECast], which is
     not an [EConst] -- so the constant was spelled [(float)0] rather than
     [0.0f], and, worse, an array filled with it was not a constant fill and
     lost its brace initializer to a loop.

     Folding here rather than in the [of_int] rule catches the literal that
     only becomes one after specialization and inlining, which the rule
     cannot see.  [of_int] rounds, so the fold is refused for an [n] the
     format does not hold exactly; the cast then stands and says so. *)
  | ECast (e1, c) ->
    let e1 = simpl e1 in
    (match e1.e, c with
     | EConst (CInt (n, _, _)), TFloat fw ->
       (match float_lit_of_int fw n with
        | Some f -> { x with e = EConst (CFloat (f, fw)) }
        | None -> { x with e = ECast (e1, c) })
     | _ -> { x with e = ECast (e1, c) })
  (* Equality of two constructors without fields is known.  F*'s normalizer
     does not see it: Custard's own inliner leaves it behind ([flag_eq Lo
     Lo], with [flag_eq] not [inline_for_extraction]), and clang warns
     about [LO == LO]. *)
  | EOp (o, [a; b]) when Eq? o.po_op || Neq? o.po_op ->
    let a = simpl a in
    let b = simpl b in
    (match a.e, b.e with
     | ECtor (m, []), ECtor (n, []) ->
       { x with e = EConst (CBool ((string_of_name m = string_of_name n) = Eq? o.po_op)) }
     | _ -> { x with e = EOp (o, [a; b]) })
  (* A garbage-collected target has nothing to free, so it prints a [free] as
     [()]; deleting it here instead lets the [if] or [match] it was the only
     effect of collapse as well. *)
  | EOp ({ po_op = BufFree }, [b]) when gc_target () -> only_effect x (simpl b)
  | _ -> map_children simpl x

and simpl_branch (br:branch) : ML branch =
  let p, g, b = br in
  (p, (match g with None -> None | Some g -> Some (simpl g)), simpl b)

(* -------------------------------------------------------------------- *)
(* Inlining                                                             *)
(* -------------------------------------------------------------------- *)

let imax (a b : int) : int = if a >= b then a else b
let imin (a b : int) : int = if a <= b then a else b

(* How many times does [v] occur in [x]?  Capped at 2, which is all the
   decision below needs. *)
let rec count (v:string) (x:expr) : ML int =
  if occurs v x then (match x.e with
    | EVar _ -> 1
    | EMatch (s, brs) ->
      (* The branches are alternatives, so the worst one is the count. *)
      imin 2 (count v s + (brs |> List.fold_left (fun acc (_, g, b) ->
               imax acc (count v b + (match g with None -> 0 | Some g -> count v g))) 0))
    | EIf (c, a, b) -> imin 2 (count v c + imax (count v a) (count v b))
    | ETry (a, brs) -> imin 2 (count v a + (brs |> List.fold_left (fun acc (_, _, b) ->
                                imax acc (count v b)) 0))
    (* Everywhere else the children are all evaluated, so the count is their
       sum; only the three nodes above have alternatives. *)
    | _ -> fold_children (fun acc e -> imin 2 (acc + count v e)) 0 x)
  else 0

(* How many times does [v] occur in [x] as written, alternatives included?
   Capped at 2.  This is the count that measures code size, where [count]
   measures work: substituting something used once in each of n branches
   copies it n times. *)
let rec occurrences (v:string) (x:expr) : ML int =
  if occurs v x then (match x.e with
    | EVar _ -> 1
    | _ -> fold_children (fun acc e -> imin 2 (acc + occurrences v e)) 0 x)
  else 0

(* Duplicating an argument is only sound when evaluating it is unobservable,
   and only desirable when it is trivial; otherwise it gets a [let], which the
   simplifier will drop again if the parameter turns out to be unused. *)
let is_atomic (e:expr) : bool =
  match e.e with
  | EVar _ | EConst _ | EQual _ -> true
  | _ -> false

let inline_call (bs : list binder) (body:expr) (args:list expr) (at:expr) : ML expr =
  let sm : subst = HashTable.create 10 in
  let lets = List.zip bs args |> List.collect (fun (b, a) ->
    if is_atomic a || (is_pure a.eff && count b.b_name body <= 1)
    then (HashTable.add sm b.b_name a; [])
    else
      let v = rename b.b_name in
      HashTable.add sm b.b_name { a with e = EVar v };
      [(v, b.b_ty, a)]) in
  let r = sub sm body in
  let r = { r with ty = at.ty; eff = at.eff } in
  List.fold_right (fun (v, ty, a) acc ->
    { acc with e = ELet (v, ty, a, acc) }) lets r

(* Beta: [(fun bs -> body) args].  With more arguments than binders the
   surplus is re-applied to the result; with fewer, nothing happens, because a
   partial application is a closure and turning it into one would be a
   different program. *)
let beta (bs : list binder) (body:expr) (args:list expr) (at:expr) : ML expr =
  let n = List.length bs in
  if List.length args < n then at
  else
    let given, extra = List.splitAt n args in
    (* With a surplus, the inlined body has the body's type, not the call's. *)
    let r = inline_call bs body given (if Nil? extra then at else { at with ty = body.ty }) in
    match extra with
    | [] -> r
    | _ -> { at with e = EApp (r, extra) }

(* Iota: match a constructor application against a pattern, yielding the
   bindings it makes.  [None] means "cannot tell", which is the answer for
   anything the analysis does not model, and leaves the match alone. *)
let rec match_pat (p:pat) (e:expr) : ML (option (list (string & expr))) =
  match p, e.e with
  | PWild, _ -> Some []
  | PVar v, _ -> Some [(v, e)]
  | PCtor (n, ps), ECtor (m, es) ->
    if string_of_name n = string_of_name m then match_pats ps es else None
  | PRecord (_, fs), ERecord (_, es) ->
    (* A record pattern need not mention every field, and the fields need not
       be in declaration order, so this pairs them up by name rather than by
       position.  A field the value does not have means "cannot tell". *)
    fs |> List.fold_left (fun acc (f, q) ->
      match acc, es |> List.tryFind (fun (g, _) -> g = f) with
      | Some bs, Some (_, e1) ->
        (match match_pat q e1 with Some bs' -> Some (bs @ bs') | None -> None)
      | _ -> None) (Some [])
  | PTuple ps, ETuple es -> match_pats ps es
  | PConst c1, EConst c2 -> if const_eq c1 c2 then Some [] else None
  | _, _ -> None

and match_pats (ps:list pat) (es:list expr) : ML (option (list (string & expr))) =
  match ps, es with
  | [], [] -> Some []
  | p :: ps, e :: es ->
    (match match_pat p e, match_pats ps es with
     | Some l1, Some l2 -> Some (l1 @ l2)
     | _ -> None)
  | _ -> None

(* Selecting a branch discards the scrutinee's other fields, so it is only
   sound when building them was unobservable. *)
let rec ctor_args_pure (e:expr) : ML bool =
  match e.e with
  | ECtor (_, es) -> es |> List.for_all (fun a -> is_pure a.eff)
  | ETuple es -> es |> List.for_all (fun a -> is_pure a.eff)
  | _ -> false

(* Issue 4630.  The bindings a constructor's fields carry, floated out of it:
   [C (a, (let y = e in D (y, y)))] is [let y = e in C (a, D (y, y))].  The
   function returned rebuilds the spine around whatever the caller puts in the
   constructor's place, and each rebuilt node reuses [at], as {!float_lets}
   does.

   [None] unless every field that is left is pure.  That is what makes the
   floating sound: a binding now runs before the fields to its left, which is
   unobservable only because they are pure -- and iota, the only reason to
   ask, needs them pure anyway.  Names are unique within a definition (see
   {!sub}), so widening a binding's scope captures nothing. *)
let rec float_ctor_lets (at:expr) (e:expr) : ML (option ((expr -> ML expr) & expr)) =
  let fields (es:list expr) (mk_e:list expr -> expr') : ML (option ((expr -> ML expr) & expr)) =
    let rs = es |> List.map (float_ctor_lets at) in
    if rs |> List.existsb None? then None
    else
      let rs = rs |> List.map Some?.v in
      let wrap (r:expr) : ML expr = List.fold_right (fun (wr : (expr -> ML expr) & expr) (acc:expr) -> fst wr acc) rs r in
      Some (wrap, { e with e = mk_e (rs |> List.map snd); eff = E_Pure }) in
  match e.e with
  | ELet (v, t, a, b) ->
    (match float_ctor_lets at b with
     | Some (w, b) -> Some ((fun (r:expr) -> { at with e = ELet (v, t, a, w r) } <: ML expr), b)
     | None -> None)
  | ESeq (a, b) ->
    (match float_ctor_lets at b with
     | Some (w, b) -> Some ((fun (r:expr) -> { at with e = ESeq (a, w r) } <: ML expr), b)
     | None -> None)
  | ECtor (n, es) -> fields es (fun es -> ECtor (n, es))
  | ETuple es -> fields es (fun es -> ETuple es)
  | _ -> if is_pure e.eff then Some ((fun (r:expr) -> r <: ML expr), e) else None

(* Does [iota] select a branch?  [float_ctor_lets] leaves every field pure,
   so [ctor_args_pure] needs no asking on that path. *)
let iota_fires (brs:list branch) (scrut:expr) : ML bool =
  match brs with
  | (p, None, _) :: _ -> Some? (match_pat p scrut)
  | _ -> false

let rec iota (brs:list branch) (scrut:expr) (at:expr) : ML expr =
  match brs with
  | [] -> at
  | (p, None, body) :: brs ->
    (match match_pat p scrut with
     | None -> at
     (* The bindings go through [inline_call] rather than becoming [let]s: a
        field used once has to be *substituted*, or the head of the enclosing
        application is a [let] and the beta rule below never sees the function
        it is wrapping. *)
     | Some bnds ->
       inline_call (bnds |> List.map (fun (v, (a:expr)) -> { b_name = v; b_ty = a.ty }))
                   body (bnds |> List.map snd) at)
  (* A guard has to be evaluated before the branch is known. *)
  | _ -> at

(* Beta and iota to a fixed point.  This is what collapses a record of
   functions: inlining a projector leaves [(match C f g with C (p, s) -> s) x],
   which iota turns into [f x] and beta into [f]'s body.  Neither rule fires on
   its own, and each one exposes work for the other, so a rewritten node is
   re-examined rather than merely rebuilt. *)
(* Does every occurrence of [v] in [x] sit in the head position of an
   application?  ([v] not occurring at all counts.) *)
let rec called_only (v:string) (x:expr) : ML bool =
  if not (occurs v x) then true
  else match x.e with
  | EVar _ -> false
  | EApp (h, es) ->
    (match h.e with
     | EVar w -> w = v && called_only_list v es
     | _ -> called_only v h && called_only_list v es)
  (* Every other node is transparent to the question: it holds of the node
     exactly when it holds of each of its children. *)
  | _ -> for_all_children (called_only v) x

and called_only_list (v:string) (es:list expr) : ML bool =
  es |> List.for_all (called_only v)

(* A *forwarder* is a pure, non-recursive definition whose body is exactly one
   of its own binders -- [let id_fn phi = phi], and, in EverParse's CDDL
   library, [CDDL.Spec.EqTest.mk_eq_test], which lowers to [return phi;].
   Applied to all its arguments it is the identity on one of them, so a
   saturated call reduces to that argument.

   Doing this is what turns [let wrapped = id_fn band] into [let wrapped =
   band], which the [EQual] case of [eta_expand_decl] then expands into a real
   function.  Without it the definition stays a *variable* of function-pointer
   type, initialized in [custard_init_globals] -- and section 27 is what that
   costs: a pure, total, compile-time-constant function becomes runtime state,
   and the public entry point calling it segfaults on a null pointer if the
   initializer has not run.

   Unlike widening [cheap_expr], this cannot duplicate work: it *removes* a
   call rather than moving one into every call site.  That distinction is the
   whole reason to prefer it -- [cheap_expr] admits [EApp] of arbitrary named
   functions, so relaxing the arity bound in [eta_expand_decl] would let
   [let table : int -> int = build_table 1000000] be re-evaluated per call. *)
let forwarders : ref (HashTable.t string (int & int)) = mk_ref (HashTable.create 0)

let forwarder_table (prog:program) : ML (HashTable.t string (int & int)) =
  let t : HashTable.t string (int & int) = HashTable.create 50 in
  prog |> List.iter (fun d ->
    match d with
    | DLet l when Cons? l.dl_binders && is_pure l.dl_eff
               && not (l.dl_flags |> List.existsb Rec?) ->
      (match l.dl_body.e with
       | EVar v ->
         let n = List.length l.dl_binders in
         let found =
           l.dl_binders |> List.fold_left (fun (acc, k) (b:binder) ->
             ((if b.b_name = v && acc < 0 then k else acc), k + 1)) (-1, 0) in
         let found = fst found in
         if found >= 0 then HashTable.add t (string_of_name l.dl_name) (n, found)
       | _ -> ())
    | _ -> ());
  t

(* Section 129.  May this expression be moved to the places a field of it is
   read, however many there are?  {!dup_ok} is the same question for a value
   that is already a variable or a projection; this widens it by the class
   {!cheap_expr}'s comment calls the same class of work as the [ECast] beside
   it -- bounded, allocating nothing, and no more expensive to repeat than its
   operands.  A call or an allocation is *not* in it: re-evaluating one costs,
   and moving one into a loop costs a great deal.  Purity is required on top,
   because the fields that are never read disappear. *)
let rec reeval (e:expr) : ML bool =
  is_pure e.eff &&
  (match e.e with
   | EVar _ | EConst _ | EQual _ -> true
   | EProj (a, _, _) -> reeval a
   | EDiscrim (a, _) -> reeval a
   | ECast (a, _) -> reeval a
   | ECoerce (a, _) -> reeval a
   | EOp (_, es) -> es |> List.for_all reeval
   (* A constructor of [reeval] fields is in the class too, by section 103's
      argument for {!cheap_expr}: in C it is a compound literal and allocates
      nothing.  In OCaml it would allocate, but only if it survived, and the
      only reason this predicate is asked is that every copy is about to be
      taken apart again.  It has to be here, because a nested tuple is exactly
      what [let (a, (b, _)) = p] destructures. *)
   | ECtor (_, es) -> es |> List.for_all reeval
   | ETuple es -> es |> List.for_all reeval
   | ERecord (_, fs) -> fs |> List.for_all (fun (_, (e:expr)) -> reeval e)
   | _ -> false)

(* An [EProj] out of a value that is right there.  The rewrites below leave one
   behind wherever a field had to be put back together, and this is what makes
   the reconstruction cost nothing in the case that matters -- a projection out
   of a field that was itself projected out. *)
(* Section 129.  Is every occurrence of [v] taken apart on the spot: the
   scrutinee of a [match], or the target of a projection?  Then a constructor
   bound to [v] may be substituted for it, because [iota] above and
   {!unbuild} below take every copy apart again and none of them is ever
   built. *)
let rec destructed_only (v:string) (x:expr) : ML bool =
  let g = destructed_only v in
  let scrut (s:expr) : ML bool =
    match s.e with EVar w -> w = v | _ -> g s in
  let brs_ok (brs:list branch) : ML bool =
    brs |> List.for_all (fun (b:branch) ->
      let _, gd, bd = b in
      (match gd with Some gd -> g gd | None -> true) && g bd) in
  match x.e with
  | EVar w -> w <> v
  | EProj (e1, _, _) -> (match e1.e with EVar w -> w = v || g e1 | _ -> g e1)
  | EMatch (s, brs) -> scrut s && brs_ok brs
  | ETry (s, brs) -> g s && brs_ok brs
  | _ -> for_all_children g x

let rec reduce (x:expr) : ML expr =
  match x.e with
  | EApp (h, args) ->
    let h = reduce h in
    let args = args |> List.map reduce in
    (match h.e with
     | EFun (bs, body) when List.length bs <= List.length args ->
       reduce (beta bs body args { x with e = EApp (h, args) })
     (* Every argument must be pure, because the ones not returned are
        dropped.  ANF has already made each operand pure, so this holds in
        practice and costs nothing to check. *)
     | EQual (n, _) when (match HashTable.try_find !forwarders (string_of_name n) with
                          | Some (a, _) -> a = List.length args
                                        && args |> List.for_all (fun (e:expr) -> is_pure e.eff)
                          | None -> false) ->
       let _, i = Some?.v (HashTable.try_find !forwarders (string_of_name n)) in
       let arg = List.nth args i in
       (* The call site's type, not the argument's: they denote the same type
          but the caller's is the one the surrounding code was built against,
          and an abbreviation is the better name for it. *)
       { arg with ty = x.ty }
     (* Commuting conversion: an application whose head is a [match] whose
        arms are lambdas.  None of the backends has closures, so the arms
        have to meet their argument where beta can fire, and the only place
        that can happen is inside the arms.  Restricted to atomic arguments,
        which are pure and free to duplicate; the scrutinee is evaluated
        exactly once either way, since it stays where it is and only the
        application moves. *)
     | EMatch (scrut, brs) when args |> List.for_all is_atomic
                             && brs |> List.existsb (fun (_, _, bd) -> EFun? bd.e) ->
       (* An application typed [any] says nothing about an arm whose arrow
          says more: the call of one arm's lambda may be typed [any] because
          another arm calls a definition not extracted yet, and beta hands
          its type on to the body -- an unboxed [bool] typed [any]. *)
       let rec peel (n:int) (t:cty) : option cty =
         if n = 0 then Some t else
         match t with
         | TArrow (_, _, r) -> peel (n - 1) r
         | _ -> None in
       let arm_ty (bd:expr) : cty =
         if not (TAny? x.ty) then x.ty else
         match peel (List.length args) bd.ty with
         | Some t -> t
         | None -> x.ty in
       let brs = brs |> List.map (fun (p, gd, (bd:expr)) ->
         (p, gd, { x with e = EApp (bd, args); ty = arm_ty bd })) in
       reduce { x with e = EMatch (scrut, brs) }
     (* Cherry: [(f a) b] is [f a b], which the printer splits by [f]'s
        arity again; otherwise [f a] builds a partial application only to
        apply it at once.  Inlining makes these: [lookup_opt s c = c
        (get_option s)] given [c = as_option (as_list as_string)].  [b] must
        be pure, since it now runs before the call of [f a] if that call is
        saturated. *)
     | EApp (f, a) when Options.custard_cherry () && EQual? f.e
                     && args |> List.for_all (fun (e:expr) -> is_pure e.eff) ->
       { x with e = EApp (f, a @ args) }
     | _ -> { x with e = EApp (h, args) })

  | EMatch (scrut, brs) ->
    let scrut = reduce scrut in
    (* Issue 4630.  A field of the constructor that is under a [let] hides
       the constructor from [iota] -- the nested tuple a recursive builder
       returns, [let m = .. in (m, (let y = e in (y, y)))], is exactly this.
       The bindings, the scrutinee's own and its fields', are floated out in
       front of the [match], but only when iota then fires: otherwise the
       scrutinee is left as it was written. *)
    let floated : option ((expr -> ML expr) & expr) =
      if iota_fires brs scrut then None
      else match scrut.e with
           | ECtor _ | ETuple _ | ELet _ | ESeq _ ->
             (match float_ctor_lets x scrut with
              | Some (wrap, s) -> if iota_fires brs s then Some (wrap, s) else None
              | None -> None)
           | _ -> None in
    (match floated with
     | Some (wrap, s) ->
       reduce (wrap (iota brs s { x with e = EMatch (s, brs) }))
     | None ->
    if ctor_args_pure scrut
    then
      let r = iota brs scrut { x with e = EMatch (scrut, brs |> List.map reduce_branch) } in
      (match r.e with
       | EMatch _ -> r
       | _ -> reduce r)
    else { x with e = EMatch (scrut, brs |> List.map reduce_branch) })

  | EConst _ | EVar _ | EQual _ | EAny | EAbort _ | EUnreachable _ -> x
  (* Section 3.1: the backends have no closures, so a let-bound lambda that is
     only ever *called* has to reach its call, where beta can fire.  A lambda
     is a value, so moving it duplicates no work, and a single occurrence
     duplicates no code.  Pulse's [with_invariants] produces exactly this
     shape: a thunk bound to a name and applied to [()] two lines later, twice
     over.

     Restricted to occurrences in head position, and to the direct-to-C
     backend.  A lambda that is *passed* rather than called is a closure
     however it is bound, so moving it buys nothing; and beta gives the result
     the type of the application node it replaces, which is not always as
     precise as the body's own -- on the OCaml path that turned a [ref] into
     [any], and an [any] prints as an array rather than as a [ref].  C has no
     closures at all, so there the inlining is not an optimization but the
     only way the program compiles.

     Cherry has heap closures, so there it *is* an optimization, and one that
     must not copy code: [count] takes the worst branch, so a helper called
     once in each arm of a [match] would be copied into every arm, and the
     helpers it calls into each copy.  In [FStarC.TypeChecker.Rel.solve_t']
     that made a single C function of 200,000 lines with a 1.2MB stack frame.
     Under Cherry the lambda is substituted only where it is written once. *)
  | ELet (v, ty, e1, e2) ->
    let e1 = reduce e1 in
    (* The body first: the rewrites below ask questions about how [v] is used,
       and a copy binding or a match sitting unreduced in [e2] answers them
       wrongly.  [let p = ctor in let q = p in match q] is the shape that
       matters -- read top-down, [p] is not [destructed_only] because [q]'s
       definition uses it, and the copy that would fix that has not been
       propagated yet. *)
    let e2 = reduce e2 in
    if Options.codegen_c ()
       && EFun? e1.e && called_only v e2
       && (if Options.custard_cherry () then occurrences v e2 <= 1
           else count v e2 <= 1) then
      let sm : subst = HashTable.create 5 in
      HashTable.add sm v e1;
      reduce (sub sm e2)
    (* Section 129.  A constructor that is bound and then only ever taken
       apart.  [let (a, b) = p] is exactly this shape --- F* binds the
       scrutinee to [_letpattern] and matches it --- and so is any caller that
       builds a tuple for an [inline_for_extraction] callee which destructures
       it.  The binding stops [iota] from ever seeing a constructor, so the
       tuple is built, named and read back out in the generated code.

       Substituting it is sound because every field is [reeval]: the ones a
       branch keeps may be moved and repeated, and the ones it discards are
       pure and so may be dropped --- which is the same pair of conditions
       [ctor_args_pure] asks of a scrutinee that is a constructor already.
       [sub] renames as it goes, so a binder of the same name inside [e2]
       cannot capture. *)
    (* A copy binding.  F* puts one in front of a pattern match whose
       scrutinee is already a variable, so [let (a, b) = p] inside an inlined
       callee arrives here as [let _letpattern = p in match _letpattern with
       ...].  That defeats both rewrites at once: the fold below wants the
       *definition* to be a constructor, and it is a variable, while the
       constructor one binding further up is no longer [destructed_only]
       because this binding's right-hand side is a bare use of it.
       Propagating the copy first puts the constructor and the match next to
       each other, which is what every rewrite here is written against. *)
    else if (match e1.e with EVar _ -> true | _ -> false) && is_pure e1.eff then
      let sm : subst = HashTable.create 5 in
      HashTable.add sm v e1;
      reduce (sub sm e2)
    else if (match e1.e with
             | ECtor (_, es) | ETuple es -> es |> List.for_all reeval
             | ERecord (_, fs) -> fs |> List.for_all (fun (_, (e:expr)) -> reeval e)
             | _ -> false)
            && destructed_only v e2 then
      let sm : subst = HashTable.create 5 in
      HashTable.add sm v e1;
      reduce (sub sm e2)
    else { x with e = ELet (v, ty, e1, e2) }
  | _ -> map_children reduce x

and reduce_branch (br:branch) : ML branch =
  let p, g, b = br in
  (p, (match g with None -> None | Some g -> Some (reduce g)), reduce b)

let reduce_decls (prog:program) : ML program =
  prog |> List.map (fun d ->
    match d with
    | DLet dl -> DLet { dl with dl_body = reduce dl.dl_body }
    | d -> d)

(* [Inline] declarations are substituted at their fully applied uses.  A use
   that is *not* fully applied keeps the declaration alive, so it is emitted
   after all; that is rare enough not to be worth eta-expanding, except
   under Cherry where one of the arguments is a lambda (below). *)
(* The type variables of a polymorphic definition, replaced by the type
   arguments of a call to it.  The monomorphizing backends have none left by
   now; the ML ones print some operations by the type of their operand, as
   [!r] for a [BufRead] on a reference, so an inlined body has to say what its
   variables are at the call. *)
let rec subst_expr_ty (s:list (string & cty)) (x:expr) : ML expr =
  let x = map_children (subst_expr_ty s) x in
  let f = subst_cty s in
  let fb (b:binder) : ML binder = { b with b_ty = f b.b_ty } in
  let e = match x.e with
    | EQual (n, tys) -> EQual (n, List.map f tys)
    | ELet (v, ty, a, b) -> ELet (v, f ty, a, b)
    | EFun (bs, b) -> EFun (List.map fb bs, b)
    | ECoerce (a, t) -> ECoerce (a, f t)
    | ECast (a, t) -> ECast (a, f t)
    | e -> e in
  { x with e = e; ty = f x.ty }

let instantiate (typars:list string) (tys:list cty) (bs:list binder) (body:expr)
  : ML (list binder & expr) =
  if Nil? typars || List.length typars <> List.length tys then (bs, body)
  else
    let s = List.zip typars tys in
    (bs |> List.map (fun (b:binder) -> { b with b_ty = subst_cty s b.b_ty }),
     subst_expr_ty s body)

let rec inline_expr (tbl : HashTable.t string (list string & list binder & expr)) (used : HashTable.t string bool) (x:expr)
  : ML expr =
  (* [used] records the [Inline] declarations that had to be kept after all,
     either because a use was not fully applied or because it came before the
     definition (which a mutually recursive group can do). *)
  let g = inline_expr tbl used in
  (* [args] have been rewritten already. *)
  let rec app (n:name) (tys:list cty) (args:list expr) : ML expr =
    let lookup () : ML (option (list binder & expr)) =
      match HashTable.try_find tbl (string_of_name n) with
      | Some (ps, bs, body) -> Some (instantiate ps tys bs body)
      | None -> None in
    (match lookup () with
     (* Over-application is common and must be handled: F* stores the
        projector of an arrow-typed field as a one-binder function returning a
        function, so every use of it is applied to one argument too many. *)
     | Some (bs, body) when List.length bs <= List.length args ->
       let given, extra = List.splitAt (List.length bs) args in
       let r = inline_call bs body given (if Nil? extra then x else { x with ty = body.ty }) in
       (match extra, r.e with
        | [], _ -> r
        (* An eta-reduced body, [for_some f = existsb f]: the surplus
           arguments complete its application rather than applying the
           closure it would build.  Cherry splits an over-application by
           the callee's arity again; the other backends would see one.
           The completed call may be to an [Inline] declaration in turn --
           [( let! ) = bind] is -- which the body, rewritten while still
           partial, could not inline. *)
        | _, EApp ({e = EQual (n', tys')}, a) when Options.custard_cherry () ->
          app n' tys' (a @ extra)
        | _, EApp (h, a) when Options.custard_cherry () -> { x with e = EApp (h, a @ extra) }
        | _ -> { x with e = EApp (r, extra) })
     (* Cherry, [@@custard_inline] on a combinator.  [eta_reduce] has made
        many a caller [add k = apply f], so the lambda only meets its call if
        the partial application becomes [fun x -> body], whose binders
        [eta_expand] moves back into the caller's parameters.  It is a
        closure either way, and one rather than two (the lambda's and the
        partial application's) when it stays one. *)
     | Some (bs, body) when Options.custard_cherry () && Cons? args
                         && args |> List.existsb (fun (a:expr) -> EFun? a.e) ->
       let given, rest = List.splitAt (List.length args) bs in
       (* With values for arguments, the bindings [inline_call] makes for
          them can go inside the lambda, where they do not stop [eta_expand];
          a lambda bound there and only called is then no closure either. *)
       if args |> List.for_all (fun (a:expr) -> is_atomic a || EFun? a.e)
       then { x with e = EFun (rest, inline_call given body args body) }
       else
       let lam = { x with e = EFun (rest, body) } in
       inline_call given lam args x
     | _ -> HashTable.add used (string_of_name n) true;
            { x with e = EApp ({ x with e = EQual (n, tys) }, args) }) in
  match x.e with
  | EApp ({e = EQual (n, tys)}, args) -> app n tys (args |> List.map g)
  | EQual (n, tys) ->
    (match HashTable.try_find tbl (string_of_name n) with
     | Some (ps, [], body) -> inline_call [] (snd (instantiate ps tys [] body)) [] x
     | _ -> HashTable.add used (string_of_name n) true; x)
  | _ -> map_children g x

(* -------------------------------------------------------------------- *)
(* Eta reduction                                                        *)
(* -------------------------------------------------------------------- *)

(* F* stores the projector of a field whose type is an arrow eta-expanded:
   [let __proj__Mkht_t__item__hashf projectee x = (match projectee with ... ) x].
   Extraction faithfully reproduces that, and the extra binder then defeats
   both projector inlining (which needs an exactly saturated use) and the C
   backend (which sees a call with too few arguments).  Dropping a trailing
   binder that is applied to a pure head, and to nothing else, is always sound;
   the arrow it used to consume moves into the result type.

   It stops while a non-[unit] binder remains, not merely any binder.  On the
   karamel backends a definition keeps its [unit] binders (Mono's rule 1),
   and a [fn f (_:unit) : t = (x:_) ...] forwarding to [g x] would otherwise
   be reduced to [f () = g] and expanded back under [g]'s binder names rather
   than its own -- the same function, renamed.

   Under Cherry the other arguments must be atoms.  Reducing
   [mk_Tm_delayed lr pos = mk (Tm_delayed ..) pos] would leave a definition
   that builds a partial application of [mk], allocated and then applied at
   every call, and that [eta_expand] does not undo, since its body computes. *)

let rec split_last (es:list 'a) : ML (option (list 'a & 'a)) =
  match es with
  | [] -> None
  | [e] -> Some ([], e)
  | e :: es -> (match split_last es with
                | Some (pre, last) -> Some (e :: pre, last)
                | None -> None)

let rec eta_reduce (bs:list binder) (body:expr) (ret:cty) (ef:eff)
  : ML (list binder & expr & cty & eff) =
  match split_last bs, body.e with
  | Some (bs', b), EApp (f, args)
      when bs' |> List.existsb (fun (b:binder) -> not (TUnit? b.b_ty)) ->
    (match split_last args with
     | Some (args', { e = EVar v }) when v = b.b_name
                                      && is_pure f.eff
                                      && not (occurs v f)
                                      && not (args' |> List.existsb (occurs v))
                                      && not (Options.custard_cherry ()
                                              && not (List.for_all is_atomic args')) ->
       let ret' = TArrow (b.b_ty, ef, ret) in
       let body' = match args' with
                   | [] -> { f with ty = ret' }
                   | _ -> { body with e = EApp (f, args'); ty = ret'; eff = E_Pure } in
       eta_reduce bs' body' ret' E_Pure
     | _ -> (bs, body, ret, ef))
  | _ -> (bs, body, ret, ef)

(* The declarations this run links against rather than compiles, as the units
   that compiled them emitted them.  No pass here decides anything about them
   -- a type's representation is settled, and {!FStarC.Custard.Layout} hands it
   over in a [verdicts] -- but the passes that ask how many constructors a type
   has, what its fields are called, or what a function's declared argument
   types are, still have to be able to see them.  The last of those is not
   optional: a coercion is inserted where a declared type meets a value, and a
   call to an imported function whose signature is invisible is a boundary
   that silently disappears.  A [ref] rather than an argument threaded through
   a dozen functions, for the same reason
   {!FStarC.Custard.PrintOCaml.externals} is one: it is constant for a whole
   program.  Set by {!run}. *)
let imported_types : ref (list decl) = mk_ref []

(* The program as the *declaration*-inspecting passes should see it.  An
   imported declaration is visible to a question about a declaration and
   invisible to everything else: it is not rewritten, not re-decided, and not
   emitted. *)
let with_imports (prog:program) : ML program =
  match !imported_types with
  | [] -> prog
  | ds -> ds @ prog

(* -------------------------------------------------------------------- *)
(* Eta expansion                                                        *)
(* -------------------------------------------------------------------- *)

(* The opposite direction, and for the opposite reason.  A definition whose
   result type is still an arrow is a partial application, which OCaml is happy
   with and C is not: karamel reports "cannot enforce arity at call-site" and
   emits a call through a function pointer that no longer type-checks.  Three
   shapes in the dice example are exactly this -- [let hacl_hash = hacl_hash0],
   a Pulse [fn] whose last argument [eta_reduce] had just removed, and a
   wrapper that forwards a field.

   Only a *cheap* body may be expanded, because expansion re-evaluates it on
   every call.  An under-applied call allocates a closure and runs nothing, so
   it qualifies; anything that computes before returning a function does not,
   which is the hazard section 13.5 records for specialization.  Effects are
   excluded for the same reason, and that is also what keeps a top-level
   stateful value from being turned into a function. *)
let rec cheap_expr (x:expr) : ML bool =
  is_pure x.eff &&
  (match x.e with
   | EConst _ | EVar _ | EQual _ -> true
   | EApp (f, args) -> cheap_expr f && List.for_all cheap_expr args
   | ECast (e, _) | ECoerce (e, _) | EProj (e, _, _) -> cheap_expr e
   (* Section 33.2.  A lambda's *body* is not evaluated when the lambda is,
      so the cost of re-evaluating one is the closure and nothing else --
      which is the same cost the under-applied call this pass replaces was
      already paying, and none at all once [lift_lambdas] has run.  Asking
      whether the body is cheap would be asking the wrong question: it is a
      bound on work that does not happen here.

      This is not a widening for its own sake.  Pulse writes
      [f (fun x -> ...) r] and [eta_reduce] removes the [r], so a lambda
      argument is exactly what stands between the pass and every partially
      applied Pulse [fn] (section 33.2). *)
   | EFun _ -> true
   (* An operator application is the same class of work as the [ECast] beside
      it: bounded, allocating nothing, and no more expensive to repeat than
      the argument it is applied to.  A memory operation is an [EOp] too --
      Pulse writes [BufRead] and [BufWrite] as one -- and is excluded by the
      effect test above rather than by the shape, which is where that
      distinction belongs. *)
   | EOp (_, es) -> List.for_all cheap_expr es
   (* Section 103.  Building a value is the same class of work again.  A
      constructor application is bounded by its arguments, allocates in C
      exactly what a compound literal allocates -- nothing, for the nullary
      case this was found on -- and is *already* cheaper than what it
      replaces: the under-applied call this pass exists to remove allocates
      a closure over the very arguments in question.  A nullary constructor
      in OCaml is an immediate, so there it is free outright.

      Left out deliberately: [ELet], [EMatch], [EIf] and the rest of the
      statement forms.  The question section 25.3 asks is whether the body
      may be re-evaluated at every call, and those are where a body has a
      cost that is not read off its operands. *)
   | ECtor (_, es) | ETuple es -> List.for_all cheap_expr es
   | ERecord (_, fs) -> List.for_all (fun (_, e) -> cheap_expr e) fs
   (* Reading a tag, in the class of the [EProj] above it. *)
   | EDiscrim (e, _) -> cheap_expr e
   | _ -> false)

let rec arrow_arity (c:cty) : ML int =
  match c with
  | TArrow (_, _, b) -> 1 + arrow_arity b
  | _ -> 0

(* How many arguments the callee still wants.  Bounding the expansion by this
   rather than by the result type is what makes the pass safe: a definition
   whose declared result type carries more arrows than its body has room for
   -- which [eta_reduce] and the abbreviation peeling of section 7.3 can both
   produce -- would otherwise be expanded into an over-application.

   How many arguments the emitted object accepts.  For a definition with
   binders that is its binder count; for a *parameterless* one of arrow type
   it is the arity of that type, because such a definition is lowered to a
   variable of function-pointer type and a call through it supplies every
   argument at once.  Getting the second case wrong is what let section 26's
   [let e : bool -> bool -> bool = ap band] escape: read as arity 0, its
   callers were owed nothing and stayed eta-short. *)
let decl_arity (prog:program) : ML (HashTable.t string int) =
  let tbl : HashTable.t string int = HashTable.create 100 in
  prog |> List.iter (fun d ->
    match d with
    | DLet l ->
      HashTable.add tbl (string_of_name l.dl_name)
        (if Cons? l.dl_binders then List.length l.dl_binders
         else arrow_arity l.dl_ret)
    | DExternal x -> HashTable.add tbl (string_of_name x.dx_name) (arrow_arity x.dx_ty)
    | _ -> ());
  tbl

(* Section 96.  The binder *names* a definition has, in order.  Eta-expansion
   invents binders, and a name it invents is a name the reader has to carry:
   the arrow it reads the type off has no name in it -- [TArrow] is
   [cty & eff & cty] -- so [eta], [eta1] was all it could say.  The names are
   not lost, though, they are on the *callee*, one position further along the
   spine, which is where a wrapper's parameters got their meaning in the first
   place.  [base_name] because a declaration's binders carry extraction's
   uniquifying suffix and [rename] would otherwise stack a second one. *)
let decl_binder_names (prog:program) : ML (HashTable.t string (list string)) =
  let tbl : HashTable.t string (list string) = HashTable.create 100 in
  prog |> List.iter (fun d ->
    match d with
    | DLet l ->
      HashTable.add tbl (string_of_name l.dl_name)
        (l.dl_binders |> List.map (fun (b:binder) -> base_name b.b_name))
    | _ -> ());
  tbl

(* The head of [((h a) b) c] and all of its arguments. *)
let rec app_spine (x:expr) (args:list expr) : expr & list expr =
  match x.e with
  | EApp (h, es) -> app_spine h (es @ args)
  | _ -> x, args

(* The fewest arguments any use of a name supplies.  Expansion raises a
   definition's arity, but it rewrites only the definition; every call site is
   left as it was.  That is fine when the callers were already asking for more
   than the definition accepted -- which is the whole point of section 25 --
   and a miscompilation when they were not.

   Section 30's [mk_arg (x: u8) : fixedb], where the one-field [fixedb]
   collapses to [u8 -> usize], is the second case: the definition returns a
   function pointer, which C is perfectly happy to do, and [fixedb]'s arrow
   made the pass read it as owing a second argument.  Expanded to arity two,
   its callers -- correct at arity one, and with nothing left to expand -- were
   rejected as partial applications.

   Only a use this pass cannot itself grow may pin a name.  The head call of
   an expandable definition's body is exactly the one that can: [go] appends
   to it, which is how the chain of section 25 resolves, so
   [let call_g_partial a : bool -> bool = g a] must not be read as pinning [g]
   to one argument -- it is about to be given its second.  Every other use --
   under a [let], in an argument, as a bare address -- is final, and that is
   the only kind [mk_arg] has. *)
let rec expr_uses (acc : HashTable.t string int) (x:expr) : ML unit =
  let note (n:name) (k:int) : ML unit =
    let s = string_of_name n in
    match HashTable.try_find acc s with
    | Some m when m <= k -> ()
    | _ -> HashTable.add acc s k in
  let sub (es:list expr) : ML unit = List.iter (expr_uses acc) es in
  match x.e with
  (* [(f a) b] supplies both: {!flatten_apps} makes one call of it once [f]
     has grown to accept them. *)
  | EApp _ ->
    (match app_spine x [] with
     | { e = EQual (n, _) }, es -> note n (List.length es); sub es
     | h, es -> expr_uses acc h; sub es)
  (* A bare address pins the arity in C, where it is a function pointer of
     that type; Cherry builds a closure instead, which any arity can back.
     Pinning there kept [let compare s1 s2 = S.compare s1 s2] at the one
     binder [eta_reduce] left it, because of a [sort_with compare]
     elsewhere, and every direct call allocated a partial application. *)
  | EQual (n, _) -> if not (Options.custard_cherry ()) then note n 0
  (* Every other use is final, so nothing below the first two cases needs to
     be distinguished -- only visited. *)
  | _ -> iter_children (expr_uses acc) x

let use_arity (prog:program) : ML (HashTable.t string int) =
  let tbl : HashTable.t string int = HashTable.create 100 in
  prog |> List.iter (fun d ->
    match d with
    | DLet l ->
      let growable =
        is_pure l.dl_eff && cheap_expr l.dl_body && arrow_arity l.dl_ret > 0 in
      (match app_spine l.dl_body [] with
       | { e = EQual _ }, es when growable -> List.iter (expr_uses tbl) es
       | _ -> expr_uses tbl l.dl_body)
    | _ -> ());
  tbl

let eta_expand_decl (tbl : HashTable.t string int) (uses : HashTable.t string int) (l:dlet) : ML dlet =
  (* Section 33.1.  A body that *is* a lambda is not the section 25.3
     re-evaluation hazard, and it is not eta-expansion either: there is
     nothing in front of the lambda to re-evaluate, so moving its binders
     into the parameter list is a syntactic identity in every target
     language.  [let f x = fun y -> e] and [let f x y = e] denote the same
     function and compile to the same code.

     It has to be done here all the same, because until it is, the
     definition's result type is an arrow and its body is a closure over its
     own parameters -- which the C backend rejects as a captured lambda
     rather than compiling as the second parameter it is.  Nothing else in
     the pipeline does it: [eta_reduce] runs in the other direction, and the
     expansion below cannot, because it works by *applying* the body and a
     lambda applied to a fresh variable is a redex, not a parameter.

     Section 80.2.  Syntactic identity for the definition is not identity for
     the *program*: absorbing a binder raises the arity every call site has to
     meet, and a site that supplies fewer is a partial application the C
     backend rejects.  So this is bounded by the callers exactly as the
     expansion below is.  [use_arity] records the *smallest* spine any site
     supplies, so the bound is what every site can meet; a definition no site
     calls is unbounded.  When the bound stops the lambda from moving, it stays
     a lambda -- and a lambda in return position is what [lift_lambdas] is for,
     which is the representation C wants anyway: a pointer to a top-level
     function.  The fixpoint below re-reads [uses] each round, so a caller that
     grows first lets this run afterwards. *)
  let rec absorb (n:int) (bs:list binder) (body:expr) (ret:cty) (ef:eff)
    : ML (list binder & expr & cty & eff) =
    match body.e with
    | EFun (lbs, lbody) when Cons? lbs && List.length lbs <= n ->
      (* The declared codomain, peeled, and not [lbody.ty].  The two can
         disagree -- a reified [Tac] body is a match whose arms have the
         concrete type and whose declaration has [TAny] -- and that
         disagreement is exactly what the coercion pass is for.  Taking the
         body's own type here would silently agree with it instead, and the
         [Obj.magic] that made the arms typecheck would never be inserted. *)
      let rec peel (n:int) (t:cty) (e:eff) : ML (option (cty & eff)) =
        if n <= 0 then Some (t, e)
        else match t with
             | TArrow (_, e', b) -> peel (n - 1) b e'
             | _ -> None in
      (match peel (List.length lbs) ret ef with
       | Some (ret', ef') ->
         absorb (n - List.length lbs) (bs @ lbs) lbody ret' ef'
       | None -> (bs, body, ret, ef))
    | _ -> (bs, body, ret, ef) in
  (* Cherry calls a function with fewer arguments than it takes by building
     a partial application (cherry.md), so a caller that supplies fewer does
     not bound the expansion there: it is the callers that supply them all
     whose calls would otherwise build a closure and then call it.  A
     single [List.existsb (fv_eq_lid fv) lids] kept [fv_eq_lid fv lid] at
     the one binder [eta_reduce] left it, and every full call allocated. *)
  let bounding_uses (n:name) : ML (option int) =
    if Options.custard_cherry () then None
    else HashTable.try_find uses (string_of_name n) in
  let absorb_room =
    match bounding_uses l.dl_name with
    | Some k -> let r = k - List.length l.dl_binders in if r < 0 then 0 else r
    | None -> arrow_arity l.dl_ret in
  let abs_bs, abs_body, abs_ret, abs_ef =
    absorb absorb_room l.dl_binders l.dl_body l.dl_ret l.dl_eff in
  let l = { l with dl_binders = abs_bs; dl_body = abs_body;
                   dl_ret = abs_ret; dl_eff = abs_ef } in
  (* Only a head this program declares, and only a *pure* body: expansion
     re-evaluates the body on every call, and an under-applied call allocates a
     closure and runs nothing, which is why it qualifies. *)
  let missing =
    if not (is_pure l.dl_eff) || not (cheap_expr l.dl_body) then 0
    else
      let head, nargs = match app_spine l.dl_body [] with
                        | { e = EQual (n, _) }, args -> (Some n, List.length args)
                        | _ -> (None, 0) in
      match head with
      (* Section 30.16.  A body with no top-level head at all -- a bare
         parameter of function type, which is what [eta_reduce] leaves behind
         for [let consume i u = i u] -- has no callee arity to read.  What it
         does have is call sites, and the only reason to expand here is that
         one of them supplies more arguments than this definition accepts:
         that is precisely the over-application the C backend rejects.  So the
         demand is read off the callers, and is zero when there is none. *)
      | None ->
        (match HashTable.try_find uses (string_of_name l.dl_name) with
         | Some k ->
           let room = k - List.length l.dl_binders in
           let have = arrow_arity l.dl_ret in
           if room <= 0 then 0 else if room < have then room else have
         | None -> 0)
      | Some n ->
        (match HashTable.try_find tbl (string_of_name n) with
         | Some a when a > nargs ->
           let want = a - nargs in
           let have = arrow_arity l.dl_ret in
           let room =
             (* Never past what the callers ask for. *)
             match bounding_uses l.dl_name with
             | Some k -> if k - List.length l.dl_binders < 0
                         then 0 else k - List.length l.dl_binders
             | None -> have in
           let m = if want < have then want else have in
           if room < m then room else m
         | _ -> 0) in
  let rec go (n:int) (bs:list binder) (body:expr) (ret:cty) (ef:eff)
    : ML (list binder & expr & cty & eff) =
    if n <= 0 then (bs, body, ret, ef)
    else match ret with
         (* Section 96.  [TArrow] is [cty & eff & cty] and carries no name, so
            there is nothing better to invent here; [eta_rename_decls] puts the
            callee's names on afterwards, when every callee has its own. *)
         | TArrow (a, e, b) ->
           let v = rename "eta" in
           let arg = mk (EVar v) a E_Pure in
           let body' = match body.e with
                       | EApp (f, args) -> mk (EApp (f, args @ [arg])) b e
                       | _ -> mk (EApp (body, [arg])) b e in
           go (n - 1) (bs @ [{ b_name = v; b_ty = a }]) body' b e
         | _ -> (bs, body, ret, ef) in
  let bs, body, ret, ef = go missing l.dl_binders l.dl_body l.dl_ret l.dl_eff in
  { l with dl_binders = bs; dl_body = body; dl_ret = ret; dl_eff = ef }

(* To a fixpoint, because expanding a definition changes *its* arity and so
   what its callers are owed.  [let g : bool -> bool -> bool = f] is
   source-parameterless, so one pass reads its arity as 0 and refuses to give
   [let call_g a b = g a b] -- which [eta_reduce] has already shortened to
   [fun a -> g a] -- its second argument back; the caller is then emitted as a
   partial application, which C cannot express and rejects as "too few
   arguments" (section 25).  Each round can only add binders, and never more
   than [arrow_arity dl_ret] of them, so the total is bounded and the loop
   terminates; the fuel is the chain length, one link consumed per round. *)
let eta_expand_decls (prog:program) : ML program =
  let width (p:program) : ML int =
    List.fold_left (fun n d -> match d with
                               | DLet l -> n + List.length l.dl_binders
                               | _ -> n) 0 p in
  let rec go (fuel:int) (p:program) : ML program =
    (* With the imports: a wrapper [eta_reduce] shortened to [f out] is
       expanded back by reading [f]'s arity, and a linked [f] has its
       declaration only there (#4771). *)
    let tbl = decl_arity (with_imports p) in
    let uses = use_arity p in
    let p' = p |> List.map (fun d ->
      match d with
      | DLet l -> DLet (eta_expand_decl tbl uses l)
      | d -> d) in
    if fuel <= 0 || width p' = width p then p' else go (fuel - 1) p' in
  go (List.length prog) prog

(* [(f a) b] is [f a b] when [f] takes more arguments than [a].  Inlining makes
   these: the projector of a method takes only the dictionary, so
   [read d a i] becomes the method's body, [array_read a], applied to [i].  C
   and karamel would see a partial application of [f], and the C backend
   rejects it.

   Only as many arguments move as [f] still accepts, and what is left over
   applies the result of a full call, as before.  [b] may have any effect: a
   definition given fewer arguments than it has binders runs nothing, so there
   is nothing for [b] to be reordered with.  Anything known only by its type
   may run something at each arrow, so there the arrows [a] goes through have
   to be pure.  The type is what to ask: the inner node's own effect can be
   that of the call it was inlined from.

   After [eta_expand], which decides how many arguments [f] accepts. *)
let flatten_apps (prog:program) : ML program =
  let decls = with_imports prog in
  let arity = decl_arity decls in
  let by_type : HashTable.t string cty = HashTable.create 100 in
  decls |> List.iter (fun d ->
    match d with
    | DLet l when Nil? l.dl_binders -> HashTable.add by_type (string_of_name l.dl_name) l.dl_ret
    | DExternal x -> HashTable.add by_type (string_of_name x.dx_name) x.dx_ty
    | _ -> ());
  let rec pure_arrows (n:int) (t:cty) : bool =
    n <= 0 || (match t with
               | TArrow (_, f, r) -> is_pure f && pure_arrows (n - 1) r
               | _ -> false) in
  let rec peel (n:int) (t:cty) (f:eff) : option (cty & eff) =
    if n <= 0 then Some (t, f)
    else match t with
         | TArrow (_, f', r) -> peel (n - 1) r f'
         | _ -> None in
  (* How many more arguments [n], given [k], accepts in the same call. *)
  let room (n:name) (k:int) : ML int =
    let s = string_of_name n in
    match HashTable.try_find arity s with
    | Some a when a > k ->
      (match HashTable.try_find by_type s with
       | Some t when not (pure_arrows k t) -> 0
       | _ -> a - k)
    | _ -> 0 in
  let rec go (x:expr) : ML expr =
    let x = map_children go x in
    match x.e with
    | EApp (inner, es') ->
      (match inner.e with
       | EApp (h, es) when EQual? h.e ->
         let EQual (n, _) = h.e in
         let r = room n (List.length es) in
         if r = 0 then x
         else if List.length es' <= r then { x with e = EApp (h, es @ es') }
         else
           let now, rest = List.splitAt r es' in
           (match peel r inner.ty inner.eff with
            | Some (ty, eff) ->
              { x with e = EApp ({ inner with e = EApp (h, es @ now); ty = ty; eff = eff }, rest) }
            | None -> x)
       | _ -> x)
    | _ -> x in
  prog |> List.map (fun d ->
    match d with
    | DLet l -> DLet { l with dl_body = go l.dl_body }
    | d -> d)

(* Section 96.  Eta-expansion invents binders and calls them [eta], [eta1],
   because the arrow it reads their types off carries no name: [TArrow] is
   [cty & eff & cty].  The names are not gone, though -- they are on the
   *callee*, which is where a wrapper's parameters got their meaning in the
   first place.  A Pulse [fn] that forwards to another [fn] is eta-reduced to
   the bare head and expanded back, and came out as
   [decrypt(key, eta, eta1)]: the first binder survived because it was never
   reduced away, which is what made the result look arbitrary rather than
   merely anonymous.

   A binder is renamed only when it is passed *straight through*, at a known
   position, to a head this program declares.  That is a narrow condition and
   deliberately so: it is the only case where the callee's name is known to
   describe this value, since the argument at that position **is** this
   binder and nothing else.

   Separate from the expansion, and after it, because the expansion runs to a
   fixpoint and a wrapper of a wrapper would otherwise read its callee's names
   before the callee had any -- [use a b = wrapped a b] grows in the same round
   [wrapped] does, and never looks again.  Here the same fixpoint is run over
   naming alone, so the names propagate along a chain however long it is. *)
let eta_rename_decl (bnames : HashTable.t string (list string)) (l:dlet) : ML dlet =
  match l.dl_body.e with
  | EApp ({ e = EQual (n, _) }, args) ->
    (match HashTable.try_find bnames (string_of_name n) with
     | None -> l
     | Some ns ->
       let sm : subst = HashTable.create 10 in
       let pairs : ref (list (string & string)) = mk_ref [] in
       let bound (v:string) : ML bool =
         List.existsb (fun (b:binder) -> b.b_name = v) l.dl_binders in
       args |> List.iteri (fun j (a:expr) ->
         match a.e with
         | EVar v when base_name v = "eta" && bound v
                    && None? (HashTable.try_find sm v) ->
           if j < List.length ns then
             let nm = List.nth ns j in
             if nm <> "" && base_name nm <> "eta" then
               let nv = rename nm in
               HashTable.add sm v (mk (EVar nv) a.ty a.eff);
               pairs := (v, nv) :: !pairs
         | _ -> ());
       if Nil? !pairs then l
       else
         let rn (v:string) : ML string =
           match List.tryFind (fun (a, _) -> a = v) !pairs with
           | Some (_, nv) -> nv
           | None -> v in
         { l with
           dl_binders = l.dl_binders |> List.map
             (fun (b:binder) -> { b with b_name = rn b.b_name });
           dl_body = sub sm l.dl_body })
  | _ -> l

let eta_rename_decls (prog:program) : ML program =
  let anon (p:program) : ML int =
    List.fold_left (fun n d ->
      match d with
      | DLet l -> List.fold_left
                    (fun n (b:binder) -> if base_name b.b_name = "eta"
                                         then n + 1 else n) n l.dl_binders
      | _ -> n) 0 p in
  let rec go (fuel:int) (p:program) : ML program =
    let bnames = decl_binder_names (with_imports p) in
    let p' = p |> List.map (fun d ->
      match d with
      | DLet l -> DLet (eta_rename_decl bnames l)
      | d -> d) in
    if fuel <= 0 || anon p' = anon p then p' else go (fuel - 1) p' in
  go (List.length prog) prog

(* Section 30.16a (#4932).  A [Root]'s binders are its interface on a backend
   whose functions have a fixed arity.  [--custard_entry] and
   [--custard_entry_module] make a definition a root because something outside
   the extracted program calls it, and that caller was written against the
   F* signature: [eta_d g u] with two arguments.  Eta-reducing
   [let eta_d g u = g u] to [let eta_d g = g] is sound as a function, but in C
   it changes the prototype to one that takes [g] and returns it, and nothing
   puts [u] back: [eta_expand_decl] reads the demand of a body headed by a
   parameter off the program's own call sites (section 30.16), and a root has
   none.  The caller links, gets a pointer for an integer, and [g] is never
   called.

   So a root keeps its binders on C, Cherry, KrmlC and KrmlRust.  OCaml and
   F# are left as they were: their functions are curried, a caller applying
   [eta_d g u] is served by [eta_d g] returning [g], and their output -- the
   compiler's own extraction among it -- does not change.  Only the reduction
   is skipped; a root whose body is an under-applied call is still expanded
   by [eta_expand_decl] as before. *)
let fixed_arity_backend () : ML bool =
  Options.codegen_c () || List.mem (Options.codegen_name ()) ["KrmlC"; "KrmlRust"]

let eta_reduce_decls (prog:program) : ML program =
  let keep_binders (l:dlet) : ML bool =
    fixed_arity_backend () && List.existsb Root? l.dl_flags in
  prog |> List.map (fun d ->
    match d with
    | DLet l when keep_binders l -> d
    | DLet l ->
      let bs, body, ret, ef = eta_reduce l.dl_binders l.dl_body l.dl_ret l.dl_eff in
      DLet { l with dl_binders = bs; dl_body = body; dl_ret = ret; dl_eff = ef }
    | d -> d)

(* -------------------------------------------------------------------- *)
(* The call graph                                                       *)
(* -------------------------------------------------------------------- *)

(* What a declaration refers to.  Read by {!dce}, by {!record_parents} in the
   C backend, by {!propagate_prologues} -- and, since section 72.4, by
   {!inline_decls}, which is why these sit above it rather than in the
   dead-code section they were written for. *)

let rec cty_deps (c:cty) : ML (list string) =
  match c with
  | TApp (n, args) -> string_of_name n :: List.collect cty_deps args
  | TArrow (a, _, b) -> cty_deps a @ cty_deps b
  | TTuple cs -> List.collect cty_deps cs
  | TBuf c | TRef (_, c) | TInline c -> cty_deps c
  | _ -> []

let rec pat_deps (p:pat) : ML (list string) =
  match p with
  | PCtor (n, ps) -> string_of_name n :: List.collect pat_deps ps
  | PRecord (n, fs) -> string_of_name n :: List.collect (fun (_, q) -> pat_deps q) fs
  | PTuple ps
  | POr ps -> List.collect pat_deps ps
  | _ -> []

let rec expr_deps (x:expr) : ML (list string) =
  let ds = cty_deps x.ty in
  let sub (es:list expr) : ML (list string) = List.collect expr_deps es in
  ds @ (match x.e with
        | EQual (n, tys) -> string_of_name n :: List.collect cty_deps tys
        | ECtor (n, es) -> string_of_name n :: sub es
        | ERaise e1 -> expr_deps e1
        | ERecord (n, fs) -> string_of_name n :: sub (List.map snd fs)
        | EDiscrim (e, n) -> string_of_name n :: expr_deps e
        | EProj (e, n, _) -> string_of_name n :: expr_deps e
        | ELet (_, t, e1, e2) -> cty_deps t @ sub [e1; e2]
        | EFun (bs, b) -> List.collect (fun (b:binder) -> cty_deps b.b_ty) bs @ expr_deps b
        | ECast (e, t) | ECoerce (e, t) -> cty_deps t @ expr_deps e
        (* The cases above are the ones that mention a type or a name of
           their own; a branch's pattern is one such, which is why both
           matching forms are here and not below. *)
        | EMatch (sc, brs) | ETry (sc, brs) ->
          expr_deps sc @ (brs |> List.collect (fun (p, g, b) ->
            pat_deps p @ (match g with Some g -> expr_deps g | None -> []) @ expr_deps b))
        | _ -> sub (children x))

(* Section 133.  A functor instance's member depends on the instance, which
   is what keeps the instance alive and emits it before any use. *)
let decl_deps_body (d:decl) : ML (list string) =
  match d with
  | DLet l ->
    List.collect (fun (b:binder) -> cty_deps b.b_ty) l.dl_binders
    @ cty_deps l.dl_ret @ expr_deps l.dl_body
  | DType t ->
    (match t.dt_body with
     | TAbbrev c -> cty_deps c
     | TRecord fs -> List.collect (fun (_, c) -> cty_deps c) fs
     | TVariant cs -> cs |> List.collect (fun (_, fs) ->
                        List.collect (fun (_, c) -> cty_deps c) fs)
     | TAbstract -> [])
  | DExternal x -> cty_deps x.dx_ty
  | DExn e -> List.collect cty_deps e.de_args
  | DModule m ->
    List.collect (fun (_, c) -> cty_deps c) m.dm_types
    @ List.map (fun (_, n) -> string_of_name n) m.dm_values

let decl_deps (d:decl) : ML (list string) =
  (match member_of (decl_flags d) with
   | Some (m, _) -> [string_of_name m]
   | None -> []) @ decl_deps_body d

(* Section 72.4.  [tbl] is filled in *dependency* order rather than in program
   order, and before any use is rewritten.

   This used to be one forward sweep: a declaration was inlined against the
   entries built so far and then added to them, so a use that came before its
   definition was left standing and the callee kept alive.  The comment on
   [used] called that a mutual-recursion case.  It is not: a rule's lifted
   functions go in *front* of the program ({!Extract.run}, section 36.3),
   because they are the translation of no F* definition and so are in no
   request's order.  Every [Inline] declaration a lifted kernel calls was
   therefore missed --- and Kuiper's kernels call generated *projectors*,
   which are [Inline] precisely so that no synthesized function survives.
   In CUDA that is not a quality question: the surviving projector is a
   [__host__] function called from [__global__], which nvcc refuses (section
   72.4).

   Depth-first over {!decl_deps}, entered in program order so the result does
   not depend on hash order, with [visiting] breaking cycles exactly where the
   old sweep did --- the first member of a cycle inlines nothing of the rest,
   and they stay. *)
(* Section 105.1.  A function whose body is one of its own parameters is
   worth inlining whether or not anyone asked, and it is the only shape of
   which that can be said unconditionally.  Inlining ordinarily trades size
   for speed and the flag is where the programmer settles that trade; here
   there is nothing to trade, because the body is a single use of a single
   variable, so the argument is substituted for it and no work is duplicated
   and none is moved.  The call goes and nothing takes its place.

   *One* binder, and not merely a body that is one of several.  [fun a b ->
   a] is safe to inline for the same reason and is not the same claim: it
   also **deletes** the argument in [b]'s position, which is a question about
   whether evaluating that argument is observable and is answered elsewhere
   (section 99).  With one binder the call site is replaced by its own
   argument and there is nothing left to decide, which is what makes this the
   one shape that needs no flag.  It is also the shape section 104 leaves:
   [{c with f = e}] has one non-ghost parameter once [f] is ghost.

   It is section 104 that makes this worth having.  That rewrite turns a
   record update whose field was ghost into the identity, but the five it
   found in EverParse are plain [let]s and so stay functions, and their
   caller -- a seven-branch dispatcher rebuilding each constructor around a
   *call* -- cannot be recognized as the identity while the calls are there.
   One rewrite produced the shape the other needs.

   The declaration itself is left alone; [dce] removes it if the last call
   site was the only thing keeping it.  An exported one therefore keeps its
   definition and loses only its internal call sites, which is right: what
   is outside the program has nothing to inline into.

   A definition that returns a *function* is excluded, and the reason is
   [EtaVar].  [consume i u = i u] applies a parameter, so [eta_reduce]
   shortens it to [consume i = i], which has this shape and is not this
   thing: it is a definition in the middle of section 25's eta pair, whose
   arity [eta_expand_decl] is about to restore.  Inlining it would settle
   that question by removing the definition, and the test exists because
   getting the arity wrong there was Error 368.  So the test is on the
   return type, which says the same thing without depending on when it is
   asked -- an identity on a function type is excluded too, which costs
   nothing and needs no argument about pass order. *)
let is_identity (dl:dlet) : ML bool =
  arrow_arity dl.dl_ret = 0 &&
  (match dl.dl_binders, dl.dl_body.e with
   | [b], EVar v -> b.b_name = v
   | _ -> false)

(* Under Cherry, a definition whose body reads a field (or a chain of fields)
   of its one parameter, [let sigtab env = env.sigtab], is inlined as well.
   The call costs more than the read: the result is returned owned, so a
   multi-reference record is inc'd field by field in the callee and dec'd
   again in the caller, where the inlined read of a borrowed value costs
   nothing.  The projection only exists once [depat] has run, so it is the
   second [inline_decls] that finds these. *)
let is_projector (dl:dlet) : ML bool =
  let rec proj_of (v:string) (e:expr) : ML bool =
    match e.e with
    | EVar w -> w = v
    | EProj (e, _, _) -> proj_of v e
    | _ -> false in
  Options.custard_cherry () &&
  arrow_arity dl.dl_ret = 0 &&
  not (dl.dl_flags |> List.existsb Rec?) &&
  (match dl.dl_binders, dl.dl_body.e with
   | [b], EProj (e, _, _) -> proj_of b.b_name e
   | _ -> false)

(* Under Cherry, a forwarding wrapper is inlined as well: a definition whose
   body is a single call to a named function or a single primitive operation,
   every argument of which is a constant or one of the parameters, each
   parameter used exactly once, [let ( < ) a b = I64.lt a b] or [let compare
   a b = cherry_str_compare a b].  Casts, which cost nothing, may surround
   the call and its arguments.  As with the identity there is nothing to
   trade: the call site becomes the inner call, no work is duplicated, and
   every argument is still evaluated once, in order, by [inline_call].  It
   matters because the C is compiled a module at a time, so a wrapper defined
   in another module is a real call that the C compiler cannot see through,
   and a chain of them is several. *)
let is_wrapper (dl:dlet) : ML bool =
  let is_param (v:string) : ML bool = dl.dl_binders |> List.existsb (fun (b:binder) -> b.b_name = v) in
  let rec arg (a:expr) : ML bool =
    match a.e with
    | EConst _ -> true
    | EVar v -> is_param v
    | ECast (a, _) | ECoerce (a, _) -> arg a
    | _ -> false in
  let rec fwd (e:expr) : ML bool =
    match e.e with
    | EApp ({e = EQual (n, _)}, args) ->
      string_of_name n <> string_of_name dl.dl_name && List.for_all arg args
    | EOp (_, args) -> List.for_all arg args
    | ECast (e, _) | ECoerce (e, _) -> fwd e
    | _ -> false in
  Options.custard_cherry () &&
  arrow_arity dl.dl_ret = 0 &&
  not (dl.dl_flags |> List.existsb Rec?) &&
  (* A top-level value, [let tbl = HashTable.create 50], is evaluated once;
     inlined, it would be evaluated at every use. *)
  Cons? dl.dl_binders &&
  fwd dl.dl_body &&
  dl.dl_binders |> List.for_all (fun (b:binder) -> occurrences b.b_name dl.dl_body = 1)

let inlined_unasked (dl:dlet) : ML bool = is_identity dl || is_projector dl || is_wrapper dl

let inline_decls (prog:program) : ML program =
  let tbl : HashTable.t string (list string & list binder & expr) = HashTable.create 50 in
  let used : HashTable.t string bool = HashTable.create 50 in
  let inl : HashTable.t string dlet = HashTable.create 50 in
  prog |> List.iter (fun d ->
    match d with
    | DLet dl when dl.dl_flags |> List.existsb Inline? || inlined_unasked dl ->
      HashTable.add inl (string_of_name dl.dl_name) dl
    | _ -> ());
  let visiting : HashTable.t string bool = HashTable.create 50 in
  let bodies : HashTable.t string expr = HashTable.create 50 in
  let rec fill (n:string) : ML unit =
    if None? (HashTable.try_find visiting n) then begin
      HashTable.add visiting n true;
      match HashTable.try_find inl n with
      | Some dl ->
        decl_deps (DLet dl) |> List.iter fill;
        let body = inline_expr tbl used dl.dl_body in
        HashTable.add bodies n body;
        HashTable.add tbl n (dl.dl_typars, dl.dl_binders, body)
      | None -> ()
    end in
  prog |> List.iter (fun d ->
    match d with
    | DLet dl when dl.dl_flags |> List.existsb Inline? || inlined_unasked dl ->
      fill (string_of_name dl.dl_name)
    | _ -> ());
  let prog = prog |> List.map (fun d ->
    match d with
    | DLet dl ->
      (* An [Inline] declaration's body was already rewritten by [fill], and
         rewriting it again would re-enter [used] for the calls that stayed. *)
      (match HashTable.try_find bodies (string_of_name dl.dl_name) with
       | Some body -> DLet { dl with dl_body = body }
       | None -> DLet { dl with dl_body = inline_expr tbl used dl.dl_body })
    | d -> d) in
  prog |> List.filter (fun d ->
    match d with
    (* [Root] survives inlining.  A root was asked for by name, and what asks
       for it is outside the extracted program -- hand-written OCaml calling
       the compiler, which has nothing to inline into (section 12.13).  Every
       *use* inside the program is still substituted; only the declaration
       stays. *)
    | DLet dl -> not (dl.dl_flags |> List.existsb Inline?)
              || dl.dl_flags |> List.existsb Root?
              || Some? (HashTable.try_find used (string_of_name dl.dl_name))
    | _ -> true)

(* -------------------------------------------------------------------- *)
(* Dead-declaration elimination                                         *)
(* -------------------------------------------------------------------- *)

(* Extraction requests a definition as soon as it meets one, including from
   positions that the layout analysis later erases -- the ghost model of a data
   structure, say.  What is left behind is a specification-only declaration
   that nothing reachable calls: harmless in OCaml, but karamel rejects it
   ("not Low*", because specifications use mathematical integers), so it has to
   go.  Reachability is computed after inlining, when the call graph is final. *)

(* A constructor or field name refers to its declaration, not to itself. *)
let ctor_owners (prog:program) : ML (HashTable.t string string) =
  let m : HashTable.t string string = HashTable.create 50 in
  prog |> List.iter (fun d ->
    match d with
    | DType t ->
      let owner = string_of_name t.dt_name in
      (match t.dt_body with
       | TVariant cs -> cs |> List.iter (fun (cn, _) -> HashTable.add m (string_of_name cn) owner)
       | _ -> ())
    | _ -> ());
  m

(* Section 110.  The name of a collapsed type, when the live program has a
   use for it.

   Section 108 rooted it outright, on the argument that a collapsed type's
   payload is representable because the collapse had just computed it.  That
   is wrong, and COSE is the counterexample: the collapse computes a
   *layout*, [check_finite] decides *representability*, and they are not the
   same predicate.  [COSE.Format.spect_tstr] is a proof-level type spliced in
   by the CDDL bundle machinery; it collapses to [seq uint8], which has a
   layout and is a refinement of [Prims.list], which has no C representation
   at all.  Emitting a by-value [typedef] for it asks the finiteness question
   for the first time, and the answer is no --- so a module that had
   extracted for six rounds stopped, and stopped because of a name nothing in
   its output had ever mentioned.  That is exactly the failure section 108
   predicted for the *broad* reading of the rule, arriving in the narrow one.

   The repair is not a finiteness test bolted on beside the rooting; that
   would mirror one backend's predicate in a pass that has no business
   knowing it, and would answer only the one rejection out of several.  It is
   to ask what the name is *for*.  An abbreviation for a type the emitted
   program does not use has no consumer: there is no signature it helps
   anybody read.  And the converse is the safety argument section 108 was
   reaching for and did not have: if every type the payload names is already
   live, then the payload is already emitted, so the [typedef] introduces no
   type and can be rejected for nothing a live declaration is not rejected
   for first.

   The two cases separate cleanly on that test.  [cbor_det_array] collapses
   to [cbor_raw], which the published functions traffic in, so the name is
   revived; [spect_tstr] collapses to a sequence nothing live has, so it is
   not.  A payload of no type at all --- [uint64_t], the reported shape ---
   passes vacuously, as it should: a machine integer is representable
   everywhere.

   Only a type declared in an *entry module* is eligible, which is where a
   library's interface is named; [Private] is honoured; a type already live
   is left alone, [--custard_entry] on a type being a root in the full sense.
   To a fixpoint, since one revived abbreviation may be what makes another
   one's payload live. *)
let entry_module (n:name) : ML bool =
  let m = String.concat "." n.ns in
  Options.custard_entry_modules () |> List.existsb (fun e -> e = m)

(* A payload naming no type is safe only if it needs none.  [TAny] and [TExn]
   name nothing and are representable nowhere, so they are asked for by name. *)
let rec spellable (c:cty) : ML bool =
  match c with
  | TAny | TExn -> false
  | TApp (_, args) | TTuple args -> args |> List.for_all spellable
  | TArrow (a, _, b) -> spellable a && spellable b
  | TBuf c | TRef (_, c) | TInline c -> spellable c
  | _ -> true

let revive_abbrevs (prog:program) (live : HashTable.t string bool) : ML unit =
  let cands = prog |> List.collect (fun d ->
    match d with
    | DType dt ->
      (match dt.dt_body with
       | TAbbrev c
         when entry_module dt.dt_name &&
              not (has_flag dt.dt_flags Private) &&
              spellable c &&
              None? (HashTable.try_find live (string_of_name dt.dt_name)) ->
         [(string_of_name dt.dt_name, cty_deps c)]
       | _ -> [])
    | _ -> []) in
  let rec go (fuel:int) : ML unit =
    if fuel <= 0 then () else
    let added = cands |> List.existsb (fun (n, deps) ->
      if None? (HashTable.try_find live n) &&
         deps |> List.for_all (fun d -> Some? (HashTable.try_find live d))
      then (HashTable.add live n true; true)
      else false) in
    if added then go (fuel - 1) in
  go (List.length cands + 1)

let dce (prog:program) : ML program =
  let own = ctor_owners prog in
  let resolve (n:string) : ML string =
    match HashTable.try_find own n with Some o -> o | None -> n in
  let defs : HashTable.t string decl = HashTable.create 50 in
  prog |> List.iter (fun d -> HashTable.add defs (string_of_name (name_of_decl d)) d);
  let live : HashTable.t string bool = HashTable.create 50 in
  let rec visit (n:string) : ML unit =
    let n = resolve n in
    if None? (HashTable.try_find live n) then begin
      HashTable.add live n true;
      match HashTable.try_find defs n with
      | Some d -> decl_deps d |> List.iter visit
      | None -> ()
    end in
  prog |> List.iter (fun d ->
    if decl_flags d |> List.existsb (fun f -> Root? f || Entrypoint? f)
    then visit (string_of_name (name_of_decl d)));
  revive_abbrevs prog live;
  prog |> List.filter (fun d ->
    Some? (HashTable.try_find live (string_of_name (name_of_decl d))))

(* Section 51.3.  A prologue that follows the call graph.

   [Prologue] decorates one declaration.  CUDA needs more than that: a
   [__global__] function may only call [__device__] functions, so a plugin
   that lifts a kernel marks the kernel and every ordinary C function the
   kernel's body calls is still implicitly [__host__], which [nvcc] refuses.
   The set that needs marking is the transitive callees of a term the plugin
   has just built, which the plugin cannot enumerate and Custard can.

   Section 51.5.  The callees are *cloned* rather than marked in place.

   Marking in place was designed for CUDA, where adding [__device__] to a
   function only narrows who may call it, and a second string,
   [__device__ __host__], covered a helper the rest of the program called
   too.  The same attribute then came to carry CPU [target(...)] attributes
   on code calling intrinsics, and there marking in place is wrong twice
   over.  A [target("avx2")] on a helper some caller reaches *without* a
   runtime CPU check lets the compiler use AVX2 in code that runs on any
   machine; and with several targets in one program a shared helper can carry
   only one of them, so it was given the first seed's string whatever
   reached it (FStarLang/FStar#4711) -- an illegal instruction waiting to
   happen, and an inlining barrier between functions whose targets disagree.

   So, as CUDA's own [__device__] model has it: every function in the
   closure of a seed is copied once per distinct prologue, the copy carries
   the prologue and a name disambiguated by it, and the seed's body and the
   copies' bodies call the copies.  The originals are untouched, keep serving
   every other caller, and are left for [dce] when nothing else calls them.

   What is copied: a function -- a [DLet] with binders -- that this program
   defines.  Not a type or an external, which have no body to compile for a
   target; not an imported, realized or modelled declaration, whose code
   comes from somewhere else; not a
   macro, which has no storage and no attribute; and not a declaration that
   carries a [Prologue] or a [ClosurePrologue] of its own, which is another
   entry with its own regime -- the walk stops there, and overwriting a
   plugin's explicit choice with an inferred one is the wrong way round.

   A global -- a [DLet] with no binders -- is neither copied nor marked.
   A copy of a variable is a second variable, which changes the meaning of a
   program that writes to it; and a prologue on one is wrong for CPU targets,
   where gcc ignores [target(...)] on a variable with a warning.  Section
   53.2 used to mark one, and refused one host code also read (error 383),
   which a constant table shared by a scalar and a vector path always is.
   CUDA does need [__device__] or [__constant__] on a table device code
   reads, but leaving it off fails loudly -- nvcc reports the identifier as
   undefined in device code -- and the fix is an explicit [CPrologue] on the
   variable.

   Section 51.6.  A seed may also carry a [ClosureGuard g], a preprocessor
   condition: a [target("avx2")] function does not even compile on an ARM
   compiler.  The seed and its copies are given [Guard g], which the C
   printer turns into [#if g ... #endif], and copies are made per (prologue,
   guard) pair, since a copy one guard leaves out cannot serve a seed under
   another.  The originals stay unguarded: they are portable code. *)

(* The part of a prologue that says what it is for, as an identifier:
   [__attribute__((target("avx2")))] becomes [avx2] and [__device__] becomes
   [device].  Only for a reader; uniqueness is {!propagate_prologues}'s job. *)
let prologue_suffix (s:string) : ML string =
  let ok (c:FStarC.BaseTypes.char) : ML bool =
    let i = FStarC.Util.int_of_char c in
    (i >= 97 && i <= 122) || (i >= 65 && i <= 90) || (i >= 48 && i <= 57) in
  let words, cur =
    String.list_of_string s |> List.fold_left (fun (ws, cur) c ->
      if ok c then (ws, c :: cur)
      else if Nil? cur then (ws, cur)
      else (String.string_of_list (List.rev cur) :: ws, [])) ([], []) in
  let words = if Nil? cur then words
              else String.string_of_list (List.rev cur) :: words in
  let words = List.rev words |> List.filter (fun w ->
                not (List.mem w ["attribute"; "target"])) in
  match words with
  | [] -> "clone"
  | _ -> String.concat "_" words

let propagate_prologues (prog:program) : ML program =
  let defs : HashTable.t string decl = HashTable.create 50 in
  prog |> List.iter (fun d -> HashTable.add defs (string_of_name (name_of_decl d)) d);
  let is_entry (d:decl) : ML bool =
    decl_flags d |> List.existsb (fun f ->
      Prologue? f || ClosurePrologue? f || ClosureGuard? f) in
  let first (l:dlet) (pick:flag -> option string) : ML (option string) =
    match l.dl_flags |> List.collect (fun f ->
            match pick f with Some s -> [s] | None -> []) with
    | s :: _ -> Some s
    | [] -> None in
  let seed_guard (d:decl) : ML (option string) =
    match d with
    | DLet l -> first l (fun f -> match f with ClosureGuard s -> Some s | _ -> None)
    | _ -> None in
  (* A copy is made per (prologue, guard): the key, and what it decorates. *)
  let seed_prologue (d:decl) : ML (option (string & list flag)) =
    match d with
    | DLet l ->
      (match first l (fun f -> match f with ClosurePrologue s -> Some s | _ -> None) with
       | Some p ->
         (match seed_guard d with
          | Some g -> Some (p ^ "\u0001" ^ g, [Prologue p; Guard g])
          | None -> Some (p, [Prologue p]))
       | None -> None)
    | _ -> None in
  (* The seed's own guard, before anything else, so that the early exit
     below cannot skip it. *)
  let prog = prog |> List.map (fun d ->
    match d, seed_guard d with
    | DLet l, Some g -> DLet { l with dl_flags = Guard g :: l.dl_flags }
    | d, _ -> d) in
  let copyable (d:decl) : ML bool =
    match d with
    | DLet l -> Cons? l.dl_binders && not (is_entry d) && None? (imported_unit d) &&
                not (l.dl_flags |> List.existsb (fun f ->
                       CMacro? f || Realized? f || Modelled? f))
    | _ -> false in
  if not (prog |> List.existsb (fun d -> Some? (seed_prologue d))) then prog else begin
    (* One suffix per distinct prologue, and one name per copy, neither of
       which may collide with anything else in the program. *)
    let suffixes : HashTable.t string string = HashTable.create 8 in
    let suffix_taken : HashTable.t string bool = HashTable.create 8 in
    let suffix_of (p:string) (deco:list flag) : ML string =
      match HashTable.try_find suffixes p with
      | Some s -> s
      | None ->
        let base = match deco with
                   | Prologue q :: _ -> prologue_suffix q
                   | _ -> prologue_suffix p in
        let rec pick (i:int) : ML string =
          let s = if i = 0 then base else base ^ show i in
          if Some? (HashTable.try_find suffix_taken s) then pick (i + 1) else s in
        let s = pick 0 in
        HashTable.add suffix_taken s true;
        HashTable.add suffixes p s;
        s in
    let names_taken : HashTable.t string bool = HashTable.create 50 in
    prog |> List.iter (fun d ->
      HashTable.add names_taken (string_of_name (name_of_decl d)) true);
    let fresh_name (n:name) (sfx:string) : ML name =
      let base = match n.spec with Some s -> s ^ "_" ^ sfx | None -> sfx in
      let rec pick (i:int) : ML name =
        let m = { n with spec = Some (if i = 0 then base else base ^ show i) } in
        if Some? (HashTable.try_find names_taken (string_of_name m))
        then pick (i + 1)
        else (HashTable.add names_taken (string_of_name m) true; m) in
      pick 0 in
    (* (prologue, original) -> the copy's name; and the copies, by original. *)
    let copies : HashTable.t string name = HashTable.create 50 in
    let made : HashTable.t string (list decl) = HashTable.create 50 in
    let rec copy_of (p:string) (deco:list flag) (n:string) : ML (option name) =
      let key = p ^ "\u0000" ^ n in
      match HashTable.try_find copies key with
      | Some m -> Some m
      | None ->
        match HashTable.try_find defs n with
        | Some (DLet l) when copyable (DLet l) ->
          let m = fresh_name l.dl_name (suffix_of p deco) in
          (* Before the body, so that recursion finds it. *)
          HashTable.add copies key m;
          let body = redirect p deco l.dl_body in
          let flags = l.dl_flags |> List.filter (fun f ->
                        not (Root? f || Entrypoint? f || Private? f || Rec? f)) in
          let c = DLet { l with dl_name = m; dl_body = body;
                                dl_flags = deco @ (Private :: flags) } in
          let prev = match HashTable.try_find made n with Some cs -> cs | None -> [] in
          HashTable.add made n (prev @ [c]);
          Some m
        | _ -> None
    and redirect (p:string) (deco:list flag) (x:expr) : ML expr =
      match x.e with
      | EQual (n, tys) ->
        (match copy_of p deco (string_of_name n) with
         | Some m -> { x with e = EQual (m, tys) }
         | None -> x)
      | _ -> map_children (redirect p deco) x in
    let prog = prog |> List.map (fun d ->
      match d, seed_prologue d with
      | DLet l, Some (p, deco) -> DLet { l with dl_body = redirect p deco l.dl_body }
      | d, _ -> d) in
    prog |> List.collect (fun d ->
      d :: (match HashTable.try_find made (string_of_name (name_of_decl d)) with
            | Some cs -> cs
            | None -> []))
  end

(* Section 36.1.  A reference to a declaration that is not in the program.

   Kuiper's reporter wrote a launcher rule that synthesizes a call to a
   runtime entry point, which is what a launcher rule is for: nothing in the
   *source* calls it, so nothing makes it reachable, so {!dce} deleted it.
   The output was emitted with no error and no warning and did not compile --
   and worse than not compiling, the name in it was the mangled one, because
   the declaration was never processed and its [@@custard_extern] target was
   never read.  A plugin author's reward for a typo in a [name] was invalid C
   with no diagnostic.

   Section 36.2's [register_root] is the mechanism that stops it happening.
   This is the check that stops it being silent, and it is the more valuable
   of the two: it catches every reference to a name that is not there,
   whatever put it there, and a rule is not the only thing that can.

   Values only, and value references only.  A missing *type* is already
   rejected by the backends with a message about the type, and a constructor
   or a field resolves to the type that owns it, which is a different
   question from whether a symbol exists to link against.

   Whole programs only.  Under [--custard_unit] and [--custard_link] a unit is
   compiled against the *signatures* of the units below it, so a reference
   that leaves this unit is not in this program by design and the C compiler
   and linker are what resolve it.  The check is exactly the whole-program
   assumption written down, so it holds where that assumption does. *)
let check_resolved (prog:program) : ML program =
  if Some? (Options.custard_unit ()) || Cons? (Options.custard_links ()) then prog else
  let defs : HashTable.t string bool = HashTable.create 50 in
  prog |> List.iter (fun d ->
    HashTable.add defs (string_of_name (name_of_decl d)) true);
  let rec quals (x:expr) : ML (list name) =
    let sub (es:list expr) : ML (list name) = List.collect quals es in
    match x.e with
    | EQual (n, _) -> [n]
    | _ -> sub (children x) in
  prog |> List.iter (fun d ->
    match d with
    | DLet l ->
      quals l.dl_body |> List.iter (fun n ->
        if None? (HashTable.try_find defs (string_of_name n)) then
          E.raise_error0 E.Error_CustardDanglingReference [
            text ("Custard: " ^ string_of_name l.dl_name ^ " refers to " ^
                  string_of_name n ^ ", which is not in the program.");
            text "Nothing declares it, so the generated code would not compile, and if it is an external its target name and header were never read either.";
            text "A rule that synthesizes a call to a runtime entry point has to keep it alive: register it with FStarC.Custard.Builtins.register_root, next to the rule itself (section 36.2).  Otherwise this is a misspelled name." ])
    | _ -> ());
  prog

(* Section 6, pass 7: strongly connected components.

   The extraction loop appends a declaration once it has finished translating
   it, so everything a definition mentions is already in the list by the time
   the definition itself is -- a topological order, but only while the
   dependency graph is acyclic.  Recursion is exactly the case where no such
   order exists, and both of the target languages want the members of a cycle
   written as a single [let rec ... and ...] or [type ... and ...] group.  So
   we recover the cycles here, with Tarjan's algorithm, and reorder the program
   so that the members of a group are adjacent.

   This also makes the [Rec] flag mean what its comment in {!Syntax} says --
   "the SCC this declaration belongs to" -- rather than what the source said.
   [extract_lid] can only set it from F*'s [is_rec], which specialization and
   the passes above invalidate in both directions: unrolling a recursive
   definition against a [Mono] argument leaves a non-recursive body, and
   inlining can introduce a call that closes a cycle. *)
let scc (prog:program) : ML program =
  let own = ctor_owners prog in
  let key (d:decl) : ML string = string_of_name (name_of_decl d) in
  let defs : HashTable.t string decl = HashTable.create 50 in
  prog |> List.iter (fun d -> HashTable.add defs (key d) d);
  (* Original position, so that a component's members and the components
     themselves come out in an order a reader can predict. *)
  let pos : HashTable.t string int = HashTable.create 50 in
  let _ = prog |> List.fold_left (fun i d -> HashTable.add pos (key d) i; i + 1) 0 in
  let at (n:string) : ML int =
    match HashTable.try_find pos n with Some i -> i | None -> 0 in
  let succs (n:string) : ML (list string) =
    match HashTable.try_find defs n with
    | None -> []
    | Some d ->
      decl_deps d
      |> List.map (fun m -> match HashTable.try_find own m with Some o -> o | None -> m)
      |> List.filter (fun m -> Some? (HashTable.try_find defs m)) in

  let index : HashTable.t string int = HashTable.create 50 in
  let low : HashTable.t string int = HashTable.create 50 in
  let onstack : HashTable.t string bool = HashTable.create 50 in
  let stack : ref (list string) = mk_ref [] in
  let counter : ref int = mk_ref 0 in
  (* Accumulated in reverse: Tarjan closes a component only once every
     component it depends on is closed, so prepending and reversing at the end
     puts dependencies first. *)
  let comps : ref (list (list string)) = mk_ref [] in
  let get (m:HashTable.t string int) (n:string) : ML int =
    match HashTable.try_find m n with Some i -> i | None -> 0 in
  let rec strong (v:string) : ML unit =
    let i = !counter in
    counter := i + 1;
    HashTable.add index v i;
    HashTable.add low v i;
    stack := v :: !stack;
    HashTable.add onstack v true;
    succs v |> List.iter (fun w ->
      match HashTable.try_find index w with
      | None ->
        strong w;
        HashTable.add low v (imin (get low v) (get low w))
      | Some iw ->
        if HashTable.try_find onstack w = Some true
        then HashTable.add low v (imin (get low v) iw));
    if get low v = get index v then begin
      let rec pop (acc:list string) (st:list string) : ML (list string & list string) =
        match st with
        | [] -> (acc, [])
        | w :: rest ->
          HashTable.add onstack w false;
          if w = v then (w :: acc, rest) else pop (w :: acc) rest in
      let comp, rest = pop [] !stack in
      stack := rest;
      comps := List.sortWith (fun a b -> at a - at b) comp :: !comps
    end in
  prog |> List.iter (fun d ->
    let n = key d in
    if None? (HashTable.try_find index n) then strong n);

  (* A component is recursive if it has more than one member, or if its single
     member refers to itself. *)
  let flags (comp:list string) : ML (list flag) =
    match comp with
    | [n] when not (succs n |> List.existsb (fun m -> m = n)) -> []
    | _ -> [Rec (comp |> List.collect (fun n ->
                   match HashTable.try_find defs n with
                   | Some d -> [name_of_decl d]
                   | None -> []))] in
  let retag (fs:list flag) (d:decl) : ML decl =
    let keep gs = fs @ List.filter (fun f -> not (Rec? f)) gs in
    match d with
    | DLet l      -> DLet { l with dl_flags = keep l.dl_flags }
    | DType t     -> DType { t with dt_flags = keep t.dt_flags }
    | DExternal x -> DExternal { x with dx_flags = keep x.dx_flags }
    | DExn _      -> d
    | DModule _   -> d in
  List.rev !comps |> List.collect (fun comp ->
    let fs = flags comp in
    comp |> List.collect (fun n ->
      match HashTable.try_find defs n with
      | Some d -> [retag fs d]
      | None -> []))

(* -------------------------------------------------------------------- *)
(* Unreachable branches                                                 *)
(* -------------------------------------------------------------------- *)

(* [EUnreachable] says control does not reach here, and it means it: the only
   rules that introduce one are Pulse's [unreachable] (section 8.3) and
   [FStar.Pervasives.false_elim], whose preconditions F* has already proved
   false.  A branch whose body is nothing but one therefore contributes
   nothing to the value of the match, and testing for it is wasted work at run
   time and noise in the output.

   [EAbort] is deliberately not treated this way.  It is what [Prims.admit]
   and [Prims.magic] compile to, and those are placeholders, not proofs:
   pruning the branch would make [if b then 1ul else admit ()] return [1ul]
   unconditionally instead of aborting when [b] is false (FStarLang/FStar#4661).

   This was a C-backend peephole first, where dropping the branch also lets the
   one before it become unconditional.  But the reasoning has nothing to do
   with C: the branch is dead in every target, and OCaml's non-exhaustive-match
   warning is off in the generated file's header (and in the flags [--ocamlopt]
   passes) precisely because Custard relies on F*'s exhaustiveness check
   rather than on OCaml's. *)

let take (x:expr) (c:expr) (r:expr) : ML expr =
  (* [x] supplies the type and effect: both are over-approximations of [r]'s,
   which is the safe direction -- an effect that is too high only stops a
   later pass from moving something. *)
  (* Section 99.  [c] is discarded, not moved, so a read in it can go. *)
  if is_droppable c then { x with e = r.e } else { x with e = ESeq (c, r) }

let rec prune (x:expr) : ML expr =
  let g = prune in
  match x.e with
  | EMatch (s, brs) ->
    let s = g s in
    let brs = brs |> List.map prune_branch in
    let live = brs |> List.filter (fun (_, _, b) -> not (EUnreachable? b.e)) in
    (* A match all of whose branches are unreachable cannot be entered at
       all, so there is nothing to choose between them: it is just the first
       of them, with the scrutinee kept only if evaluating it is observable. *)
    (match live, brs with
     (* A match with no branches at all, on a value of an empty type, is the
        degenerate case: F* proved it is never entered.  Neither OCaml nor F#
        can even spell one, so it must not reach a printer. *)
     | [], [] -> take x s { x with e = EUnreachable "empty match" }
     | [], (_, _, b) :: _ -> take x s b
     (* One live branch is the same situation one step on: the match was
        exhaustive before pruning, so if every other arm is unreachable this
        one is taken unconditionally, and testing the scrutinee against its
        pattern is a test whose answer is already known.  The pattern has to
        bind nothing beyond the scrutinee itself for the body to survive
        without it; a constructor pattern that does bind is left alone, since
        [depat] turns exactly that into projections. *)
     | [(p, None, b)], _ ->
       (match p with
        | PWild | PConst _ -> take x s b
        (* The name stands for the whole scrutinee, so a binding replaces the
           match -- and when the name is unused, not even that. *)
        | PVar v -> if occurs v b then { x with e = ELet (v, s.ty, s, b) }
                    else take x s b
        | _ -> { x with e = EMatch (s, live) })
     | _ -> { x with e = EMatch (s, (if Nil? live then brs else live)) })

  | EIf (c, a, b) ->
    let c = g c in
    let a = g a in
    let b = g b in
    if EUnreachable? b.e && not (EUnreachable? a.e) then take x c a
    else if EUnreachable? a.e && not (EUnreachable? b.e) then take x c b
    else { x with e = EIf (c, a, b) }

  | _ -> map_children g x

and prune_branch (br:branch) : ML branch =
  let p, guard, b = br in
  (p, (match guard with None -> None | Some e -> Some (prune e)), prune b)

let prune_decls (prog:program) : ML program =
  prog |> List.map (fun d ->
    match d with
    | DLet dl -> DLet { dl with dl_body = prune dl.dl_body }
    | d -> d)

(* -------------------------------------------------------------------- *)
(* Record recovery                                                      *)
(* -------------------------------------------------------------------- *)

(* Extraction turns every inductive into a [TVariant], even the ones F* calls
   records, because the ML syntax it reads has already forgotten which is
   which.  A single-constructor variant is then matched to get at its fields,
   and every backend has to undo that for itself: the C one because a match on
   an irrefutable pattern is not a control-flow construct at all, the OCaml one
   because [Mkfoo (a, b, c)] is unreadable where [foo.b] was written.  Doing it
   once on the IR is both less code and better output everywhere.

   The pass has two halves.  The first rewrites a match on a single-constructor
   pattern into projections, which is what makes the second possible: once no
   [PCtor] of a type survives, the type can become a [TRecord], which every
   backend already prints natively. *)

noeq
type ctor_info = {
  ci_owner:  name;               (* the type this constructor belongs to *)
  ci_count:  int;                (* how many constructors that type has *)
  ci_params: list string;        (* that type's parameters, in order *)
  ci_fields: list (string & cty);
  ci_keep_ctor: bool;            (* a realized variant (section 8.2), or a tuple
                                    the backend knows by its constructor *)
  ci_exn: bool;                  (* a [DExn] constructor: its type is [exn] *)
}

let ctor_infos (prog:program) : ML (HashTable.t string ctor_info) =
  let m : HashTable.t string ctor_info = HashTable.create 50 in
  prog |> List.iter (fun d ->
    match d with
    | DType ({ dt_name = tn; dt_params = ps; dt_body = TVariant cs; dt_flags = fl }) ->
      let n = List.length cs in
      cs |> List.iter (fun (cn, fs) ->
        (* [TInline] is [inline_fields]'s business; the types this table hands
           out end up on [EProj] nodes, where the marker has no meaning. *)
        let fs = fs |> List.map (fun (f, c) -> (f, (match c with TInline c -> c | c -> c))) in
        HashTable.add m (string_of_name cn)
          { ci_owner = tn; ci_count = n; ci_params = ps; ci_fields = fs;
            ci_keep_ctor = (has_flag fl Realized && not (has_flag fl SourceRecord)) ||
                           Builtins.keeps_tuple_ctor tn;
            ci_exn = false })
    (* A record is keyed on its type, which is what [ERecord], [EProj] and
       [PRecord] all name.  It has one "constructor" by construction. *)
    | DType ({ dt_name = tn; dt_params = ps; dt_body = TRecord fs; dt_flags = fl }) ->
      let fs = fs |> List.map (fun (f, c) -> (f, (match c with TInline c -> c | c -> c))) in
      HashTable.add m (string_of_name tn)
        { ci_owner = tn; ci_count = 1; ci_params = ps; ci_fields = fs;
          ci_keep_ctor = (has_flag fl Realized && not (has_flag fl SourceRecord)) ||
                           Builtins.keeps_tuple_ctor tn;
          ci_exn = false }
    (* Section 116.  An exception constructor belongs here too.  [Prims.exn]
       is extensible and so has no [DType] to walk, which is why this table
       used to have no entry for one -- and a table with no entry is not the
       same as a constructor with no fields: every traversal keyed on it, the
       [any]-splitting of section 115 among them, stopped at the pattern and
       left a nested [any] field without the coercion its use needed.  The
       payload of [E (x, 3)] is as ordinary as any other constructor's.

       [ci_count] is 2 because an exception match is refutable however many
       constructors happen to be declared: [exn] is open, so no pattern over
       it is exhaustive.  The fields are positional, as a variant's unnamed
       arguments are; [ci_params] is empty because [exn] takes none. *)
    | DExn de ->
      HashTable.add m (string_of_name de.de_name)
        { ci_owner = de.de_name; ci_count = 2; ci_params = [];
          ci_fields = de.de_args |> List.mapi (fun i c ->
                        ("_" ^ string_of_int i,
                         (match c with TInline c -> c | c -> c)));
          ci_keep_ctor = false; ci_exn = true }
    | _ -> ());
  m

let single_ctor (tbl:HashTable.t string ctor_info) (cn:name) : ML (option ctor_info) =
  match HashTable.try_find tbl (string_of_name cn) with
  | Some ci when ci.ci_count = 1 -> Some ci
  | _ -> None

(* Reading a projection out of [e] once per field is only worth it when [e] is
   free to re-evaluate; anything else keeps its [let]. *)
let rec dup_ok (e:expr) : ML bool =
  match e.e with
  | EVar _ | EConst _ | EQual _ -> true
  | EProj (a, _, _) -> dup_ok a
  | _ -> false

(* Substitution for variables that does *not* rename the binders it passes
   under.  [sub] has to rename because it copies a definition into a scope that
   may already use the same names; here the body stays where it is, and the
   expressions substituted in are projections out of variables bound outside
   it, so the names cannot collide.  Not renaming keeps the output readable. *)
let rec psub (sm:subst) (x:expr) : ML expr =
  let g = psub sm in
  match x.e with
  | EVar v -> (match HashTable.try_find sm v with Some e -> e | None -> x)
  | _ -> map_children g x

(* A binding whose pattern cannot fail: one constructor, and no nested test.
   The result names the key an [EProj] on the scrutinee has to carry -- the
   constructor for a variant, the type for a record -- and pairs each field
   with the pattern standing for it. *)
let irrefutable (tbl:HashTable.t string ctor_info) (p:pat) (body:expr)
  : ML (option (name & list ((string & cty) & pat))) =
  let plain (ps:list pat) : ML bool = ps |> List.for_all (fun p -> PVar? p || PWild? p) in
  match p with
  (* Section 8.2: a realized type's OCaml declaration is the hand-written one,
     and [FStar.Pervasives.dtuple3] is a *variant* there, so it has no field to
     project.  [records] leaves it alone for the same reason, and turning its
     [match] into an [EProj] here would name a label the realization does not
     have.  A realized type the source wrote as a record is not one of these:
     its realization is an OCaml record, [records] does convert it, and its
     labels are exactly the source's.  C has no realizations, so a one-arm
     match is always a projection there (see [projects_realized]).  On Cherry,
     projecting one component out of a borrowed tuple, as [fst] does, does
     not copy the others; but a pattern whose [body] uses several components
     stays a match, which Cherry turns into moving them out of a dying owned
     tuple (cherry.md, "Calling convention"); projections would count each of
     them instead. *)
  | PCtor (cn, ps) ->
    let binds_one =
      List.length (List.filter (fun q -> match q with PVar v -> occurs v body | _ -> false) ps) <= 1 in
    (match single_ctor tbl cn with
     | Some ci when (not ci.ci_keep_ctor || projects_realized ()
                     || (Options.codegen_c () && binds_one))
                 && List.length ps = List.length ci.ci_fields && plain ps ->
       Some (cn, List.zip ci.ci_fields ps)
     | _ -> None)
  (* A record pattern is irrefutable whatever it leaves out, and it names the
     fields it does mention, so there is no arity to check. *)
  | PRecord (tn, fs) ->
    (match HashTable.try_find tbl (string_of_name tn) with
     | Some ci when plain (fs |> List.map snd) ->
       Some (tn, fs |> List.collect (fun (f, q) ->
         match ci.ci_fields |> List.tryFind (fun (g, _) -> g = f) with
         | Some fd -> [(fd, q)]
         | None -> []))
     | _ -> None)
  | _ -> None

let rec depat (tbl:HashTable.t string ctor_info) (x:expr) : ML expr =
  let g = depat tbl in
  match x.e with
  | EMatch (s, [(p, None, body)]) ->
    let s = g s in
    let body = g body in
    (match irrefutable tbl p body with
     | Some (cn, fps) ->
       (* Re-reading the scrutinee for every field is what makes the match
          disappear entirely; when that is not free, one [let] stands in. *)
       let bound, s' =
         if dup_ok s then None, s
         else let v = rename "scrut" in
              Some v, { s with e = EVar v; eff = E_Pure } in
       let sm : subst = HashTable.create 10 in
       (* A field's declared type speaks of the type's *parameters*; the
          scrutinee says what they are here.  Left uninstantiated, the third
          component of an [ident & bv & ref bool] comes out typed ['c], and a
          [ref] the OCaml backend cannot see is printed as an array. *)
       let inst (ft:cty) : ML cty =
         match HashTable.try_find tbl (string_of_name cn), s.ty with
         | Some ci, TApp (_, args)
             when Cons? ci.ci_params && List.length args = List.length ci.ci_params ->
           subst_cty (List.zip ci.ci_params args) ft
         | _ -> ft in
       fps |> List.iter (fun ((f, ft), p) ->
         match p with
         | PVar v -> HashTable.add sm v (mk (EProj (s', cn, f)) (inst ft) E_Pure)
         | _ -> ());
       let body = psub sm body in
       (match bound with
        | None -> body
        | Some v -> { x with e = ELet (v, s.ty, s, body) })
     | None -> { x with e = EMatch (s, [(p, None, body)]) })

  (* The tag of a one-constructor value is known.  Nothing else in the pass
     depends on this, but leaving it in would force the type to stay a variant
     in the OCaml backend, which prints a discriminator as a match. *)
  | EDiscrim (e1, cn) ->
    let e1 = g e1 in
    (match single_ctor tbl cn with
     | Some _ when is_pure e1.eff -> { x with e = EConst (CBool true) }
     | _ -> { x with e = EDiscrim (e1, cn) })

  | _ -> map_children g x

let depat_decls (vd:verdicts) (prog:program) : ML program =
  let tbl = ctor_infos (with_imports prog) in
  (* An imported type that became a record arrives as the [TRecord] its unit
     printed, keyed on the type, while the use sites here still match on its
     constructor -- [records] has not run yet.  The verdict names the
     constructor; with no plan, its fields are the record's, in order. *)
  HashTable.keys vd.vd_records |> List.iter (fun cn ->
    match HashTable.try_find tbl cn, HashTable.try_find vd.vd_records cn with
    | None, Some tn when None? (HashTable.try_find vd.vd_plans cn) ->
      (match HashTable.try_find tbl (string_of_name tn) with
       | Some ci -> HashTable.add tbl cn ci
       | None -> ())
    | _ -> ());
  prog |> List.map (fun d ->
    match d with
    | DLet dl -> DLet { dl with dl_body = depat tbl dl.dl_body }
    | d -> d)

(* An under-applied constructor.  `Extract` builds an [ECtor] out of whatever
   arguments the application node carried, so a constructor used as a function
   -- `List.map Mktuple2 xs` -- arrives with fewer arguments than it has
   fields.  No backend can print that: OCaml constructors are not first-class,
   and a record has no partial application at all.  So it is eta-expanded here,
   before anything reads a constructor's arity.  A full application is left
   exactly as it was, so this pass is invisible to the overwhelming majority of
   the program. *)
let eta_ctors (vd:verdicts) (prog:program) : ML program =
  let infos = ctor_infos (with_imports prog) in
  (* The arity a use site is written against, which for an *imported*
     constructor is not the arity of the declaration in hand: that one is
     final, so section 5.7 has already replaced a field by the pieces of the
     record it held, while the [ECtor] here has not been rewritten yet.  A
     plan is stated in the pre-expansion fields, so its length is the arity
     wanted -- and for a local constructor it agrees with the declaration. *)
  let imported : HashTable.t string unit = HashTable.create 20 in
  !imported_types |> List.iter (fun (d:decl) ->
    match d with
    | DType t ->
      (match t.dt_body with
       | TVariant cs -> cs |> List.iter (fun (cn, _) -> HashTable.add imported (string_of_name cn) ())
       | TRecord _ -> HashTable.add imported (string_of_name t.dt_name) ()
       | _ -> ())
    | _ -> ());
  (* Walk the plan and the final fields together to recover the fields the
     constructor was declared with.  [ex_ty] is the type of the field that was
     expanded, and an unexpanded position consumes exactly one final field. *)
  let rec unplan (pl:fplan) (fs:list (string & cty)) : ML (list (string & cty)) =
    match pl with
    | [] -> []
    | (f, _, None) :: pl ->
      (match fs with
       | (_, t) :: fs -> (f, t) :: unplan pl fs
       | [] -> [])
    | (f, _, Some ex) :: pl ->
      let rec drop n l = if n <= 0 then l else (match l with [] -> [] | _ :: l -> drop (n - 1) l) in
      (f, ex.ex_ty) :: unplan pl (drop (List.length ex.ex_dst) fs) in
  let declared (cn:name) (ci:ctor_info) : ML (list (string & cty)) =
    match HashTable.try_find vd.vd_plans (string_of_name cn) with
    | Some pl when Some? (HashTable.try_find imported (string_of_name cn)) -> unplan pl ci.ci_fields
    | _ -> ci.ci_fields in
  let rec go (x:expr) : ML expr =
    let g = go in
    match x.e with
    | ECtor (cn, es) ->
      let es = es |> List.map g in
      let alt = { x with e = ECtor (cn, es) } in
      (match HashTable.try_find infos (string_of_name cn) with
       | Some ci ->
         let n = List.length es in
         let fs = declared cn ci in
         if n >= List.length fs then alt
         else begin
           let missing = fs |> List.mapi (fun i f -> (i, f))
                         |> List.collect (fun (i, f) -> if i < n then [] else [f]) in
           let bs = missing |> List.map (fun (f, t) -> { b_name = rename f; b_ty = t }) in
           let args = bs |> List.map (fun b -> mk (EVar b.b_name) b.b_ty E_Pure) in
           (* [x.ty] is the datatype: `Extract` types an [ECtor] by its
              constructor's result, however many arguments it was given. *)
           let res = List.fold_right (fun (b:binder) t -> TArrow (b.b_ty, E_Pure, t))
                                     bs x.ty in
           mk (EFun (bs, { alt with e = ECtor (cn, es @ args) })) res E_Pure
         end
       | None -> alt)
    | _ -> map_children g x in
  prog |> List.map (fun d ->
    match d with
    | DLet dl -> DLet { dl with dl_body = go dl.dl_body }
    | d -> d)

(* Turn the single-constructor variants the layout analysis chose into records
   (section 5.5).  This pass decides nothing: it applies [vd_records]. *)
let records (vd:verdicts) (prog:program) : ML program =
  (* The verdict says *whether*; the fields are read off the declaration the
     rewrite is about to change, because [inline_fields] has already replaced
     some of them with the pieces of the record they held (section 5.7). *)
  let fields : HashTable.t string (list string) = HashTable.create 100 in
  let _ = with_imports prog |> List.iter (fun d ->
    match d with
    | DType t ->
      (match t.dt_body with
       | TRecord fs -> HashTable.add fields (string_of_name t.dt_name) (fs |> List.map fst)
       | TVariant [(_, fs)] -> HashTable.add fields (string_of_name t.dt_name) (fs |> List.map fst)
       | _ -> ())
    | _ -> ()) in
  let as_record (cn:name) : ML (option (name & list string)) =
    match HashTable.try_find vd.vd_records (string_of_name cn) with
    | None -> None
    | Some tn ->
      (match HashTable.try_find fields (string_of_name tn) with
       | Some fs -> Some (tn, fs)
       | None -> None) in
  let rec go (x:expr) : ML expr =
    match x.e with
    | ECtor (cn, es) ->
      let es = es |> List.map go in
      (match as_record cn with
       | Some (tn, fs) ->
         if List.length fs <> List.length es
         then failwith (Format.fmt3 "custard records: %s expects %s fields, applied to %s"
                          (string_of_name cn) (show (List.length fs)) (show (List.length es)))
         else { x with e = ERecord (tn, List.zip fs es) }
       | None -> { x with e = ECtor (cn, es) })
    (* [Rename] keys a record's fields on the type name and a variant's on the
       constructor name, so the node has to be re-tagged along with the type. *)
    | EProj (e1, n, f) ->
      let e1 = go e1 in
      { x with e = EProj (e1, (match as_record n with Some (tn, _) -> tn | None -> n), f) }
    (* Both matching forms stay written out because [go_branch] rewrites the
       *pattern* too, which [map_children] deliberately does not touch. *)
    | EMatch (s, brs) -> { x with e = EMatch (go s, brs |> List.map go_branch) }
    | ETry (s, brs) -> { x with e = ETry (go s, brs |> List.map go_branch) }
    | _ -> map_children go x
  (* A constructor pattern becomes a record pattern.  This is what the verdict
     used to have to be a whole-program decision for: without [PRecord] there
     was nothing to rewrite such a match to, so any surviving one disqualified
     the type -- and whether one survives is a fact about the program. *)
  and go_pat (p:pat) : ML pat =
    match p with
    | PCtor (cn, ps) ->
      let ps = ps |> List.map go_pat in
      (match as_record cn with
       | Some (tn, fs) ->
         if List.length fs <> List.length ps
         then failwith (Format.fmt3 "custard records pat: %s expects %s fields, matched %s"
                          (string_of_name cn) (show (List.length fs)) (show (List.length ps)))
         else PRecord (tn, List.zip fs ps)
       | None -> PCtor (cn, ps))
    | PRecord (n, fs) -> PRecord (n, fs |> List.map (fun (f, q) -> (f, go_pat q)))
    | PTuple ps -> PTuple (ps |> List.map go_pat)
    | POr ps -> POr (ps |> List.map go_pat)
    | p -> p
  and go_branch (br:branch) : ML branch =
    let p, gd, b = br in
    (go_pat p, (match gd with None -> None | Some g -> Some (go g)), go b) in
  prog |> List.map (fun d ->
    match d with
    | DLet dl -> DLet { dl with dl_body = go dl.dl_body }
    | DType t ->
      (match t.dt_body with
       | TVariant [(cn, fs)] ->
         (match as_record cn with
          | Some _ -> DType { t with dt_body = TRecord fs }
          | None -> d)
       | _ -> d)
    | d -> d)

(* -------------------------------------------------------------------- *)
(* Inline fields                                                        *)
(* -------------------------------------------------------------------- *)

(* [| Bar of a & b] is how F* source spells a two-argument constructor, but
   what it denotes is a constructor with *one* argument pointing at a pair, so
   every [Bar] costs an allocation and an indirection nobody asked for
   (FStarLang/FStar#4382).  An inline field says instead: keep the record's
   fields in the constructor itself.

   [Extract] marks such a field by wrapping its type in [TInline] -- tuples
   without being asked, anything else on [@@@custard_inline_field].  This pass
   is the only consumer, and it removes every marker it finds, whether or not
   it could act on it: no later pass and no backend knows the node exists. *)

(* [ECtor]/[ERecord] and [EProj] are keyed on the constructor name for a
   variant and on the type name for a record; [Rename] relies on that, so the
   nodes this pass builds have to agree. *)
let ex_key (ex:expansion) : name =
  match ex.ex_ctor with Some c -> c | None -> ex.ex_type

let pure_ (e:expr') (t:cty) : expr = mk e t E_Pure

(* Put one of R's values together out of its fields. *)
let ex_build (ex:expansion) (vs:list expr) : ML expr =
  match ex.ex_ctor with
  | Some c -> pure_ (ECtor (c, vs)) ex.ex_ty
  | None -> pure_ (ERecord (ex.ex_type, List.zip (ex.ex_src |> List.map fst) vs)) ex.ex_ty

(* The fields [e] holds, when it is a value of R that is right there. *)
let ex_take (ex:expansion) (e:expr) : ML (option (list expr)) =
  match e.e with
  | ECtor (c, vs) ->
    if (match ex.ex_ctor with
        | Some rc -> string_of_name c = string_of_name rc
        | None -> false)
       && List.length vs = List.length ex.ex_src
    then Some vs else None
  | ERecord (tn, fs) ->
    if string_of_name tn = string_of_name ex.ex_type
    then Some (ex.ex_src |> List.map (fun (g, gt) ->
                 match fs |> List.tryFind (fun (h, _) -> h = g) with
                 | Some (_, v) -> v
                 | None -> mk EAny gt E_Pure))
    else None
  | _ -> None

let strip_inline (c:cty) : cty =
  match c with TInline c -> c | c -> c

(* Is every occurrence of [v] the target of a projection?  Then a record built
   out of pieces can be substituted for it however many times it is used:
   [unbuild] takes every copy apart again and none of them is ever built. *)
let rec only_projected (v:string) (x:expr) : ML bool =
  let g = only_projected v in
  match x.e with
  | EVar w -> w <> v
  | EProj (e1, _, _) -> (match e1.e with EVar w -> w = v || g e1 | _ -> g e1)
  | _ -> for_all_children g x

(* Section 129.  Does [x] bind [v] again anywhere inside it?  Substituting
   through a binder of the same name would capture, and {!psub} deliberately
   does not rename.  The four binding forms are the ones {!lift_lambdas}
   lists. *)
let rec rebinds (v:string) (x:expr) : ML bool =
  let g = rebinds v in
  let rec pv (p:pat) : ML bool =
    match p with
    | PVar w -> w = v
    | PCtor (_, ps) -> ps |> List.existsb pv
    | PTuple ps -> ps |> List.existsb pv
    | POr ps -> ps |> List.existsb pv
    | PRecord (_, fs) -> fs |> List.existsb (fun (_, q) -> pv q)
    | _ -> false in
  let br (r:branch) : ML bool =
    let p, gd, b = r in
    pv p || (match gd with Some gd -> g gd | None -> false) || g b in
  match x.e with
  | ELet (w, _, e1, e2) -> w = v || g e1 || g e2
  | EFun (bs, b) -> (bs |> List.existsb (fun (b:binder) -> b.b_name = v)) || g b
  | EMatch (sc, brs) -> g sc || (brs |> List.existsb br)
  | ETry (a, brs) -> g a || (brs |> List.existsb br)
  | _ -> exists_child g x

let rec unbuild (infos:HashTable.t string ctor_info) (x:expr) : ML expr =
  let g = unbuild infos in
  let pick (fs:list (string & expr)) (f:string) : ML (option expr) =
    if fs |> List.for_all (fun (h, (e:expr)) -> h = f || is_pure e.eff)
    then (match fs |> List.tryFind (fun (h, _) -> h = f) with
          | Some (_, e) -> Some e
          | None -> None)
    else None in
  match x.e with
  | EProj (e1, n, f) ->
    let e1 = g e1 in
    let alt = { x with e = EProj (e1, n, f) } in
    (match e1.e with
     | ERecord (_, fs) -> (match pick fs f with Some e -> e | None -> alt)
     | ECtor (cn, es) ->
       (match HashTable.try_find infos (string_of_name cn) with
        | Some ci ->
          if List.length es <> List.length ci.ci_fields then alt
          else (match pick (List.zip (ci.ci_fields |> List.map fst) es) f with
                | Some e -> e
                | None -> alt)
        | None -> alt)
     | _ -> alt)

  (* Section 129.  The same fold one binding away: a constructor that is
     let-bound and then only ever projected out of.  F*'s [let (a, b) = p]
     compiles to exactly this, and so does any caller that builds a tuple for
     an [inline_for_extraction] callee which immediately takes it apart --- the
     projections have already been pushed into the caller by then, and what is
     left is a named temporary that nothing else reads.

     Substituting the constructor at each projection is sound because every
     field is [reeval]: the ones that are read may be moved and repeated, and
     the ones that are not are pure and so may be dropped.  A field that is a
     call or an allocation keeps the binding, which is the distinction the
     discarded-read deletion of section 99 draws as well.

     The [let] itself is then simply gone: [only_projected] says the variable
     has no other reader.  Nothing here changes a declared type. *)
  | ELet (v, t, rhs, b) ->
    let rhs = g rhs in
    let b = g b in
    let alt = { x with e = ELet (v, t, rhs, b) } in
    let fields =
      match rhs.e with
      | ERecord (_, fs) -> Some fs
      | ECtor (cn, es) ->
        (match HashTable.try_find infos (string_of_name cn) with
         | Some ci ->
           if List.length es = List.length ci.ci_fields
           then Some (List.zip (ci.ci_fields |> List.map fst) es)
           else None
         | None -> None)
      | _ -> None in
    (match fields with
     | Some fs when (fs |> List.for_all (fun (_, (e:expr)) -> reeval e))
                 && only_projected v b && not (rebinds v b) ->
       let sm : subst = HashTable.create 1 in
       HashTable.add sm v rhs;
       g (psub sm b)
     | _ -> alt)

  | _ -> map_children g x

let inline_fields (vd:verdicts) (prog:program) : ML program =
  if HashTable.keys vd.vd_plans = [] then prog else begin
  let plan (cn:name) : ML (option fplan) = HashTable.try_find vd.vd_plans (string_of_name cn) in

  let rec go (x:expr) : ML expr =
    match x.e with
    | ECtor (cn, es) ->
      let es = es |> List.map go in
      let alt = { x with e = ECtor (cn, es) } in
      (match plan cn with
       | Some fs ->
         if List.length es <> List.length fs then alt
         else begin
           (* Splicing the pieces straight in is the whole point; anything
              else has to read them back out, which is correct but buys
              nothing. *)
           let binds, args =
             List.fold_left2 (fun (binds, acc) (e:expr) (_, _, ex) ->
               match ex with
               | None -> (binds, acc @ [e])
               | Some ex ->
                 (match ex_take ex e with
                  | Some vs -> (binds, acc @ vs)
                  | None ->
                    let binds, v =
                      if dup_ok e then binds, e
                      else let n = rename "fld" in
                           binds @ [(n, e.ty, e)], mk (EVar n) e.ty E_Pure in
                    (binds, acc @ (ex.ex_src |> List.map (fun (g, gt) ->
                       pure_ (EProj (v, ex_key ex, g)) gt)))))
               ([], []) es fs in
           let body = { x with e = ECtor (cn, args) } in
           List.fold_right (fun (n, t, e) acc -> { acc with e = ELet (n, t, e, acc) })
                           binds body
         end
       | None -> alt)

    (* Reading a field that is no longer there has to put it back together;
       [unbuild] takes it apart again wherever only a field of it was
       wanted, which is every chained projection. *)
    | EProj (e1, cn, f) ->
      let e1 = go e1 in
      let alt = { x with e = EProj (e1, cn, f) } in
      (match plan cn with
       | Some fs ->
         (match fs |> List.tryFind (fun (g, _, _) -> g = f) with
          | Some (_, f', None) -> { x with e = EProj (e1, cn, f') }
          | Some (_, _, Some ex) ->
            let bind, v =
              if dup_ok e1 then None, e1
              else let n = rename "whole" in Some n, mk (EVar n) e1.ty E_Pure in
            let vs = ex.ex_dst |> List.map (fun (g, gt) -> pure_ (EProj (v, cn, g)) gt) in
            let b = ex_build ex vs in
            (match bind with
             | None -> b
             | Some n -> { b with e = ELet (n, e1.ty, e1, b) })
          | None -> alt)
       | None -> alt)

    (* Both matching forms stay written out because [go_branch] rewrites the
       *pattern* too, which [map_children] deliberately does not touch. *)
    | EMatch (s, brs) -> { x with e = EMatch (go s, brs |> List.map go_branch) }
    | ETry (s, brs) -> { x with e = ETry (go s, brs |> List.map go_branch) }
    | _ -> map_children go x

  (* A branch is rewritten pattern first, and *every* constructor pattern in
     it, not just the outermost: a plan applies wherever its constructor
     appears.  A nested constructor pattern at an inlined position is the case
     that pays -- it flattens.  A [PVar] standing for the whole field becomes
     one variable per piece, and the body gets the field back as a value:
     substituted when it is read at most once, so that [unbuild] takes it
     apart again, and behind a [let] otherwise, so that no allocation is
     duplicated. *)
  and go_branch (br:branch) : ML branch =
    let p, gd, b = br in
    let sm : subst = HashTable.create 10 in
    let lets : ref (list (string & cty & expr)) = mk_ref [] in
    (* Whether the value bound to [v] can be substituted rather than let-bound:
       either it is read at most once, or every read of it is a projection,
       which [unbuild] undoes. *)
    let free (v:string) : ML bool =
      let uses = count v b + (match gd with None -> 0 | Some g -> count v g) in
      uses <= 1
      || (only_projected v b && (match gd with None -> true | Some g -> only_projected v g)) in
    let rec go_pat (p:pat) : ML pat =
      match p with
      | PCtor (cn, ps) ->
        let ps = ps |> List.map go_pat in
        (match plan cn with
         | Some fs ->
           if List.length ps <> List.length fs then PCtor (cn, ps)
           else PCtor (cn,
             List.fold_left2 (fun acc (p:pat) (_, _, ex) ->
               match ex with
               | None -> acc @ [p]
               | Some ex ->
                 (match p with
                  | PCtor (_, qs) -> acc @ qs
                  | PWild -> acc @ (ex.ex_dst |> List.map (fun _ -> PWild))
                  | PVar v ->
                    let ns = ex.ex_src |> List.map (fun (g, gt) -> (rename g, gt)) in
                    let e = ex_build ex (ns |> List.map (fun (n, t) -> mk (EVar n) t E_Pure)) in
                    (if free v then HashTable.add sm v e
                     else lets := !lets @ [(v, ex.ex_ty, e)]);
                    acc @ (ns |> List.map (fun (n, _) -> PVar n))
                  | _ -> acc @ [p]))
               [] ps fs)
         | None -> PCtor (cn, ps))
      | PRecord (n, fs) -> PRecord (n, fs |> List.map (fun (f, q) -> (f, go_pat q)))
      | PTuple ps -> PTuple (ps |> List.map go_pat)
      | POr ps -> POr (ps |> List.map go_pat)
      | p -> p in
    let p = go_pat p in
    (* A guard cannot be wrapped in a [let], so it always substitutes. *)
    let gsm : subst = HashTable.create 10 in
    HashTable.keys sm |> List.iter (fun k ->
      match HashTable.try_find sm k with Some e -> HashTable.add gsm k e | None -> ());
    !lets |> List.iter (fun (v, t, e) -> HashTable.add gsm v e);
    let gd = (match gd with None -> None | Some g -> Some (go (psub gsm g))) in
    let b = go (psub sm b) in
    let b = List.fold_right (fun (v, t, e) acc -> { acc with e = ELet (v, t, e, acc) })
                            !lets b in
    (p, gd, b) in

  prog |> List.map (fun d ->
    match d with
    | DLet dl -> DLet { dl with dl_body = go dl.dl_body }
    | DType t ->
      (match t.dt_body with
       | TVariant cs ->
         DType { t with dt_body = TVariant (cs |> List.map (fun (cn, fs) ->
           match plan cn with
           | Some pl ->
             if List.length pl <> List.length fs
             then (cn, fs |> List.map (fun (f, c) -> (f, strip_inline c)))
             else (cn, List.zip fs pl |> List.collect (fun ((_, c), (_, f', ex)) ->
                         match ex with
                         | Some ex -> ex.ex_dst
                         | None -> [(f', strip_inline c)]))
           | None -> (cn, fs |> List.map (fun (f, c) -> (f, strip_inline c))))) }
       | TRecord fs -> DType { t with dt_body = TRecord (fs |> List.map (fun (f, c) -> (f, strip_inline c))) }
       | _ -> d)
    | d -> d)
  end

(* Wherever the rewrite above had to put a value back together, only to have a
   field of it read straight back out.  Runs at the end of the pipeline rather
   than as part of [inline_fields], because the projections it feeds on are
   mostly what [depat] leaves behind. *)
let unbuild_decls (prog:program) : ML program =
  let infos = ctor_infos (with_imports prog) in
  prog |> List.map (fun d ->
    match d with
    | DLet dl -> DLet { dl with dl_body = unbuild infos dl.dl_body }
    | d -> d)

(* A sub-pattern under a field whose declared type is [any] (section 5.4).  A
   coercion is an expression, and a pattern is not, so the [Obj.magic] that
   would make the two agree has nowhere to go: [Mkdtuple5 (y, g, (u, t), p, k)]
   asks OCaml to match a pair against the [any] that [dtuple5]'s third
   parameter compiles to, and it refuses.

   The field is bound to a fresh variable instead, and the pattern that was
   there becomes a [match] on a coercion of it -- which is exactly the same
   test, run one step later, where a coercion is allowed.  A branch with a
   guard is left alone: the guard is evaluated where the outer pattern binds,
   and the variables would no longer be in scope there.

   Section 115.  Running the test one step later moves it *inside* a branch
   that has already been chosen, and a test inside a branch has nowhere to
   fail to.  Where the sub-pattern is refutable the inner match therefore
   needs the rest of the outer match behind it, or

     match p with
     | P true false -> 1
     | _ -> 2

   raises on [P true true]: the outer branch is entered on [b = true], and the
   inner [false] no longer has the wildcard behind it.  [fb] is the remaining
   branches, re-matched on the scrutinee -- which is why the caller binds the
   scrutinee to a variable, the fallback being a second use of it.  An
   irrefutable sub-pattern cannot fail, so it keeps the single-branch form and
   costs nothing. *)
let rec refutable (infos:HashTable.t string ctor_info) (p:pat) : ML bool =
  match p with
  | PVar _ | PWild -> false
  | PConst _ | POr _ -> true
  | PTuple ps -> ps |> List.existsb (refutable infos)
  | PRecord (_, fps) -> fps |> List.existsb (fun (_, q) -> refutable infos q)
  | PCtor (cn, ps) ->
    (match HashTable.try_find infos (string_of_name cn) with
     | Some ci when ci.ci_count = 1 -> ps |> List.existsb (refutable infos)
     | _ -> true)

(* Section 125.9.  A constructor's field types as seen through the scrutinee's
   *own* type rather than as declared.  [Prims.dtuple2]'s second field is
   declared [TVar "b"], which is not [TAny] and never will be; what carries
   the answer is the scrutinee, whose type is [(bool, any) dtuple2].  Without
   this substitution [split_any] walked straight past a tuple pattern sitting
   on an [Obj.t] field and the backend emitted it as one.

   [None], or an arity that does not line up, leaves the declaration alone:
   that is what the pass did everywhere before, and it is conservative in the
   direction of splitting nothing. *)
let inst_fields (ci:ctor_info) (sc:option cty) : ML (list (string & cty)) =
  match sc with
  | Some (TApp (_, args)) when List.length args = List.length ci.ci_params ->
    let sub = List.zip ci.ci_params args in
    ci.ci_fields |> List.map (fun (f, t) -> (f, subst_cty sub t))
  | _ -> ci.ci_fields

(* The component types a tuple pattern's sub-patterns sit at.  [TVar "?"]
   stands for "not known to be [any]", which is what every position was
   treated as before. *)
let tuple_fields (sc:option cty) (ps:list pat) : ML (list cty) =
  match sc with
  | Some (TTuple ts) when List.length ts = List.length ps -> ts
  | _ -> ps |> List.map (fun _ -> TVar "?")

(* Whether [split_any] on this pattern will produce an inner match that can
   fail -- which is exactly when the branch needs the rest behind it. *)
let rec splits_refutably (infos:HashTable.t string ctor_info) (sc:option cty) (p:pat) : ML bool =
  let simple (q:pat) : bool = PVar? q || PWild? q in
  let field (t:cty) (q:pat) : ML bool =
    (TAny? t && not (simple q) && refutable infos q) ||
    splits_refutably infos (Some t) q in
  let many (ts:list cty) (ps:list pat) : ML bool =
    List.zip ts ps |> List.existsb (fun (t, q) -> field t q) in
  match p with
  | PCtor (cn, ps) ->
    (match HashTable.try_find infos (string_of_name cn) with
     | Some ci when List.length ci.ci_fields = List.length ps ->
       many (inst_fields ci sc |> List.map snd) ps
     | _ -> false)
  | PRecord (tn, fps) ->
    (match HashTable.try_find infos (string_of_name tn) with
     | Some ci ->
       let fs = inst_fields ci sc in
       fps |> List.existsb (fun (f, q) ->
         match fs |> List.tryFind (fun (g, _) -> g = f) with
         | Some (_, t) -> field t q
         | None -> field (TVar "?") q)
     | None -> false)
  | PTuple ps -> many (tuple_fields sc ps) ps
  | POr _ | PVar _ | PWild | PConst _ -> false

let rec split_any (infos:HashTable.t string ctor_info) (fb:option expr) (sc:option cty)
                  (p:pat) (body:expr)
  : ML (pat & expr) =
  let simple (p:pat) : bool = PVar? p || PWild? p in
  let field (t:cty) (p:pat) (body:expr) : ML (pat & expr) =
    if TAny? t && not (simple p)
    then let v = rename "any" in
         let sc = mk (ECoerce (mk (EVar v) TAny E_Pure, TAny)) TAny E_Pure in
         let need = refutable infos p in
         let p, body = split_any infos fb (Some TAny) p body in
         let brs = (p, None, body) ::
                   (match fb with
                    | Some e when need -> [(PWild, None, e)]
                    | _ -> []) in
         (PVar v, { body with e = EMatch (sc, brs) })
    else split_any infos fb (Some t) p body in
  let many (ts:list cty) (ps:list pat) (body:expr) : ML (list pat & expr) =
    List.fold_right (fun (t, p) (ps, body) ->
      let p, body = field t p body in
      (p :: ps, body)) (List.zip ts ps) ([], body) in
  match p with
  | PCtor (cn, ps) ->
    (match HashTable.try_find infos (string_of_name cn) with
     | Some ci when List.length ci.ci_fields = List.length ps ->
       let ps, body = many (inst_fields ci sc |> List.map snd) ps body in
       (PCtor (cn, ps), body)
     | _ -> (p, body))
  | PRecord (tn, fps) ->
    (match HashTable.try_find infos (string_of_name tn) with
     | Some ci ->
       let fs = inst_fields ci sc in
       let ts = fps |> List.map (fun (f, _) ->
         match fs |> List.tryFind (fun (g, _) -> g = f) with
         | Some (_, t) -> t
         | None -> TVar "?") in
       let ps, body = many ts (fps |> List.map snd) body in
       (PRecord (tn, List.zip (fps |> List.map fst) ps), body)
     | None -> (p, body))
  | PTuple ps ->
    let ps, body = many (tuple_fields sc ps) ps body in
    (PTuple ps, body)
  | POr _ | PVar _ | PWild | PConst _ -> (p, body)

let rec split_any_expr (infos:HashTable.t string ctor_info) (x:expr) : ML expr =
  let g = split_any_expr infos in
  let br (sc:option cty) (fb:option expr) (b0:branch) : ML branch =
    let p, gd, b = b0 in
    let b = g b in
    match gd with
    | Some gd -> (p, Some (g gd), b)
    | None -> let p, b = split_any infos fb sc p b in (p, None, b) in
  (* Section 115.  Bottom-up, so that a branch's fallback is the rest of the
     match as it will actually be compiled.  Only a branch whose split can
     fail is given one, and the scrutinee is bound to a variable only when
     some branch needed it -- so a match with no refutable [any] under it is
     left exactly as it was. *)
  let branches (sc:expr) (x:expr) (brs:list branch) : ML expr =
    let scty = Some sc.ty in
    let needed = brs |> List.existsb (fun (p, gd, _) ->
                   None? gd && splits_refutably infos scty p) in
    if not needed
    then { x with e = EMatch (sc, brs |> List.map (br scty None)) }
    else
      let v = rename "sc" in
      let sv () : ML expr = mk (EVar v) sc.ty E_Pure in
      let rec go (bs:list branch) : ML (list branch) =
        match bs with
        | [] -> []
        | b0 :: rest ->
          let rest = go rest in
          let fb = match rest with
                   | [] -> None
                   | _ -> Some (mk (EMatch (sv (), rest)) x.ty x.eff) in
          br scty fb b0 :: rest in
      let brs = go brs in
      { x with e = ELet (v, sc.ty, sc, mk (EMatch (sv (), brs)) x.ty x.eff) } in
  match x.e with
  (* [br] rewrites the pattern, so both matching forms stay written out. *)
  | EMatch (s, brs) -> branches (g s) x brs
  | ETry (s, brs) -> { x with e = ETry (g s, brs |> List.map (br (Some TExn) None)) }
  | _ -> map_children g x

let split_any_decls (prog:program) : ML program =
  let infos = ctor_infos (with_imports prog) in
  prog |> List.map (fun d ->
    match d with
    | DLet dl -> DLet { dl with dl_body = split_any_expr infos dl.dl_body }
    | d -> d)

(* {1 A unit argument is passed as the literal [()] (section 82)}

   karamel's Rust backend reads a call whose entire argument list is one
   [TUnit] as a call to a *nullary* function, drops the argument, and asserts
   the argument was the literal [()]:

     | [ { typ = TUnit; node; _ } ] -> assert (node = EUnit); [], []

   The assertion holds for everything karamel has fed itself, because F*'s own
   extraction never produces a unit-typed *variable*: a type with one nullary
   constructor stays a one-variant enum there.  Custard erases it (section
   5.5), so a value of that type becomes a value of [unit], and a let-bound
   one reaches the call as an [EVar].  The reporter's case, reduced:

     let res1: unit = COSE.Format.parse_nil c in
     COSE.Format.evercddl_null_right res1

   That is not a shape either side is wrong about.  Custard's erasure is the
   better representation, and karamel's assumption is only false for a
   producer that has one.  But there is nothing to disagree about either: a
   value of type [unit] *is* [()], so passing the literal is not a
   concession, it is the same term written in the form that carries no
   variable.  Custard already writes it that way where the source did
   ([nil_right ()] in the same dump), and this makes it uniform.

   The pass runs only for the karamel backends.  The direct backends have no
   such assumption and reading the variable is marginally clearer in the
   emitted C.

   Two arguments are left alone:

   * an impure one, which is hoisted into a [let] first, because karamel drops
     the argument expression on the floor and a call that was there to be
     performed would vanish with it;
   * an [EAbort], which does not return, and whose type being [unit] says
     nothing about what replacing it would cost.

   The hoist is what makes the rewrite unconditional rather than a
   value-shaped special case, and it is the reason this is a pass over the IR
   -- which has names -- rather than a patch in [PrintKrml], whose expressions
   are already de Bruijn.

   {2 Section 90: every value position, not only an argument}

   Section 82 scoped the rewrite to call arguments, because a call argument
   was the position the report named.  It is not the only one.  The same
   erasure puts the same unit-typed variable into a tuple, a constructor's
   field and a record's field, and EverParse's Rust leg fails on the tuple:

     let x: () = parse_null(rl);
     Some { v: (x, rem) }

   karamel's Rust printer deletes a unit-typed [let] and records the binder as
   gone, so the later [x] is unprintable -- eight functions in COSE, three of
   which are then missing symbols and the crate does not build.  A rewrite
   scoped to arguments does not reach a tuple component.

   The argument for doing it in argument position was never an argument about
   argument position: a value of type [unit] is [()] wherever it stands.  So
   the rewrite now applies at every position that holds a *value* --
   arguments, tuple components, constructor arguments, record fields and
   operator operands -- with the same two exceptions and the same hoist.

   Statement positions are deliberately not included.  The branches of an
   [EIf], the sides of an [ESeq] and the right-hand side of an [ELet] are
   where a unit-typed expression is there to be *performed*, and replacing one
   with [()] would delete the computation rather than rewrite it.  That is the
   distinction the pass draws: it rewrites where the value is consumed, and
   leaves alone where it is executed. *)

let rec unit_args_expr (x:expr) : ML expr =
  let g = unit_args_expr in
  (* [acc] collects the hoisted bindings, in the order the arguments were
     evaluated, which is the order the [let]s have to be rebuilt in. *)
  let arg (acc:ref (list (string & cty & expr))) (e:expr) : ML expr =
    let e = g e in
    if not (TUnit? e.ty) then e
    else match e.e with
         | EConst CUnit -> e
         | EAbort _ | EUnreachable _ -> e
         | _ ->
           if is_pure e.eff then { e with e = EConst CUnit }
           else begin
             let v = uniq "uu__tmp" (GenSym.next_id ()) in
             acc := (v, e.ty, e) :: !acc;
             { e with e = EConst CUnit; eff = E_Pure }
           end in
  let with_hoists (k : ref (list (string & cty & expr)) -> ML expr) : ML expr =
    let acc = mk_ref [] in
    let body = k acc in
    !acc |> List.fold_left (fun body (v, t, e) ->
      { body with e = ELet (v, t, e, body) }) body in
  match x.e with
  | EApp (h, es) ->
    with_hoists (fun acc ->
      let h = g h in
      let es = es |> List.map (arg acc) in
      { x with e = EApp (h, es) })
  (* Section 90.  A value position, exactly like a call argument: the hoist
     is what makes it safe, and it is the same hoist. *)
  | ETuple es ->
    with_hoists (fun acc -> { x with e = ETuple (es |> List.map (arg acc)) })
  | EOp (o, es) ->
    with_hoists (fun acc -> { x with e = EOp (o, es |> List.map (arg acc)) })
  | ECtor (n, es) ->
    with_hoists (fun acc -> { x with e = ECtor (n, es |> List.map (arg acc)) })
  | ERecord (n, fs) ->
    with_hoists (fun acc ->
      { x with e = ERecord (n, fs |> List.map (fun (f, e) -> (f, arg acc e))) })
  (* Nothing else has an argument position, so nothing else hoists. *)
  | _ -> map_children g x

let unit_args (prog:program) : ML program =
  prog |> List.map (fun d ->
    match d with
    | DLet dl -> DLet { dl with dl_body = unit_args_expr dl.dl_body }
    | d -> d)

(* {1 Coercions at the [TAny] boundary (section 5.4)}

   [TAny] is what is left when Custard cannot name a value's representation.
   Monomorphization removes almost every reason for that, but not all of them:
   a class over a type *constructor* -- [FStarC.Class.Monad], whose [m] is a
   [Type -> Type] -- has no counterpart in the IR's type language, so its
   dictionary fields come out [TAny], and OCaml, which has no counterpart for
   it either, has to be told to stop looking.  That is what [Obj.magic] is for,
   and there is no avoiding it: `m t` is genuinely not an OCaml type.

   What *can* be avoided is the ML extraction's habit of coercing a term and
   then coercing it straight back -- a magic around an [if] and another around
   each of its branches, unit to [Obj.t] to unit.  So this pass inserts a
   coercion only where a value crosses a boundary that the target language will
   actually see, and only when the two sides of that boundary genuinely
   disagree.

   Which boundaries those are is the whole subtlety, and it is not "wherever
   two [expr.ty] fields differ".  A node's [ty] is what [Extract] could work
   out at the time, and [TAny] there means two different things: sometimes the
   value really has no representation, and sometimes the type was simply not
   available -- a call to a not-yet-emitted recursive function, a head a
   builtin rule rewrote.  Coercing on the strength of one of those produces
   exactly the magic-everywhere output this pass exists to avoid.

   The types that are *not* guesses are the ones a backend prints: a
   declaration's parameter and result types, a constructor's or record's field
   types, an external's declared type.  Those are the boundaries, and they are
   what drives the walk.  It is bidirectional: [check] pushes an expectation
   down from one of them, [infer] pulls a type up towards one, and a coercion
   goes in where both are known and disagree.  Everywhere either side is
   unknown, nothing is inserted -- OCaml infers, and a coercion would only be
   noise.

   A node's own [ty] is still used, but only when it is [TAny]-free, which is
   the case where it is trustworthy: [Extract] falls back to [TAny], it never
   invents a type it does not have. *)

(* Do these two types disagree in a way the target language will notice?

   Only a [TAny] against a concrete type counts, structurally.  Two *different*
   concrete types are not this pass's business: either the IR is well-typed and
   they are the same up to something [Layout] resolved, or it is not, and
   papering over that with a coercion would hide the bug.  In particular a
   [TVar] against anything is not a disagreement -- a type variable that
   survived monomorphization stands for a value whose representation is
   uniform, which is precisely what agreeing means here. *)
let rec cty_mismatch (a b : cty) : ML bool =
  match a, b with
  | TAny, TAny -> false
  | TAny, _ | _, TAny -> true
  | TArrow (a1, _, a2), TArrow (b1, _, b2) -> cty_mismatch a1 b1 || cty_mismatch a2 b2
  | TApp (n, xs), TApp (m, ys) ->
    string_of_name n = string_of_name m && ctys_mismatch xs ys
  | TBuf x, TBuf y
  | TRef (_, x), TRef (_, y)
  | TInline x, TInline y -> cty_mismatch x y
  | TTuple xs, TTuple ys -> ctys_mismatch xs ys
  | _ -> false
and ctys_mismatch (xs ys : list cty) : ML bool =
  match xs, ys with
  | [], [] -> false
  | x :: xs, y :: ys -> cty_mismatch x y || ctys_mismatch xs ys
  | _ -> false

(* The types of [n] arguments and the result, when [c] says enough to tell.  It
   may not: an over-application left behind by inlining, or a head whose own
   type was never worked out. *)
(* Are there more arguments here than the type has arrows, with a [TAny] where
   the remaining arrows should be?  Section 126.6: that is an application whose
   tail is hidden inside a value of no representation. *)
let rec over_applied (n:int) (c:cty) : bool =
  if n <= 0 then false
  else match c with
       | TArrow (_, _, r) -> over_applied (n - 1) r
       | TAny -> true
       | _ -> false

let rec peel_arrows (n:int) (c:cty) : option (list cty & cty) =
  if n <= 0 then Some ([], c)
  else match c with
       | TArrow (a, _, r) ->
         (match peel_arrows (n - 1) r with
          | Some (ps, res) -> Some (a :: ps, res)
          | None -> None)
       | _ -> None

let rec arrows (ts:list cty) (res:cty) : cty =
  match ts with
  | [] -> res
  | t :: ts -> TArrow (t, E_Pure, arrows ts res)

(* A local variable's type, when it is known.  [None] rather than a missing
   entry is deliberate: a lambda binder whose [b_ty] is [TAny] is bound to
   "unknown", because a lambda binder is not annotated in the output and so its
   [TAny] was never a claim about the representation. *)
type cenv = HashTable.t string (option cty)

let coerce_prog (prog:program) : ML program =
  let all = with_imports prog in
  let infos = ctor_infos all in
  let tparams : HashTable.t string (list string) = HashTable.create 50 in
  (* A declaration's signature as the backend will print it, with its type
     parameters still abstract. *)
  let sigs : HashTable.t string (list string & cty) = HashTable.create 100 in
  let _ = all |> List.iter (fun d ->
    match d with
    | DType dt -> HashTable.add tparams (string_of_name dt.dt_name) dt.dt_params
    | DLet dl ->
      let rec build (bs:list binder) : cty =
        match bs with
        | [] -> dl.dl_ret
        | b :: bs -> TArrow (b.b_ty, E_Pure, build bs) in
      HashTable.add sigs (string_of_name dl.dl_name) (dl.dl_typars, build dl.dl_binders)
    | DExternal dx -> HashTable.add sigs (string_of_name dx.dx_name) (dx.dx_typars, dx.dx_ty)
    | DExn _ | DModule _ -> ()) in
  let params_of (n:name) : ML (list string) =
    match HashTable.try_find tparams (string_of_name n) with
    | Some ps -> ps
    | None -> [] in
  let sig_of (n:name) (targs:list cty) : ML (option cty) =
    match HashTable.try_find sigs (string_of_name n) with
    | None -> None
    | Some (ps, t) ->
      if List.length ps = List.length targs
      then Some (subst_cty (List.zip ps targs) t)
      else Some t in
  (* The type a value must have for [key] -- a constructor name, or a record
     type's own name -- to be read out of it.  Its arguments are unknown by
     construction: this is only asked of a value already known to be [TAny], so
     nothing about them can be recovered.  Saying [TAny] is honest, and the
     target needs only the head -- OCaml infers the rest from the pattern or
     the field name. *)
  let owner_of (key:string) : ML (option cty) =
    match HashTable.try_find infos key with
    | None -> None
    | Some ci ->
      if ci.ci_exn then Some TExn
      else Some (TApp (ci.ci_owner, params_of ci.ci_owner |> List.map (fun _ -> TAny))) in
  (* The declared field types of [key], seen through a value of type [owner],
     which is where their type arguments come from.  When [owner] does not say,
     the declared types come back unsubstituted; their [TVar]s then agree with
     everything, which is the conservative answer. *)
  let fields_of (key:string) (owner:option cty) : ML (list (string & cty)) =
    match HashTable.try_find infos key with
    | None -> []
    | Some ci ->
      let ps = params_of ci.ci_owner in
      let args = (match owner with Some (TApp (_, args)) -> args | _ -> []) in
      if List.length ps = List.length args && Cons? ps
      then (let s = List.zip ps args in
            ci.ci_fields |> List.map (fun (f, c) -> (f, subst_cty s c)))
      else ci.ci_fields in
  let field_of (key:string) (owner:option cty) (f:string) : ML (option cty) =
    match fields_of key owner |> List.tryFind (fun (g, _) -> g = f) with
    | Some (_, t) -> Some t
    | None -> None in
  (* What a set of branches says its scrutinee is.  A constant or tuple pattern
     names no declaration, so it contributes nothing; in practice a scrutinee
     of unknown type is always matched against constructors. *)
  (* Section 125.8.  A constant pattern says what the scrutinee is just as
     firmly as a constructor pattern does, and it is the only thing that says
     so: there is no declaration behind a literal to look the owner up in.
     Without this a [dec a] result matched against [0] and [2] reached the
     backend as an [Obj.t] scrutinee compared with [Prims.parse_int]. *)
  let prims (id:string) : cty = TApp ({ ns = ["Prims"]; id = id; spec = None }, []) in
  let ty_of_const (c:constant) : cty =
    match c with
    | CUnit -> TUnit
    | CBool _ -> prims "bool"
    | CInt (_, _, None) -> prims "int"
    | CInt (_, _, Some sw) -> TInt sw
    | CFloat (_, fw) -> TFloat fw
    | CChar _ -> prims "char"
    | CString _ -> prims "string" in
  let rec scrutinee_of (brs:list branch) : ML (option cty) =
    match brs with
    | [] -> None
    | (p, _, _) :: brs ->
      (match p with
       | PCtor (n, _) | PRecord (n, _) -> owner_of (string_of_name n)
       | PConst c -> Some (ty_of_const c)
       | _ -> scrutinee_of brs) in
  (* A node's own type, when it is worth believing: when it mentions no [TAny]
     at all.  [Extract] falls back to [TAny] and never invents a type it does
     not have, so a [TAny] anywhere in a node's type means "not worked out"
     just as often as it means "no representation", and acting on it is what
     produces magic everywhere. *)
  let rec has_any (c:cty) : ML bool =
    match c with
    | TAny -> true
    | TArrow (a, _, b) -> has_any a || has_any b
    | TApp (_, args) -> args |> List.existsb has_any
    | TTuple cs -> cs |> List.existsb has_any
    | TBuf c | TRef (_, c) | TInline c -> has_any c
    | TVar _ | TInt _ | TFloat _ | TUnit | TExn | TConst _ -> false in
  let trust (c:cty) : ML (option cty) = if has_any c then None else Some c in
  (* Does this term obviously have *some* representation, whatever it is?  When
     a value of unknown type reaches a position declared [TAny], that is the
     one question worth asking: a coercion *to* [TAny] is well-typed in the
     target whatever the source turns out to be, so it can be inserted on this
     much weaker evidence, and it has to be -- [Some x] built at type
     [option Obj.t] is the [Class.Monad] case, and its node type mentions a
     [TAny] that says nothing about the [option]. *)
  let concrete_shape (x:expr) : ML bool =
    match x.e with
    | ECtor _ | ERecord _ | ETuple _ | EConst _ | EFun _ | EOp _ -> true
    | _ -> false in
  let lookup (env:cenv) (v:string) : ML (option (option cty)) = HashTable.try_find env v in
  let extend (env:cenv) (v:string) (t:option cty) : ML cenv =
    let env' = HashTable.copy env in
    let _ = HashTable.add env' v t in
    env' in
  (* Bind the variables a pattern introduces, at the field types of the
     constructor it names as seen through [sc], the scrutinee's type. *)
  let rec bind_pat (env:cenv) (sc:option cty) (p:pat) : ML cenv =
    match p with
    | PWild | PConst _ -> env
    | PVar v -> extend env v sc
    | POr ps -> List.fold_left (fun env p -> bind_pat env sc p) env ps
    | PTuple ps ->
      let ts = (match sc with
                | Some (TTuple ts) when List.length ts = List.length ps -> ts |> List.map Some
                | _ -> ps |> List.map (fun _ -> None)) in
      List.fold_left (fun env (t, p) -> bind_pat env t p) env (List.zip ts ps)
    | PCtor (n, ps) ->
      let fs = fields_of (string_of_name n) sc in
      if List.length fs = List.length ps
      then List.fold_left (fun env ((_, t), p) -> bind_pat env (Some t) p) env (List.zip fs ps)
      else List.fold_left (fun env p -> bind_pat env None p) env ps
    | PRecord (n, fps) ->
      fps |> List.fold_left (fun env (f, p) ->
        bind_pat env (field_of (string_of_name n) sc f) p) env in
  (* Solve a polymorphic signature's type variables against the types of the
     arguments actually supplied.  Without this a call to [List.map] comes back
     as [list 'b] whatever it was applied to, and [list 'b] disagrees with
     nothing -- so a [list any] flowing into a [list comp] passes unnoticed.
     First-order and first-solution-wins: the signature is a declaration's, so
     each variable occurs in argument position, and there is nothing to
     backtrack over. *)
  let rec unify_cty (p:cty) (a:cty) (acc:list (string & cty)) : ML (list (string & cty)) =
    match p, a with
    | TVar v, _ -> if acc |> List.existsb (fun (w, _) -> w = v) then acc else (v, a) :: acc
    | TArrow (p1, _, p2), TArrow (a1, _, a2) -> unify_cty p2 a2 (unify_cty p1 a1 acc)
    | TApp (n, ps), TApp (m, qs) ->
      if string_of_name n = string_of_name m && List.length ps = List.length qs
      then unify_ctys ps qs acc else acc
    | TTuple ps, TTuple qs ->
      if List.length ps = List.length qs then unify_ctys ps qs acc else acc
    | TBuf p1, TBuf a1
    | TRef (_, p1), TRef (_, a1)
    | TInline p1, TInline a1 -> unify_cty p1 a1 acc
    | _ -> acc
  and unify_ctys (ps qs : list cty) (acc:list (string & cty)) : ML (list (string & cty)) =
    match ps, qs with
    | p :: ps, q :: qs -> unify_ctys ps qs (unify_cty p q acc)
    | _ -> acc in
  let rec infer (env:cenv) (x:expr) : ML (option cty) =
    match x.e with
    | EVar v -> (match lookup env v with Some t -> t | None -> trust x.ty)
    | EQual (n, targs) ->
      (match sig_of n targs with Some t -> Some t | None -> trust x.ty)
    | ECast (_, t) | ECoerce (_, t) -> Some t
    | EApp (h, es) ->
      (match infer env h with
       | Some t ->
         (match peel_arrows (List.length es) t with
          | Some (ps, res) ->
            let sub =
              List.fold_left2 (fun acc p (e:expr) ->
                match infer env e with
                | Some a -> unify_cty p a acc
                | None -> acc) [] ps es in
            Some (subst_cty sub res)
          | None -> trust x.ty)
       | None -> trust x.ty)
    | EProj (e1, n, f) ->
      (match field_of (string_of_name n) (infer env e1) f with
       | Some t -> Some t
       | None -> trust x.ty)
    | ELet (v, t, e1, e2) -> infer (extend env v (binding env t e1)) e2
    | ESeq (_, b) -> infer env b
    (* A [match] is what projecting a method out of a runtime dictionary
       compiles to, and its own node type is [TAny] as often as not.  The
       branches know better: the scrutinee's type says what the pattern binds,
       and the body then says what the whole thing is.

       Only a branch that is itself a variable or a projection, and only the
       first one.  [infer] is called at every node of every declaration, so
       descending into a whole branch body would make it quadratic in a
       compiler full of nested matches; the dictionary projection this exists
       for is [| Mkc f -> f]. *)
    | EMatch (sc, (p, _, b) :: _) ->
      (match b.e with
       | EVar _ | EProj _ | EQual _ -> infer (bind_pat env (infer env sc) p) b
       | _ -> trust x.ty)
    | _ -> trust x.ty
  (* What a [let]-bound variable's type is.  The annotation is [Extract]'s and
     is not printed, so a [TAny] there is not a claim; the defining term is the
     better witness. *)
  and binding (env:cenv) (t:cty) (e1:expr) : ML (option cty) =
    match trust t with
    | Some t -> Some t
    | None -> infer env e1 in
  let first (a b : option cty) : option cty =
    match a with Some _ -> a | None -> b in
  (* Section 117.1.  A condition is not a branch: whatever its subject is, what
     is asked of it is that it be a [bool], and that is an expectation the
     traversal has at every one of these nodes and had been throwing away. *)
  let cond_ty : option cty = Some (TApp ({ ns = ["Prims"]; id = "bool"; spec = None }, [])) in
  (* Rewrite [x] so that every boundary inside it agrees, then coerce [x]
     itself if what it is meets what is expected of it. *)
  (* The nodes whose [go] hands the expectation straight to whatever produces
     their result.  Each of those results has already been coerced, so the node
     agrees with the expectation by construction, and asking again would put a
     second coercion around the [if] on top of the one inside each branch --
     the ML extraction's exact pathology. *)
  let pushes_down (x:expr) : ML bool =
    match x.e with
    | ELet _ | ESeq _ | EIf _ | EMatch _ | ETry _ -> true
    | _ -> false in
  (* Section 125.9.  A coercion computes nothing, so two in a row are one:
     [magic (magic e)] is [magic e] at every backend, a reinterpretation in C
     just as much as an [Obj.magic] in OCaml.  This pass is the last one to
     run, so nothing after it would fuse them -- and it meets its own output
     often enough to matter, since section 115 hands it a scrutinee that is
     already a coercion to [any].  An [ECast] is left alone: that one does
     compute. *)
  let coerce (x:expr) (t:cty) : expr =
    match x.e with
    | ECoerce (e1, _) -> mk (ECoerce (e1, t)) t x.eff
    | _ -> mk (ECoerce (x, t)) t x.eff in
  let rec check (env:cenv) (exp:option cty) (x:expr) : ML expr =
    let x = go env exp x in
    (* Every result position of such a node now has the expected type, so the
       node has it too.  A lifted lambda's result type is its body's. *)
    if Some? exp && pushes_down x then { x with ty = Some?.v exp } else
    match exp, infer env x with
    | Some e, Some t ->
      if cty_mismatch t e then coerce x e
      (* Cherry types a call by its head, and takes its result out of an
         [any] when the node says otherwise.  Here the head and the
         expectation agree, and the node's own type is a leftover: a method
         of a class with a higher-kinded [m], inlined at a dictionary that is
         not a constant, is a projection returning [any] where the call it
         replaced returned [m b] at a known [m]. *)
      else if Options.custard_cherry () && EApp? x.e && cty_mismatch x.ty e
      then { x with ty = e }
      else x
    | Some TAny, None -> if concrete_shape x then coerce x TAny else x
    (* [infer] declined, which for a compound type containing a [TAny] is what
       [trust] always does -- but the node's own type is still [Extract]'s
       answer, and when it disagrees with the expectation in a way [TAny]
       cannot explain away, the disagreement is real.  [ASN1.Spec.Sequence] is
       the case: [tot_weaken<tuple2<any,any>>] returns a parser of
       [tuple2<any,any>] into a position declared to parse [any], and the
       target -- which infers a generic [tot_weaken]'s type variable from its
       argument rather than taking Custard's word for it -- then has two
       incompatible types for one expression.  A node whose type is itself
       [TAny] says nothing and is left alone. *)
    | Some e, None ->
      if not (TAny? x.ty) && cty_mismatch x.ty e then coerce x e
      (* A value built in place and typed [TAny] -- a constructor out of an
         inlined polymorphic [return], say -- is built at whatever type its
         position wants; left at [TAny] under a parent that now has that type
         (see above), Cherry would take it out of an [any] it was never put
         into. *)
      else if TAny? x.ty && not (has_any e) &&
              (match x.e with ECtor _ | ERecord _ | ETuple _ | EConst _ -> true | _ -> false)
      then { x with ty = e }
      else x
    | _ -> x
  and go (env:cenv) (exp:option cty) (x:expr) : ML expr =
    let same (e':expr') : expr = { x with e = e' } in
    match x.e with
    (* Cherry reads a variable's representation off its node, which is not
       always its binder's: inlining [fun_a x s], for a [fun_a] that returns
       its first argument, leaves an [x] of type [any] typed as the call was.
       Its coercion out of [any] would then be mistaken for a no-op. *)
    | EVar v when Options.custard_cherry () ->
      (match lookup env v with
       | Some (Some TAny) -> { x with ty = TAny }
       | _ -> x)
    | EConst _ | EVar _ | EQual _ | EAny | EAbort _ | EUnreachable _ -> x
    | ECast (e1, t) -> same (ECast (go env None e1, t))
    | ECoerce (e1, t) -> same (ECoerce (go env None e1, t))
    (* A comparison's operands all have the one type, so an operand of unknown
       representation is a boundary against whichever of them *is* known.
       Nothing else says so: an operator has no declaration to push an
       expectation down from, and without this a [Mkdtuple3]'s second field --
       [any], the type being realized and its fields not Custard's to name --
       is compared against a constructor of the type it really has. *)
    | EOp (o, es) when (match o.po_op with
                        | Eq | Neq | Lt | Lte | Gt | Gte -> true
                        | _ -> false) ->
      let es = es |> List.map (go env None) in
      let ts = es |> List.map (infer env) in
      let known = ts |> List.tryFind (fun t -> match t with
                                               | Some c -> not (TAny? c)
                                               | None -> false) in
      (match known with
       | Some (Some c) ->
         same (EOp (o, List.map2 (fun t (e:expr) ->
           match t with
           | Some TAny -> coerce e c
           | _ -> e) ts es))
       | _ -> same (EOp (o, es)))
    | EOp (o, es) -> same (EOp (o, es |> List.map (go env None)))
    | EWhile (c, b) -> same (EWhile (check env cond_ty c, go env None b))
    | ERaise e1 -> same (ERaise (check env (Some TExn) e1))
    | ESeq (a, b) -> same (ESeq (go env None a, check env exp b))
    | ELet (v, t, e1, e2) ->
      let e1 = check env (trust t) e1 in
      let b = binding env t e1 in
      (* Section 30.7, for a local binding.  The annotation is a copy of the
         callee's declared result type, taken when the body was extracted and
         so from before `narrow_rets' recovered it; the inference here has the
         later answer.  Left alone it is the annotation that reaches the
         backend, and a `void *' local is the one place the recovered type
         would still be thrown away. *)
      let t = (match b with
               | Some bt when has_any t && not (has_any bt) -> bt
               | _ -> t) in
      same (ELet (v, t, e1, check (extend env v b) exp e2))
    | EIf (c, a, b) ->
      (* One expectation for both branches, so that a coercion goes on the one
         that needs it rather than on the [if]. *)
      let exp = first exp (first (infer env a) (infer env b)) in
      same (EIf (check env cond_ty c, check env exp a, check env exp b))
    | ETuple es ->
      let ts = (match exp with
                | Some (TTuple ts) when List.length ts = List.length es -> ts |> List.map Some
                | _ -> es |> List.map (fun _ -> None)) in
      same (ETuple (List.map2 (check env) ts es))
    | EFun (bs, body) ->
      (* The expectation, when there is one, is what the binders are; a lambda
         binder is not annotated in the output, so its own [b_ty] is only a
         hint.

         Section 126.6.  With one exception, and it is the case that matters.
         [trust] answers [None] for anything containing a [TAny], because a
         [TAny] inside a compound type usually means [Extract] did not work the
         type out rather than that the value has no representation.  A binder
         whose type is *exactly* [TAny] is not that: it is the [x : arg_type a]
         of a type-level match, and [Extract] is saying what it means.  Throwing
         that away left every use of [x] uncoerced -- and a lambda binder is
         unannotated, so the target then infers its type from the first use and
         rejects the second. *)
      let hint (b:binder) : ML (option cty) =
        if TAny? b.b_ty then Some TAny else trust b.b_ty in
      (* An expected [TAny] parameter does not override a binder whose own
         type is trusted: the lambda is then coerced as a whole (the [check]
         around this node sees its type disagree), and the backends that
         print the binder -- Cherry -- print that type, so the body has to
         agree with it.  Taking [TAny] here instead coerced each use of the
         binder out of [any] that was never put into it. *)
      let param (b:binder) (p:cty) : ML (option cty) =
        match p, trust b.b_ty with
        | TAny, Some t -> Some t
        | _ -> Some p in
      let ps, res =
        (match exp with
         | Some t ->
           (match peel_arrows (List.length bs) t with
            | Some (ps, res) -> (List.map2 param bs ps, Some res)
            | None -> (bs |> List.map hint, None))
         | None -> (bs |> List.map hint, None)) in
      let env = List.fold_left (fun env ((b:binder), t) -> extend env b.b_name t)
                               env (List.zip bs ps) in
      (* The lambda returns what its body does once checked: the body may
         have been coerced to the expected result.  Left at its old result
         type, the lambda disagrees with the expectation and is coerced as a
         whole as well, and Cherry's adapter then takes the body's [any] out
         at the old type it was never at. *)
      let rec with_res (n:int) (t:cty) (r:cty) : option cty =
        if n = 0 then Some r else
        match t with
        | TArrow (a, f, b) ->
          (match with_res (n - 1) b r with
           | Some b -> Some (TArrow (a, f, b))
           | None -> None)
        | _ -> None in
      let body = check env res body in
      let ty = (match with_res (List.length bs) x.ty body.ty with
                | Some t -> t
                | None -> x.ty) in
      { x with e = EFun (bs, body); ty = ty }
    | EApp (h, es) ->
      (match infer env h with
       | Some t ->
         (match peel_arrows (List.length es) t with
          | Some (ps, _) ->
            same (EApp (go env None h, List.map2 (fun p e -> check env (Some p) e) ps es))
          | None ->
            (* The head says nothing about its arguments, so the arguments say
               what the head must be.  One coercion, on the head. *)
            let es = es |> List.map (go env None) in
            let ts = es |> List.map (infer env) in
            let want =
              (match exp with
               | Some r when ts |> List.for_all Some? ->
                 Some (arrows (ts |> List.map (fun t -> match t with Some t -> t | None -> TAny)) r)
               | _ -> None) in
            (match want with
             | Some _ -> same (EApp (check env want h, es))
             | None ->
               (* Nothing says what the head should be, but if what it *is* is
                  [any] then it cannot be applied at all as it stands -- a
                  value of no representation is not a function.  A coercion
                  hands the target back a type it can infer from the
                  arguments.  This is a field of a realized dependent tuple,
                  whose parameters Custard cannot name (section 5.4). *)
               let h = go env None h in
               (match infer env h with
                | Some TAny -> same (EApp (coerce h TAny, es))
                (* Section 126.6.  The head is a function, but of fewer
                   arguments than it is being given, and what it returns after
                   those is [TAny] -- the rest of the application is hiding
                   inside a value of no representation.  That is well-typed
                   here and not in the target, which counts arrows.  One
                   coercion on the head lets the target infer the whole arrow
                   from the arguments, which is what it does for the same call
                   written at the top level. *)
                | Some t when over_applied (List.length es) t ->
                  same (EApp (coerce h TAny, es))
                | _ -> same (EApp (h, es)))))
       (* The head's own type is not worked out well enough to retype the
          call, but a parameter it declares [TAny] is a boundary all the same:
          a coercion *to* [TAny] is well-typed whatever the argument turns out
          to be, and without one the argument's own type escapes into a
          position that has none.  This is the method of a class over a type
          constructor reached through a runtime dictionary (section 5.4): the
          head is the [match] that projects it, so nothing but its own node
          type says anything.

          The converse boundary is a parameter the head declares with a real
          type, given an argument that has none: the second component of a
          dependent pair is realized as [any] -- its type mentions the first --
          so [dsnd r] read out of a local closure's result is an [any] flowing
          into a [comp] parameter.  Its type is untrusted as a whole, but each
          parameter that mentions no [any] is still the best claim there is
          about that position, and coercing to it is what the target needs. *)
       | None ->
         let ps = (match peel_arrows (List.length es) h.ty with
                   | Some (ps, _) -> ps |> List.map (fun p -> if TAny? p then Some TAny
                                                              else if has_any p then None
                                                              else Some p)
                   | None -> es |> List.map (fun _ -> None)) in
         let es = List.map2 (fun p e -> check env p e) ps es in
         (* Section 126.6.  The head's own type says nothing, but the call
            still stands where something is expected, and the arguments still
            say what they are.  Dropping the expectation here loses it for the
            whole of the head -- and the head is a lambda often enough (a
            [let] that [Simplify] turned back into a redex) that the body then
            gets retyped against itself and no coercion is ever considered.
            Rebuilding the arrow the head must have is what the [peel_arrows]
            failure above already does; it is no less right when the head's
            type was untrusted from the start. *)
         let ts = es |> List.map (infer env) in
         let want =
           (match exp with
            | Some r when ts |> List.for_all Some? ->
              Some (arrows (ts |> List.map (fun t -> match t with Some t -> t | None -> TAny)) r)
            | _ -> None) in
         (match want with
          | Some _ -> same (EApp (check env want h, es))
          | None -> same (EApp (go env None h, es))))
    | ECtor (n, es) ->
      let fs = fields_of (string_of_name n) (first exp (trust x.ty)) in
      if List.length fs = List.length es
      then same (ECtor (n, List.map2 (fun (_, t) e -> check env (Some t) e) fs es))
      else same (ECtor (n, es |> List.map (go env None)))
    | ERecord (n, fs) ->
      let owner = first exp (trust x.ty) in
      same (ERecord (n, fs |> List.map (fun (f, e) ->
        (f, check env (field_of (string_of_name n) owner f) e))))
    (* A value known to have no representation cannot be taken apart until it
       has one.  The guard is [TAny] exactly: [list Obj.t] is matched and
       projected perfectly well as it stands. *)
    | EProj (e1, n, f) ->
      let e1 = go env None e1 in
      (match infer env e1, owner_of (string_of_name n) with
       | Some TAny, Some t -> same (EProj (coerce e1 t, n, f))
       | _ -> same (EProj (e1, n, f)))
    | EDiscrim (e1, n) ->
      let e1 = go env None e1 in
      (match infer env e1, owner_of (string_of_name n) with
       | Some TAny, Some t -> same (EDiscrim (coerce e1 t, n))
       | _ -> same (EDiscrim (e1, n)))
    | EMatch (sc, brs) ->
      let sc = go env None sc in
      let sc = (match infer env sc, scrutinee_of brs with
                | Some TAny, Some t -> coerce sc t
                | _ -> sc) in
      let st = infer env sc in
      let exp = first exp (branches_ty env brs) in
      same (EMatch (sc, brs |> List.map (check_branch env st exp)))
    | ETry (e1, brs) ->
      let exp = first exp (first (infer env e1) (branches_ty env brs)) in
      same (ETry (check env exp e1, brs |> List.map (check_branch env None exp)))
  and check_branch (env:cenv) (sc:option cty) (exp:option cty) (br:branch) : ML branch =
    let p, g, b = br in
    let env = bind_pat env sc p in
    (p, (match g with Some g -> Some (go env None g) | None -> None), check env exp b)
  and branches_ty (env:cenv) (brs:list branch) : ML (option cty) =
    match brs with
    | [] -> None
    | (p, _, b) :: brs -> first (infer (bind_pat env None p) b) (branches_ty env brs) in
  prog |> List.map (fun d ->
    match d with
    | DLet dl ->
      (* A top-level binder and result *are* printed, so a [TAny] in one of
         them is a claim: the value really is an [Obj.t] there. *)
      let env : cenv = HashTable.create 20 in
      dl.dl_binders |> List.iter (fun (b:binder) -> HashTable.add env b.b_name (Some b.b_ty));
      DLet { dl with dl_body = check env (Some dl.dl_ret) dl.dl_body }
    | d -> d)

(* Section 19.12.  A lambda in a value position, lifted to a top level.

   C has no closures, so a lambda reaching the direct backend is rejected --
   and that is right only when the lambda *captures* something.  A closed one
   is a function that happens not to have been given a name, and giving it one
   is the whole of the fix: the address of a top-level function is a value C
   is perfectly happy to store in a struct or pass as an argument.  It is also
   exactly the model the karamel path already produces for this code, a struct
   of pointers to named functions and no closures anywhere.

   These are not written by anyone.  They come from an [inline_for_extraction]
   record of thunks -- [val cbor_det_share () : share_t ...] -- whose fields
   beta-reduce to bare lambdas when the record is built.  In EverParse's CDDL
   layer, eleven of one record's forty fields are of this shape and every one
   of them is closed.

   Free *type* variables are not an obstacle: the lifted declaration takes the
   enclosing one's type parameters and the reference instantiates them, which
   costs nothing where there are none (the direct backend, which is the only
   caller) and stays correct where there are.

   Only for [--codegen C].  OCaml has closures and karamel has its own
   treatment, so lifting there would churn the output to no purpose. *)
let lift_lambdas (prog:program) : ML program =
  (* Free term variables, minus the ones bound on the way in.  Unlike
     [occurs] this has to track binders, because the question is whether the
     lambda is closed and a name it binds itself does not count. *)
  let rec fvs (bound:list string) (x:expr) : ML (list string) =
    let l (es:list expr) : ML (list string) = List.collect (fvs bound) es in
    match x.e with
    | EVar v -> if List.mem v bound then [] else [v]
    (* The four binding forms, and then everything that binds nothing. *)
    | ELet (v, _, e1, e2) -> fvs bound e1 @ fvs (v :: bound) e2
    | EFun (bs, b) -> fvs (List.map (fun (b:binder) -> b.b_name) bs @ bound) b
    | EMatch (sc, brs) -> fvs bound sc @ List.collect (fvs_branch bound) brs
    | ETry (a, brs) -> fvs bound a @ List.collect (fvs_branch bound) brs
    | _ -> l (children x)
  and fvs_branch (bound:list string) (br:branch) : ML (list string) =
    let p, g, b = br in
    let bound = pat_vars p @ bound in
    (match g with Some g -> fvs bound g | None -> []) @ fvs bound b
  and pat_vars (p:pat) : ML (list string) =
    match p with
    | PWild | PConst _ -> []
    | PVar v -> [v]
    | PCtor (_, ps) -> List.collect pat_vars ps
    | PTuple ps -> List.collect pat_vars ps
    (* Every disjunct binds the same names, so the first would do; collecting
       all of them costs nothing and does not depend on that being true.
       Reachable before [PrintC] gets to refuse the disjunction (section 49.1):
       this pass runs first, so leaving the case out turned a named error 368
       into an OCaml [Match_failure]. *)
    | POr ps -> List.collect pat_vars ps
    | PRecord (_, fs) -> List.collect pat_vars (List.map snd fs) in
  let taken : HashTable.t string bool = HashTable.create 100 in
  prog |> List.iter (fun d ->
    match d with
    | DLet d -> HashTable.add taken (string_of_name d.dl_name) true
    | DType d -> HashTable.add taken (string_of_name d.dt_name) true
    | DExternal d -> HashTable.add taken (string_of_name d.dx_name) true
    | DExn d -> HashTable.add taken (string_of_name d.de_name) true
    | DModule d -> HashTable.add taken (string_of_name d.dm_name) true);
  let lifted : ref (list decl) = mk_ref [] in
  (* Section 136.  What a closure's code is checked against: an abbreviation
     of an arrow, which is how a boxed function's type is usually written,
     has to be seen through to count its parameters. *)
  let abbrevs : HashTable.t string cty = HashTable.create 50 in
  with_imports prog |> List.iter (fun d ->
    match d with
    | DType { dt_name; dt_params = []; dt_body = TAbbrev c } ->
      HashTable.add abbrevs (string_of_name dt_name) c
    | _ -> ());
  let rec unfold_ty (fuel:int) (c:cty) : ML cty =
    match c with
    | TApp (n, []) when fuel > 0 ->
      (match HashTable.try_find abbrevs (string_of_name n) with
       | Some c' -> unfold_ty (fuel - 1) c'
       | None -> c)
    | _ -> c in
  let arities = decl_arity (with_imports prog) in
  let is_closure_call (e:expr) : bool =
    match e.e with
    | EOp ({ po_op = ClosureCall }, [c]) ->
      (match c.e with
       | EVar _ -> true
       | ECoerce ({ e = EVar _ }, _) -> true
       | _ -> false)
    | _ -> false in
  (* One declaration at a time, so that a lifted function is emitted next to
     the definition it came out of and the names stay readable. *)
  let go_decl (dl:dlet) : ML dlet =
    let n = mk_ref 0 in
    let fresh_name_sfx (sfx:string) : ML name =
      let pick (i:int) : ML string =
        dl.dl_name.id ^ sfx ^ (if i = 0 then "" else "_" ^ show i) in
      let rec first (i:int) : ML name =
        let cand = { dl.dl_name with id = pick i } in
        if Some? (HashTable.try_find taken (string_of_name cand))
        then first (i + 1)
        else (HashTable.add taken (string_of_name cand) true; cand) in
      let r = first !n in
      n := !n + 1; r in
    let fresh_name () : ML name = fresh_name_sfx "__lam" in
    let rec go (x:expr) : ML expr =
      let same (e':expr') : expr = { x with e = e' } in
      match x.e with
      | EOp (po, [f]) when ClosureNew? po.po_op -> closure_new x po f
      (* Section 136.  A Pulse local [fn] reaches here let-bound, and boxing
         it boxes the function the binding names: each [alloc] of it gets
         its own copy, with its own binders, so that it is converted like a
         lambda written in place.  The binding stays if anything else uses
         it. *)
      | ELet (v, t, rhs, rest) when (EFun? rhs.e || EQual? rhs.e) ->
        let hit = mk_ref false in
        let rec put (y:expr) : ML expr =
          match y.e with
          | EOp (po, [{ e = EVar u }]) when ClosureNew? po.po_op && u = v ->
            hit := true;
            { y with e = EOp (po, [sub (HashTable.create 4) rhs]) }
          | _ -> map_children put y in
        let rest = put rest in
        if !hit && not (occurs v rest) then go rest
        else same (ELet (v, t, go rhs, go rest))
      (* The boxed function is only ever applied: substituting [call c] for
         the variable that names it puts it at the head of each application,
         which is the one place the C backend can compile it (as an indirect
         call through [c]). *)
      | ELet (v, _, rhs, rest) when is_closure_call rhs ->
        let rec put (y:expr) : ML expr =
          match y.e with
          | EVar u when u = v -> rhs
          | _ -> map_children put y in
        go (put rest)
      | EFun (bs, body) ->
        let body = go body in
        let bound = List.map (fun (b:binder) -> b.b_name) bs in
        if Cons? (fvs bound body)
        then same (EFun (bs, body))
        else
          let nm = fresh_name () in
          lifted := DLet { dl_name = nm; dl_typars = dl.dl_typars;
                           dl_binders = bs; dl_ret = body.ty;
                           dl_eff = body.eff; dl_body = body;
                           dl_flags = [] } :: !lifted;
          { x with e = EQual (nm, dl.dl_typars |> List.map (fun v -> TVar v)) }
      | _ -> map_children go x
    (* Section 136.  [Pulse.Lib.Closure.alloc f]: [f] becomes a top-level
       function taking what it captures first and then every parameter of
       its arrow, and the node becomes [ClosureNew (code :: captures)].  An
       [f] that is not a lambda is eta-expanded first, so that one shape
       covers a named function, a function pointer and a partial
       application; an [f] that has to be evaluated is evaluated once, here,
       and its value captured. *)
    and closure_new (x:expr) (po:prim_op) (f:expr) : ML expr =
      let pre, f =
        match f.e with
        | EFun _ | EVar _ | EQual _ -> None, f
        | _ ->
          let v = rename "clo_fn" in
          Some (v, go f), mk (EVar v) f.ty E_Pure in
      let rec flatten (bs:list binder) (b:expr) : ML (list binder & expr) =
        match b.e with
        | EFun (bs', b') -> flatten (bs @ bs') b'
        | _ -> (bs, b) in
      let bs, body =
        match f.e with
        | EFun (bs, b) -> flatten bs b
        | _ -> [], f in
      let body = go body in
      (* The parameters the body does not take yet, off the boxed type. *)
      let rec peel (k:int) (t:cty) : ML (option cty) =
        if k <= 0 then Some t
        else match unfold_ty 50 t with
             | TArrow (_, _, r) -> peel (k - 1) r
             | _ -> None in
      let rest = match peel (List.length bs) f.ty with
                 | Some t -> t
                 | None -> body.ty in
      let app1 (h:expr) (a:expr) (t:cty) (e:eff) : ML expr =
        match h.e with
        | EApp (hd, args)
            when (match hd.e with
                  | EQual (g, _) ->
                    (match HashTable.try_find arities (string_of_name g) with
                     | Some k -> k > List.length args
                     | None -> false)
                  | _ -> false) ->
          mk (EApp (hd, args @ [a])) t e
        | _ -> mk (EApp (h, [a])) t e in
      let rec extend (bs:list binder) (body:expr) (t:cty) (ef:eff)
        : ML (list binder & expr & cty & eff) =
        match unfold_ty 50 t with
        | TArrow (a, e, r) ->
          let v = rename "clo_arg" in
          extend (bs @ [{ b_name = v; b_ty = a }])
                 (app1 body (mk (EVar v) a E_Pure) r e) r e
        | _ -> (bs, body, t, ef) in
      let bs, body, ret, ef =
        if Nil? bs then extend [] body rest E_Pure
        else
          (* A lambda whose body is itself a function takes the rest of its
             parameters the same way. *)
          extend bs body rest body.eff in
      let ef = if Nil? bs then ef else join_eff ef body.eff in
      if Nil? bs then
        E.raise_error0 E.Error_CustardNoCRepresentation [
          text ("Custard: Pulse.Lib.Closure.alloc in " ^ string_of_name dl.dl_name ^
                " boxes a value of type " ^ show f.ty ^ ", which is not a function.");
          text "Under --codegen C a closure is a code pointer and an environment,                 so what it boxes has to be a function: box a thunk instead." ];
      (* What the code captures, each once, in order of first occurrence. *)
      let tys : HashTable.t string cty = HashTable.create 8 in
      let rec note (e:expr) : ML unit =
        (match e.e with
         | EVar v when None? (HashTable.try_find tys v) -> HashTable.add tys v e.ty
         | _ -> ());
        iter_children note e in
      note body;
      let seen : HashTable.t string bool = HashTable.create 8 in
      let caps =
        fvs (List.map (fun (b:binder) -> b.b_name) bs) body
        |> List.filter (fun v ->
             if Some? (HashTable.try_find seen v) then false
             else (HashTable.add seen v true; true))
        |> List.map (fun v ->
             { b_name = v;
               b_ty = (match HashTable.try_find tys v with Some t -> t | None -> TAny) }) in
      let nm = fresh_name_sfx "__clo" in
      lifted := DLet { dl_name = nm; dl_typars = dl.dl_typars;
                       dl_binders = caps @ bs; dl_ret = ret;
                       dl_eff = ef; dl_body = body;
                       dl_flags = [] } :: !lifted;
      let code_ty =
        arrows (List.map (fun (b:binder) -> b.b_ty) (caps @ bs)) ret in
      let code = mk (EQual (nm, dl.dl_typars |> List.map (fun v -> TVar v))) code_ty E_Pure in
      let r = { x with e = EOp (po, code :: List.map (fun (b:binder) ->
                                         mk (EVar b.b_name) b.b_ty E_Pure) caps) } in
      match pre with
      | None -> r
      | Some (v, fe) -> { x with e = ELet (v, fe.ty, fe, r);
                                 eff = join_eff fe.eff x.eff } in
    { dl with dl_body = go dl.dl_body } in
  (* A lifted function is emitted *before* the definition that refers to it,
     which is what the C backend's forward declarations expect and what keeps
     the [scc] pass from seeing a use ahead of its definition. *)
  prog |> List.collect (fun d ->
    match d with
    | DLet dl ->
      lifted := [];
      let dl = go_decl dl in
      List.rev !lifted @ [DLet dl]
    | d -> [d])

(* Section 30.7.  A declared result type of [TAny] is not a claim that the
   value has no representation; it is [Extract] reporting that it could not
   work one out.  The commonest cause is a record with a [Type0] field: the
   field erases, and a record that collapses to a sibling field *of* that type
   (section 5.2) collapses to something with no name left.  A specialized
   definition's *body*, though, is a concrete value, and by the time [records]
   has run its type is ground -- so where the declaration lost the answer and
   the body has it, the body wins.

   This has to run late, after [records], because that is the pass that turns
   the collapsed record into the field's own type; and it has to iterate,
   because a definition may return nothing more than a call to another one
   whose type is being recovered in the same fixpoint.  In the CDDL bundles
   this chain is as deep as the grammar derivation.

   Only the *declarations* are rewritten.  [coerce_prog] re-derives every
   [EQual]'s type from the signature rather than the node it sits in, so
   narrowing a signature is enough for the uses to follow, and the coercions
   that stood between them disappear on their own because the two sides now
   agree. *)
let narrow_rets (prog:program) : ML program =
  let rec has_any (c:cty) : ML bool =
    match c with
    | TAny -> true
    | TArrow (a, _, b) -> has_any a || has_any b
    | TApp (_, args) -> args |> List.existsb has_any
    | TTuple cs -> cs |> List.existsb has_any
    | TBuf c | TRef (_, c) | TInline c -> has_any c
    | TVar _ | TInt _ | TFloat _ | TUnit | TExn | TConst _ -> false in
  (* Name -> the whole type, arguments included, so that a use of a name in
     head position can be peeled the same way [coerce_prog] peels it. *)
  let tbl : HashTable.t string cty = HashTable.create 100 in
  let full (dl:dlet) (r:cty) : ML cty =
    arrows (dl.dl_binders |> List.map (fun (b:binder) -> b.b_ty)) r in
  prog |> List.iter (fun d ->
    match d with
    | DLet dl when Nil? dl.dl_typars ->
      HashTable.add tbl (string_of_name dl.dl_name) (full dl dl.dl_ret)
    | _ -> ());
  (* What the body says it returns.  A bare name and a saturated call are the
     two shapes that carry the answer forward from another definition; a
     coercion to [TAny] is exactly the artefact this pass exists to undo, so it
     is looked through rather than believed. *)
  let rec body_ty (x:expr) : ML cty =
    match x.e with
    | ECoerce (e1, TAny) -> body_ty e1
    | EQual (n, []) ->
      (match HashTable.try_find tbl (string_of_name n) with
       | Some t when not (has_any t) -> t
       | _ -> x.ty)
    | EApp ({ e = EQual (n, []) }, es) ->
      (match HashTable.try_find tbl (string_of_name n) with
       | Some t ->
         (match peel_arrows (List.length es) t with
          | Some (_, res) when not (has_any res) -> res
          | _ -> x.ty)
       | None -> x.ty)
    | _ -> x.ty in
  let changed = mk_ref false in
  let round () : ML unit =
    prog |> List.iter (fun d ->
      match d with
      | DLet dl when Nil? dl.dl_typars && has_any dl.dl_ret ->
        let key = string_of_name dl.dl_name in
        let cur = (match HashTable.try_find tbl key with
                   | Some t -> (match peel_arrows (List.length dl.dl_binders) t with
                                | Some (_, r) -> r
                                | None -> dl.dl_ret)
                   | None -> dl.dl_ret) in
        if has_any cur
        then (let r = body_ty dl.dl_body in
              if not (has_any r)
              then (HashTable.add tbl key (full dl r); changed := true))
      | _ -> ()) in
  (* Bounded rather than run to exhaustion: each round can only replace a
     [TAny] by a ground type, so it converges, but a bound costs nothing and
     keeps a malformed program from turning into a hang. *)
  let rec loop (n:int) : ML unit =
    if n <= 0 then ()
    else (changed := false; round ();
          if !changed then loop (n - 1)) in
  loop 20;
  prog |> List.map (fun d ->
    match d with
    | DLet dl when Nil? dl.dl_typars && has_any dl.dl_ret ->
      (match HashTable.try_find tbl (string_of_name dl.dl_name) with
       | Some t ->
         (match peel_arrows (List.length dl.dl_binders) t with
          | Some (_, r) when not (has_any r) -> DLet { dl with dl_ret = r }
          | _ -> d)
       | None -> d)
    | d -> d)

(* -------------------------------------------------------------------- *)
(* Section 76.  Constants in a global's initializer                     *)
(* -------------------------------------------------------------------- *)

(* A parameterless definition whose value is known at translation time is
   still, in the IR, a definition like any other -- and a reference to it is a
   reference to a *variable*.  C does not accept one of those where an object
   with static storage duration is being initialized, so a global whose body
   names another global has to be set up at run time instead, in
   [custard_init_globals] (section 27).

   That is what a type class costs.  A class with a value method,

     class foo (t: Type0) = { bar: UInt32.t }

   specializes to a parameterless definition per instance, and every
   definition that reads the method is another one; none of them has an
   argument, so a chain of them becomes a chain of globals, each initialized
   from the one before, and all of it runs before [main] to compute numbers
   the compiler could have folded.  Reported from the field, on exactly this
   shape.

   The fix is to substitute: a use of a constant global inside *another
   global's initializer* is replaced by the constant itself, after which C can
   fold the arithmetic and the whole chain is initialized where it is
   declared.  Only inside another initializer, because that is the position
   where a variable is not allowed; a function body may name whichever global
   it likes and reads better for it.

   The substituted-from declaration usually becomes unreachable, which is why
   this runs before [dce] -- leaving it would be worse than not substituting,
   since an unreferenced [static] is a [-Wunused-variable] error under the
   [-Werror] the generated C is compiled with.  A [Root] is kept by [dce] and
   is not [static], so it does not have that problem. *)

(* The shape C accepts as a constant expression, as the IR spells it: a
   literal, a conversion of one, and pure arithmetic over those.  The
   backend's own test ([PrintC.static_init]) is narrower still and has the
   final say; this one only decides what is worth substituting, so being
   slightly generous costs a substitution that does not pay off rather than a
   program that does not compile.

   Deliberately not the buffer operations.  [BufLit] is an initializer and not
   an expression (section 71), and everything else in that group either reads
   or allocates. *)
let rec const_shape (x:expr) : ML bool =
  match x.e with
  | EConst _ -> true
  | ECast (e1, _) | ECoerce (e1, _) -> const_shape e1
  | EOp (o, es) ->
    (match o.po_op with
     | Add | AddW | Sub | SubW | Mult | MultW | Div | DivW | Mod
     | BOr | BAnd | BXor | BShiftL | BShiftR | BNot
     | Eq | Neq | Lt | Lte | Gt | Gte | And | Or | Not ->
       (* Floats are left out for now: a narrow one is a call rather than an
          operator in C, and a wide one is only reachable through the same
          sites, so there is nothing here to gain by telling them apart. *)
       (match o.po_ty with
        | Some (PFloat _) -> false
        | _ -> es |> List.for_all const_shape)
     | _ -> false)
  | _ -> false

let const_globals (prog:program) : ML program =
  (* Filled in program order, which is dependency order by the time this runs
     ([scc] has not reordered anything yet, and extraction emits a definition
     before its users): a global can only name one already in the table, so
     the substituted bodies are already fully substituted and no fixpoint is
     needed. *)
  let tbl : HashTable.t string expr = HashTable.create 50 in
  let rec subst (x:expr) : ML expr =
    match x.e with
    | EQual (n, []) ->
      (match HashTable.try_find tbl (string_of_name n) with Some e -> e | None -> x)
    | ECast (e1, c) -> { x with e = ECast (subst e1, c) }
    | ECoerce (e1, c) -> { x with e = ECoerce (subst e1, c) }
    | EOp (o, es) -> { x with e = EOp (o, es |> List.map subst) }
    | _ -> x in
  prog |> List.map (fun d ->
    match d with
    (* Not a [@@ CMacro ] definition (section 68).  Its whole purpose is that
       the *name* survives into the generated C -- a consumer's [#if] is
       written against it -- and a macro is already a constant expression
       wherever it appears, so there is nothing to gain by expanding it and a
       header's contract to lose. *)
    | DLet dl when Nil? dl.dl_binders && Nil? dl.dl_typars &&
                   None? (imported_unit d) &&
                   not (dl.dl_flags |> List.existsb CMacro?) ->
      let body = subst dl.dl_body in
      if const_shape body
      then (HashTable.add tbl (string_of_name dl.dl_name) body;
            DLet { dl with dl_body = body })
      else DLet { dl with dl_body = body }
    | d -> d)

let run (imports:list decl) (vd:verdicts) (prog:program) : ML program =
  let pass (n:string) (f : program -> ML program) (p:program) : ML program =
    Prof.timed ("s." ^ n) (fun () -> f p) in
  imported_types := imports;
  (* Section 104.  Before everything, because [simpl] reads it. *)
  record_ctor_tables (with_imports prog);
  (* First, because every pass below reads a constructor's arity. *)
  let prog = pass "eta_ctors" (eta_ctors vd) prog in
  let prog = pass "eta_reduce" eta_reduce_decls prog in
  let prog = pass "inline" inline_decls prog in
  let prog = pass "reduce" (fun prog ->
    forwarders := forwarder_table prog; reduce_decls prog) prog in
  (* Before [depat]: dropping a branch can leave a match with a single
     irrefutable one, which is exactly what [depat] removes entirely. *)
  let prog = pass "prune" prune_decls prog in
  let prog = pass "depat" (depat_decls vd) prog in
  (* After [depat]: a field of the record being inlined is read with an
     [EProj] only once [depat] has run, and that is what tells the pass a
     reconstructed value will never actually be built.  Neither this pass nor
     [records] decides anything any more -- both only apply a verdict the
     layout analysis already reached (section 5.5) -- so where they sit in the
     pipeline is a question of code quality alone.

     [inline_fields] before [records]: a plan is expressed in terms of the
     constructor holding the field, which is exactly what [records] removes. *)
  let prog = pass "inline_fields" (inline_fields vd) prog in
  let prog = pass "unbuild" unbuild_decls prog in
  let simpl_all (prog:program) : ML program = prog |> List.map (fun d ->
    match d with
    | DLet dl -> DLet { dl with dl_body = simpl dl.dl_body }
    | d -> d) in
  let prog = pass "simpl" simpl_all prog in
  (* Section 105.1.  An identity function is only recognizable once [simpl]
     has run, because section 104 is what makes one out of a record update
     whose field was ghost -- so the pass that would have inlined it has
     already gone by.  Rather than move [inline], which every other rewrite
     between here and there is positioned against, run it again: it is the
     same pass over a program in which more declarations qualify.

     Then [simpl] again, because the point of removing those calls is the
     match sitting above them, which becomes the identity only once its
     branches rebuild from their own pattern variables.  Both are skipped
     outright when nothing qualifies, which is the ordinary case -- an
     identity function is not something anyone writes on purpose. *)
  let prog =
    if prog |> List.existsb (fun d -> match d with
                                      | DLet dl -> inlined_unasked dl
                                      | _ -> false)
    then let prog = pass "inline_ids" inline_decls prog in
         pass "simpl_ids" simpl_all prog
    else prog in
  (* After every pass that can leave a definition eta-short, and before [dce],
     which reads the final call graph. *)
  let prog = pass "eta_expand" eta_expand_decls prog in
  let prog = pass "eta_rename" eta_rename_decls prog in
  (* A forwarding wrapper that was eta-short until now, [let cmp =
     string_compare] or [let compare s1 = cherry_str_compare s1], is one only
     after [eta_expand]. *)
  let prog =
    if prog |> List.existsb (fun d -> match d with
                                      | DLet dl -> is_wrapper dl
                                      | _ -> false)
    then pass "inline_wrappers" inline_decls prog
    else prog in
  let prog = pass "flatten_apps" flatten_apps prog in
  (* Before [dce], which reads the final call graph and would otherwise drop
     every lifted function as unreachable, and before [scc], which orders
     them. *)
  let prog = if Options.codegen_c ()
             then pass "lift_lambdas" lift_lambdas prog else prog in
  (* Section 76.  Before [dce], which is what removes the declaration a
     substituted constant made unreachable. *)
  let prog = pass "const_globals" const_globals prog in
  (* Last: a coercion is inserted where two types disagree, so every pass that
     can change a type has to have run.  Nothing below it may rewrite a term. *)
  let prog = pass "dce" dce prog in
  (* Immediately after [dce], which is what can remove the declaration a
     reference needs, and before the passes that rewrite bodies -- a dangling
     name reported against the term the user's rule built is more use than one
     reported against a coerced, record-collapsed descendant of it. *)
  let prog = pass "check_resolved" check_resolved prog in
  (* After [dce], because a prologue on a declaration nothing reaches is
     noise, and because the call graph this reads is the one [dce] just
     computed.  It copies the functions a seed reaches (section 51.5), so
     [dce] runs again to drop an original that only the seeds called. *)
  let prog = pass "propagate_prologues" propagate_prologues prog in
  let prog = pass "dce_prologues" dce prog in
  let prog = pass "scc" scc prog in
  let prog = pass "records" (records vd) prog in
  (* After [records], which is what gives a collapsed record's body a ground
     type in the first place, and before [coerce], which reads the signatures
     this rewrites. *)
  let prog = pass "narrow_rets" narrow_rets prog in
  let prog = pass "split_any" split_any_decls prog in
  let prog = pass "coerce" coerce_prog prog in
  (* Section 82.  Last, because [coerce] is the only pass below that rewrites
     an argument, and a coercion wrapped around the variable this replaces
     would put it back.  karamel-only: the direct backends have no assumption
     to satisfy here. *)
  if List.mem (Options.codegen_name ()) ["KrmlC"; "KrmlRust"]
  then pass "unit_args" unit_args prog else prog
