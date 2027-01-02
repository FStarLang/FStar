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

module FStarC.Custard.Layout

open FStarC
open FStarC.Effect
open FStarC.List
open FStarC.Custard.Syntax

module BU = FStarC.Util
module Builtins = FStarC.Custard.Builtins
module HashTable = FStarC.HashTable
module Options = FStarC.Options
module Prof = FStarC.Custard.Prof

open FStarC.Class.Show

let layout_to_string (l:layout) : ML string =
  match l with
  | L_erased -> "erased"
  | L_newtype nt -> "newtype(" ^ nt.nt_field ^ " : " ^ show nt.nt_ty ^ ")"
  | L_struct cs -> "struct(" ^ show (List.length cs) ^ " ctors)"
  | L_abbrev c -> "abbrev(" ^ show c ^ ")"
  | L_opaque -> "opaque"

(* -------------------------------------------------------------------- *)
(* The table                                                            *)
(* -------------------------------------------------------------------- *)

type tbl = {
  types:   HashTable.t string dtype;                (* type key   -> declaration     *)
  erased:  HashTable.t string bool;                 (* type key   -> erasure         *)
  layouts: HashTable.t string layout;               (* type key   -> layout          *)
  ctors:   HashTable.t string (string & ctor_layout); (* ctor key -> owner key, layout *)
  pinned:  HashTable.t string unit;                 (* type keys whose verdict is imported *)
  fresh:   ref int;
}

let key (n:name) : ML string = string_of_name n

(* The body of a record is a single anonymous constructor; we name it after the
   type so that the ctor table has a key for it.  The extractor does not emit
   [TRecord] yet, but the IR allows it and the backends print it. *)
let ctors_of_tydef (d:dtype) : ML (list (name & list (string & cty))) =
  match d.dt_body with
  | TVariant cs -> cs
  | TRecord fs -> [(d.dt_name, fs)]
  | _ -> []

(* -------------------------------------------------------------------- *)
(* 5.1 Erasure                                                          *)
(* -------------------------------------------------------------------- *)

(* Section 5.0: a type *variable* is always treated as relevant.  A layout is a
   function of the declaration, not of an instantiation, so a field whose type
   is a variable can never be erased -- at [foo prop] it would be, at
   [foo bool] it would not, and [foo] is compiled once. *)
let rec cty_erased (t:tbl) (c:cty) : ML bool =
  match c with
  | TUnit -> true
  | TVar _ -> false
  | TAny -> false
  (* Section 69.  Not a type at all: it only ever occurs as an argument of an
     external type, whose layout is the target's business. *)
  | TConst _ -> false
  (* An exception value is a value; and raising one is observable whether or
     not anything reads it. *)
  | TExn -> false
  (* A machine integer's representation is fixed by its builtin rule
     (section 8), so nothing about it is ours to erase. *)
  | TInt _ | TFloat _ -> false
  | TArrow (_, e, r) ->
    (* An arrow into an impure effect is not erasable even if its result is:
       calling it is observable. *)
    is_pure e && cty_erased t r
  | TTuple cs -> cs |> List.for_all (fun c -> cty_erased t c)
  (* A pointer is a machine word whether or not its contents are erased, and
     the allocation that produced it is an observable effect. *)
  | TBuf _ | TRef (_, _) -> false
  | TInline c -> cty_erased t c
  | TApp (n, _) ->
    (match HashTable.try_find t.erased (key n) with
     | Some b -> b
     | None -> false)

let dtype_erased (t:tbl) (d:dtype) : ML bool =
  if has_flag d.dt_flags Erased then true
  (* A realized type's representation is the hand-written OCaml one, whatever
     F* thinks its fields are worth. *)
  else if has_flag d.dt_flags Realized then false
  else
    match d.dt_body with
    | TAbbrev c -> cty_erased t c
    | TRecord fs -> fs |> List.for_all (fun (_, c) -> cty_erased t c)
    | TVariant [] -> true
    | TVariant [(_, fs)] -> fs |> List.for_all (fun (_, c) -> cty_erased t c)
    (* A multi-constructor variant still carries a tag, even when every field
       is erased: [type c = | A | B] is an enum, not nothing. *)
    | TVariant _ -> false
    | TAbstract -> false

(* Least fixpoint, starting from "nothing is erased".  A recursive type is
   therefore never erased, which is the safe answer. *)
let erasure_fixpoint (t:tbl) : ML unit =
  let step () : ML bool =
    let changed = mk_ref false in
    HashTable.iter t.types (fun k d ->
      let old = match HashTable.try_find t.erased k with
                | Some b -> b
                | None -> false in
      if Some? (HashTable.try_find t.pinned k) then () else
      let nw = dtype_erased t d in
      if nw <> old then (changed := true; HashTable.add t.erased k nw));
    !changed
  in
  (* Erasure only ever grows, so the number of type declarations bounds the
     number of iterations. *)
  let rec loop (fuel:int) : ML unit =
    if fuel <= 0 then ()
    else if step () then loop (fuel - 1)
    else ()
  in
  loop (HashTable.fold t.types (fun _ _ n -> n + 1) 1)

(* A collapsed newtype has no constructor left to inline a field into, so its
   payload must shed the [TInline] marker of section 5.7 before it is
   substituted for the type everywhere.  Left on, the marker escapes into
   binder types and type arguments, where [Simplify.inline_fields] -- which
   only ever looks at constructor fields -- can no longer take it away, and
   the backends see a node they have no representation for. *)
let uninline (c:cty) : cty =
  match c with TInline c -> c | c -> c

(* -------------------------------------------------------------------- *)
(* 5.2 Constructor layouts and newtype collapse                         *)
(* -------------------------------------------------------------------- *)

let slots_of_fields (t:tbl) (fs:list (string & cty))
  : ML (list slot & int & list (string & cty)) =
  let slots, next, kept =
    fs |> List.fold_left (fun (slots, next, kept) (f, c) ->
            if cty_erased t c
            then (S_erased :: slots, next, kept)
            else (S_at next :: slots, next + 1, (f, c) :: kept))
          ([], 0, []) in
  (List.rev slots, next, List.rev kept)

let ctor_layouts (t:tbl) (d:dtype) : ML (list ctor_layout) =
  let cs = ctors_of_tydef d in
  let single = List.length cs = 1 in
  cs |> List.mapi (fun i (cn, fs) ->
    let slots, arity, kept = slots_of_fields t fs in
    { cl_name   = cn;
      cl_tag    = (if single then None else Some i);
      cl_slots  = slots;
      cl_arity  = arity;
      cl_fields = kept })

(* All type names occurring anywhere in a [cty]. *)
let rec names_of_cty (c:cty) : ML (list string) =
  match c with
  | TArrow (a, _, b) -> names_of_cty a @ names_of_cty b
  | TTuple cs -> cs |> List.collect names_of_cty
  | TBuf c | TRef (_, c) | TInline c -> names_of_cty c
  | TApp (n, args) -> key n :: (args |> List.collect names_of_cty)
  | _ -> []

(* Collapsing [type t = | C of t] would produce an infinite type, so a
   candidate that can reach itself through other candidates' representations is
   rejected (section 5.2, third guard). *)
let acyclic_candidates (cands:HashTable.t string cty) : ML (HashTable.t string cty) =
  let ok = HashTable.create 20 in
  HashTable.iter cands (fun k rep ->
    let seen = HashTable.create 10 in
    (* Depth-first search through the representations of other candidates; a
       non-candidate name is a leaf, because it keeps its own declaration and
       so breaks the cycle. *)
    let rec go (work:list string) : ML bool =
      match work with
      | [] -> false
      | m :: rest ->
        if m = k then true
        else
          match HashTable.try_find seen m with
          | Some _ -> go rest
          | None ->
            HashTable.add seen m true;
            match HashTable.try_find cands m with
            | Some rep' -> go (names_of_cty rep' @ rest)
            | None -> go rest
    in
    if not (go (names_of_cty rep)) then HashTable.add ok k rep);
  ok

let compute_layouts (t:tbl) : ML unit =
  (* Pass 1: constructor layouts, and the newtype candidates. *)
  let cands = HashTable.create 20 in
  HashTable.iter t.types (fun k d ->
    if Some? (HashTable.try_find t.pinned k) then () else
    let erased = match HashTable.try_find t.erased k with
                 | Some b -> b
                 | None -> false in
    if erased then HashTable.add t.layouts k L_erased
    else
      match d.dt_body with
      | TAbstract -> HashTable.add t.layouts k L_opaque
      | TAbbrev c -> HashTable.add t.layouts k (L_abbrev c)
      | _ ->
        let cls = ctor_layouts t d in
        HashTable.add t.layouts k (L_struct cls);
        if not (has_flag d.dt_flags NoNewtype) then
          match cls with
          | [cl] ->
            if cl.cl_arity = 1 then
              (match cl.cl_fields with
               | [(_, c)] -> HashTable.add cands k (uninline c)
               | _ -> ())
          | _ -> ());
  (* Pass 2: reject the candidates whose representation is cyclic. *)
  let cands = acyclic_candidates cands in
  HashTable.iter cands (fun k _ ->
    match HashTable.try_find t.layouts k with
    | Some (L_struct [cl]) ->
      let idx =
        cl.cl_slots |> List.fold_left (fun (i, found) s ->
          match s, found with
          | S_at _, None -> (i + 1, Some i)
          | _ -> (i + 1, found)) (0, None) |> snd in
      (match idx, cl.cl_fields with
       | Some i, [(f, c)] ->
         HashTable.add t.layouts k
           (L_newtype { nt_ctor = cl.cl_name; nt_field = f;
                        nt_index = i; nt_ty = uninline c })
       | _ -> ())
    | _ -> ())

(* Every constructor gets an entry, including those of erased and collapsed
   types: their applications and patterns still have to be rewritten, and the
   rewriter finds them through this table. *)
let register_ctors (t:tbl) : ML unit =
  HashTable.iter t.types (fun k d ->
    (* A pinned type's constructor layouts came from the interface and were
       registered when the table was seeded.  Recomputing them here would be
       the same computation over a different program, which is precisely what
       pinning exists to prevent. *)
    if Some? (HashTable.try_find t.pinned k) then () else
    ctor_layouts t d |> List.iter (fun cl -> HashTable.add t.ctors (key cl.cl_name) (k, cl)))

let ctor_owner (t:tbl) (n:name) : ML (option (layout & ctor_layout)) =
  match HashTable.try_find t.ctors (key n) with
  | None -> None
  | Some (owner, cl) ->
    match HashTable.try_find t.layouts owner with
    | None -> None
    | Some l -> Some (l, cl)

(* -------------------------------------------------------------------- *)
(* Resolving types                                                      *)
(* -------------------------------------------------------------------- *)

(* Erased types become [TUnit] (the residual position of section 5.1) and
   collapsed types become their payload.  [fuel] bounds the unfolding; the
   cycle check above makes exhaustion unreachable, but a bound is cheaper than
   a hang if it is ever wrong. *)
(* The substitution of [args] for [params], or none when their numbers
   differ: [List.zip] is total, and has no answer for that case. *)
let zip_params (params:list string) (args:list cty) : list (string & cty) =
  if List.length params = List.length args then List.zip params args else []

let rec resolve (t:tbl) (fuel:int) (c:cty) : ML cty =
  if fuel <= 0 then c
  else
    match c with
    | TArrow (a, e, b) -> TArrow (resolve t fuel a, e, resolve t fuel b)
    | TTuple cs -> TTuple (cs |> List.map (resolve t fuel))
    | TBuf c -> TBuf (resolve t fuel c)
    | TRef (k, c) -> TRef (k, resolve t fuel c)
    | TInline c -> TInline (resolve t fuel c)
    | TApp (n, args) ->
      let args = args |> List.map (resolve t fuel) in
      (match HashTable.try_find t.layouts (key n) with
       | Some L_erased -> TUnit
       | Some (L_newtype nt) ->
         let params = match HashTable.try_find t.types (key n) with
                      | Some d -> d.dt_params
                      | None -> [] in
         let s = zip_params params args in
         resolve t (fuel - 1) (subst_cty s nt.nt_ty)
       (* A type abbreviation carries no representation of its own, and the
          backends need to see the machine integer behind, say, [pos_us]. *)
       | _ ->
         (match HashTable.try_find t.types (key n) with
          (* A realized abbreviation is not one: the hand-written OCaml gives
             the *name* a definition of its own ([FStar.Dyn.dyn] is [Obj.t],
             not the [unit -> value_type_bundle] the F* source says), and
             expanding it would replace a type the target has with one it does
             not. *)
          | Some d when has_flag d.dt_flags Realized -> TApp (n, args)
          (* Section 77.  [--custard_no_unfold]: the name is the answer. *)
          | Some d when has_flag d.dt_flags NoUnfold -> TApp (n, args)
          | Some d ->
            (match d.dt_body with
             | TAbbrev c ->
               (* An eta-contracted abbreviation -- [type psmap = t], which
                  binds nothing and stands for a type constructor -- is applied
                  to more arguments than it has parameters.  The surplus
                  belongs to whatever the body resolves to. *)
               let np = List.length d.dt_params in
               let used, extra =
                 if List.length args > np then List.splitAt np args else (args, []) in
               let s = zip_params d.dt_params used in
               let body = subst_cty s c in
               (* The surplus has to be attached *before* the body is resolved.
                  [uvars = FlatSet.t ctx_uvar] goes through [t = flat_set],
                  which binds nothing, to [flat_set], which binds one thing:
                  resolving that on its own would unfold it with its own
                  parameter still free and then apply the surplus to the
                  result, yielding [(t, ctx_uvar) list]. *)
               let body = match extra, body with
                          | [], _ -> body
                          | _, TApp (m, a) -> TApp (m, a @ extra)
                          | _ -> body in
               resolve t (fuel - 1) body
             | _ -> TApp (n, args))
          | _ -> TApp (n, args)))
    | c -> c

(* -------------------------------------------------------------------- *)
(* 5.2 / 5.4 Term rewriting                                             *)
(* -------------------------------------------------------------------- *)

let nth_opt (#a:Type) (xs:list a) (i:int) : ML (option a) =
  let rec go (xs:list a) (i:int) : ML (option a) =
    match xs with
    | [] -> None
    | x :: xs -> if i <= 0 then Some x else go xs (i - 1)
  in
  if i < 0 then None else go xs i

(* [slots] and [xs] should have the same length; a mismatch can only come from
   a malformed constructor application, and keeping the extra arguments is the
   least surprising recovery. *)
let keep_by_slots (#a:Type) (slots:list slot) (xs:list a) : ML (list a & list a) =
  let rec go (slots:list slot) (xs:list a) (kept:list a) (dropped:list a)
    : ML (list a & list a) =
    match slots, xs with
    | _, [] -> (List.rev kept, List.rev dropped)
    | [], x :: xs -> go [] xs (x :: kept) dropped
    | S_erased :: slots, x :: xs -> go slots xs kept (x :: dropped)
    | S_at _ :: slots, x :: xs -> go slots xs (x :: kept) dropped
  in
  go slots xs [] []

let fresh_var (t:tbl) : ML string =
  t.fresh := !t.fresh + 1;
  uniq "_dropped" !t.fresh

(* A constructor used as a function.  `Extract` builds an [ECtor] out of
   whatever arguments the application node carried, so [Comp <$> f x] -- a
   constructor passed to a higher-order function -- arrives here with fewer
   arguments than the constructor has fields.  [Simplify.eta_ctors] expands
   those, and says so, but it runs after this pass and the rewrites below
   cannot wait for it: a collapsed type has one field to collapse to, an
   application carrying none has no such field, and [Comp] came out as [()] --
   which is not a function and which the OCaml compiler then reported about
   generated code.  The same is true of [keep_by_slots], which would read a
   short spine against the full slot list.

   So the expansion happens here as well, over the *source* fields: an [ECtor]
   is written against those until [rw_decl] below rewrites one, which is
   exactly the window this pass sits in.

   Only this unit's own types, and deliberately so.  An imported type's
   layout was decided by the unit that owns it, its fields arrive here
   already rewritten, and the rewrites below leave a use of its constructor
   alone -- so counting a short spine against the *source* fields of an
   imported constructor would expand an application this pass has no business
   touching, which is how a saturated [Rect (pair, y)] acquired a binder.
   The imported case is [Simplify.eta_ctors]', to be read against the upstream
   unit's plans, and running later is right for it.

   A saturated application -- every one in the overwhelming majority of a
   program -- is returned untouched. *)
let eta_ctors (t:tbl) (prog:program) : ML program =
  let fields : HashTable.t string (list (string & cty)) = HashTable.create 100 in
  let add (d:dtype) : ML unit =
    ctors_of_tydef d |> List.iter (fun (cn, fs) -> HashTable.add fields (key cn) fs) in
  HashTable.iter t.types (fun _ d -> add d);
  let rec drop (#a:Type) (n:int) (xs:list a) : ML (list a) =
    if n <= 0 then xs else (match xs with [] -> [] | _ :: xs -> drop (n - 1) xs) in
  let fresh () : ML string =
    t.fresh := !t.fresh + 1;
    uniq "_eta" !t.fresh in
  let rec go (x:expr) : ML expr =
    match x.e with
    | ECtor (cn, es) ->
      let es = es |> List.map go in
      let alt = { x with e = ECtor (cn, es) } in
      (match HashTable.try_find fields (key cn) with
       | Some fs when List.length es < List.length fs ->
         let bs = drop (List.length es) fs
                  (* A source field may carry section 5.7's [TInline]
                     marker, which belongs to the field and not to a binder
                     of the same type: [Simplify.inline_fields] only removes
                     it from constructor fields. *)
                  |> List.map (fun (f, c) -> { b_name = fresh (); b_ty = uninline c }) in
         let args = bs |> List.map (fun b -> mk (EVar b.b_name) b.b_ty E_Pure) in
         (* [x.ty] is the datatype: `Extract` types an [ECtor] by its
            constructor's result, however many arguments it was given. *)
         let res = List.fold_right (fun (b:binder) c -> TArrow (b.b_ty, E_Pure, c))
                                   bs x.ty in
         mk (EFun (bs, { alt with e = ECtor (cn, es @ args) })) res E_Pure
       | _ -> alt)
    | _ -> map_children go x in
  prog |> List.map (fun d ->
    match d with
    | DLet dl -> DLet { dl with dl_body = go dl.dl_body }
    | d -> d)

(* Dropping an argument is only sound when it cannot have an effect; an impure
   one is sequenced before the result instead (section 5.2, last guard). *)
let hoist (dropped:list expr) (result:expr) : ML expr =
  List.fold_right (fun d acc ->
    if is_pure d.eff then acc
    else { acc with e = ESeq (d, acc) }) dropped result

(* The variables a pattern binds.  [POr] binds the same set in every branch,
   so collecting all of them over-counts nothing that matters here: the list
   is only used to re-bind names whose pattern the layout deleted. *)
let rec pat_vars (p:pat) : ML (list string) =
  match p with
  | PVar v -> [v]
  | PCtor (_, ps) | PTuple ps | POr ps -> List.collect pat_vars ps
  | PRecord (_, fs) -> fs |> List.collect (fun (_, q) -> pat_vars q)
  | PWild | PConst _ -> []

(* Collapsing a type deletes sub-patterns as well as sub-expressions, and a
   deleted sub-pattern takes its variables with it -- while the branch body
   may still mention them (section 5.2).  Every field the layout drops has no
   runtime representation, so the values those names stood for are unit; the
   pattern side's answer to [hoist] is therefore to hand the dropped names
   back and let [rw_branch] bind each to [()].

   Reported against COSE's [evercddl_null_left], where an alias of a
   unit-typed rule gave [match x with Mkevercddl_null0 y -> y] over a type
   that collapses away entirely: the pattern became [_] and [y] was left
   free, which the C backend rejected with error 368 and the karamel backend
   with a bare failure. *)
let rec rw_pat (t:tbl) (p:pat) : ML (pat & list string) =
  let many (ps:list pat) : ML (list pat & list string) =
    let ps = ps |> List.map (rw_pat t) in
    (ps |> List.map fst, ps |> List.collect snd) in
  match p with
  | PCtor (n, ps) ->
    let ps, freed = many ps in
    (match ctor_owner t n with
     | Some (L_erased, _) -> (PWild, freed @ List.collect pat_vars ps)
     | Some (L_newtype nt, _) ->
       (match nth_opt ps nt.nt_index with
        | Some p' ->
          let others = ps |> List.mapi (fun i q -> (i, q))
                          |> List.collect (fun (i, q) ->
                               if i = nt.nt_index then [] else pat_vars q) in
          (p', freed @ others)
        | None -> (PWild, freed @ List.collect pat_vars ps))
     | Some (_, cl) ->
       let kept, dropped = keep_by_slots cl.cl_slots ps in
       (PCtor (n, kept), freed @ List.collect pat_vars dropped)
     | None -> (PCtor (n, ps), freed))
  (* The mirror of [ERecord] in [rw_expr]: a record has one shape, so there is
     no tag to collapse, and a field the layout dropped is simply not matched
     on. *)
  | PRecord (n, fs) ->
    let qs = fs |> List.map (fun (f, q) -> (f, rw_pat t q)) in
    let fs = qs |> List.map (fun (f, (q, _)) -> (f, q)) in
    let freed = qs |> List.collect (fun (_, (_, vs)) -> vs) in
    let others (keep:string -> ML bool) : ML (list string) =
      fs |> List.collect (fun (f, q) -> if keep f then [] else pat_vars q) in
    (match HashTable.try_find t.layouts (key n) with
     | Some L_erased -> (PWild, freed @ others (fun _ -> false))
     | Some (L_newtype nt) ->
       (match fs |> List.tryFind (fun (f, _) -> f = nt.nt_field) with
        | Some (_, q) -> (q, freed @ others (fun f -> f = nt.nt_field))
        | None -> (PWild, freed @ others (fun _ -> false)))
     | Some (L_struct [cl]) ->
       let keep (f:string) : ML bool =
         cl.cl_fields |> List.existsb (fun (g, _) -> g = f) in
       (PRecord (n, fs |> List.filter (fun (f, _) -> keep f)),
        freed @ others keep)
     | _ -> (PRecord (n, fs), freed))
  | PTuple ps -> let ps, freed = many ps in (PTuple ps, freed)
  | POr ps -> let ps, freed = many ps in (POr ps, freed)
  | p -> (p, [])

let rec rw_expr (t:tbl) (x:expr) : ML expr =
  let ty = resolve t 100 x.ty in
  let x = { x with ty = ty } in
  match x.e with
  | EConst _ | EVar _ | EAny | EAbort _ | EUnreachable _ -> x
  | EQual (n, cs) -> { x with e = EQual (n, cs |> List.map (resolve t 100)) }
  | ELet (v, c, e1, e2) ->
    { x with e = ELet (v, resolve t 100 c, rw_expr t e1, rw_expr t e2) }
  | EApp (h, args) -> { x with e = EApp (rw_expr t h, args |> List.map (rw_expr t)) }
  | EFun (bs, b) ->
    { x with e = EFun (bs |> List.map (fun b -> { b with b_ty = resolve t 100 b.b_ty }),
                       rw_expr t b) }
  | EMatch (s, brs) ->
    { x with e = EMatch (rw_expr t s, brs |> List.map (rw_branch t)) }
  | EIf (c, a, b) -> { x with e = EIf (rw_expr t c, rw_expr t a, rw_expr t b) }
  | ESeq (a, b) -> { x with e = ESeq (rw_expr t a, rw_expr t b) }
  | ETuple es -> { x with e = ETuple (es |> List.map (rw_expr t)) }
  | EOp (o, es) -> { x with e = EOp (o, es |> List.map (rw_expr t)) }
  | EWhile (a, b) -> { x with e = EWhile (rw_expr t a, rw_expr t b) }
  | ERaise e1 -> { x with e = ERaise (rw_expr t e1) }
  | ETry (a, brs) -> { x with e = ETry (rw_expr t a, brs |> List.map (rw_branch t)) }

  | ECtor (n, es) ->
    let es = es |> List.map (rw_expr t) in
    (match ctor_owner t n with
     | Some (L_erased, _) -> hoist es { unit_expr with eff = x.eff }
     | Some (L_newtype nt, _) ->
       (match nth_opt es nt.nt_index with
        | Some payload ->
          let dropped = es |> List.mapi (fun i e -> (i, e))
                           |> List.collect (fun (i, e) -> if i = nt.nt_index then [] else [e]) in
          hoist dropped payload
        | None -> hoist es { unit_expr with eff = x.eff })
     | Some (_, cl) ->
       let kept, dropped = keep_by_slots cl.cl_slots es in
       hoist dropped { x with e = ECtor (n, kept) }
     | None -> { x with e = ECtor (n, es) })

  | ERecord (n, fs) ->
    let fs = fs |> List.map (fun (f, e) -> (f, rw_expr t e)) in
    (match HashTable.try_find t.layouts (key n) with
     | Some L_erased -> hoist (fs |> List.map snd) { unit_expr with eff = x.eff }
     | Some (L_newtype nt) ->
       (match fs |> List.tryFind (fun (f, _) -> f = nt.nt_field) with
        | Some (_, payload) ->
          hoist (fs |> List.collect (fun (f, e) -> if f = nt.nt_field then [] else [e])) payload
        | None -> hoist (fs |> List.map snd) { unit_expr with eff = x.eff })
     | Some (L_struct [cl]) ->
       let keep (f:string) : ML bool =
         cl.cl_fields |> List.existsb (fun (g, _) -> g = f) in
       let kept = fs |> List.collect (fun (f, e) -> if keep f then [(f, e)] else []) in
       let dropped = fs |> List.collect (fun (f, e) -> if keep f then [] else [e]) in
       hoist dropped { x with e = ERecord (n, kept) }
     | _ -> { x with e = ERecord (n, fs) })

  | EProj (e1, n, f) ->
    let e1 = rw_expr t e1 in
    (match ctor_owner t n with
     | Some (L_erased, _) -> hoist [e1] { unit_expr with eff = x.eff }
     (* The other fields are erased, so their projections were deleted along
        with them; only the surviving field can be projected. *)
     | Some (L_newtype _, _) -> e1
     | _ -> { x with e = EProj (e1, n, f) })

  | EDiscrim (e1, n) ->
    let e1 = rw_expr t e1 in
    (match ctor_owner t n with
     | Some (_, cl) when None? cl.cl_tag ->
       hoist [e1] { x with e = EConst (CBool true) }
     | _ -> { x with e = EDiscrim (e1, n) })

  (* Section 5.4: a coercion that has become the identity after collapse is
     dropped, and nested coercions are fused.  Both are sound because a
     coercion computes nothing: [magic (magic x)] is [magic x].

     This is exactly why the IR distinguishes [ECoerce] from [ECast].  A
     machine-width conversion *does* compute -- dropping the inner one of
     [(uint32_t)(uint8_t)x] keeps the very bits F\* asked to lose -- so the
     [ECast] case below fuses nothing.  When the two shared a node this rule
     had to guess which it was looking at, and got it wrong. *)
  | ECoerce (e1, c) ->
    let c = resolve t 100 c in
    let e1 = rw_expr t e1 in
    let e1 = match e1.e with
             | ECoerce (e2, _) -> e2
             | _ -> e1 in
    if e1.ty = c then e1 else { x with e = ECoerce (e1, c) }

  (* A conversion to the width the operand already has is the only one that is
     the identity, and it is worth dropping: [Builtins] emits one for every
     [uint32_to_uint32] and for [FStar.SizeT]'s round trips. *)
  | ECast (e1, c) ->
    let c = resolve t 100 c in
    let e1 = rw_expr t e1 in
    if e1.ty = c then e1 else { x with e = ECast (e1, c) }

and rw_branch (t:tbl) (br:branch) : ML branch =
  let p, g, b = br in
  let p, freed = rw_pat t p in
  (* [Simplify] deletes these again as soon as it sees them; what matters is
     that the body stays closed in between. *)
  let bind (e:expr) : ML expr =
    List.fold_right (fun v acc ->
      { acc with e = ELet (v, TUnit, unit_expr, acc) }) freed e in
  (p, (match g with None -> None | Some g -> Some (bind (rw_expr t g))),
   bind (rw_expr t b))

(* -------------------------------------------------------------------- *)
(* Declarations                                                         *)
(* -------------------------------------------------------------------- *)

(* The type variables a [cty] mentions. *)
let rec cty_vars (c:cty) : ML (list string) =
  match c with
  | TVar x -> [x]
  | TArrow (a, _, b) -> cty_vars a @ cty_vars b
  | TApp (_, args) -> List.collect cty_vars args
  | TBuf c | TInline c | TRef (_, c) -> cty_vars c
  | TTuple cs -> List.collect cty_vars cs
  | _ -> []

(* The type constructors a [cty] applies. *)
let rec cty_names (c:cty) : ML (list string) =
  match c with
  | TArrow (a, _, b) -> cty_names a @ cty_names b
  | TApp (n, args) -> key n :: List.collect cty_names args
  | TBuf c | TInline c | TRef (_, c) -> cty_names c
  | TTuple cs -> List.collect cty_names cs
  | _ -> []

(* A collapsed type is replaced by its payload everywhere, so nothing in the
   emitted program refers to it by name any more.  A hand-written realization
   still can, though, and the name costs nothing: emit it as an abbreviation
   for the payload, which says exactly what the collapse decided and changes
   no representation.  Not when a parameter would be left unconstrained --
   OCaml rejects [type 'a t = int] -- in which case there is nothing to say. *)
(* Section 108.  And the name does not survive on its own: §65.4's argument
   for rooting a type *abbreviation* declared in an entry module --- Custard
   unfolds it, so nothing refers to the name and it is dead by construction
   --- is this declaration's argument too, the collapse above being exactly
   an unfolding.  Section 110 is where that is decided; it cannot be decided
   here, because whether the name is worth keeping is a question about the
   *live* program and nothing in this file knows which that is. *)
let collapsed_abbrev (dt:dtype) (payload:cty) : ML (option decl) =
  let vars = cty_vars payload in
  if dt.dt_params |> List.for_all (fun p -> List.mem p vars)
     && not (List.mem (key dt.dt_name) (cty_names payload))
  then Some (DType { dt with dt_body = TAbbrev payload })
  else None

let rw_decl (t:tbl) (d:decl) : ML (list decl) =
  match d with
  | DType dt ->
    let k = key dt.dt_name in
    (match HashTable.try_find t.layouts k with
     (* An erased type has no runtime representation and no remaining
        references: every [TApp] of it resolved to [TUnit]. *)
     | Some L_erased -> []
     | Some (L_newtype nt) ->
       (match collapsed_abbrev dt (resolve t 100 nt.nt_ty) with
        | Some d -> [d]
        | None -> [])
     | Some (L_struct cls) ->
       let body =
         match dt.dt_body with
         | TRecord _ ->
           (match cls with
            | [cl] -> TRecord (cl.cl_fields |> List.map (fun (f, c) -> (f, resolve t 100 c)))
            | _ -> dt.dt_body)
         | TVariant _ ->
           TVariant (cls |> List.map (fun cl ->
             (cl.cl_name, cl.cl_fields |> List.map (fun (f, c) -> (f, resolve t 100 c)))))
         | b -> b in
       [DType { dt with dt_body = body }]
     | Some (L_abbrev c) -> [DType { dt with dt_body = TAbbrev (resolve t 100 c) }]
     | _ -> [DType dt])
  | DLet dl ->
    [DLet { dl with
            dl_binders = dl.dl_binders |> List.map (fun b -> { b with b_ty = resolve t 100 b.b_ty });
            dl_ret     = resolve t 100 dl.dl_ret;
            dl_body    = rw_expr t dl.dl_body }]
  | DExternal dx -> [DExternal { dx with dx_ty = resolve t 100 dx.dx_ty }]
  | DExn de -> [DExn { de with de_args = de.de_args |> List.map (resolve t 100) }]
  | DModule dm ->
    [DModule { dm with dm_types = dm.dm_types |> List.map (fun (f, c) -> (f, resolve t 100 c)) }]

(* -------------------------------------------------------------------- *)
(* 5.5 Representation: records and inline fields                        *)
(* -------------------------------------------------------------------- *)

(* Two more verdicts, and the reason they are here rather than in
   {!FStarC.Custard.Simplify}, where the rewriting that applies them still
   lives: a type's representation must be a function of the type and of the
   types it is built out of, and of nothing else.  Anything derived from the
   program as a whole is a different answer in a different unit, and two units
   that disagree about a representation while agreeing about a name is a
   miscompilation no signature check can catch.

   Both used to be whole-program.  [records] refused to convert a type that
   any surviving pattern matched on, which the record pattern in the IR made
   unnecessary; [inline_fields] refused a field whose patterns could not follow
   the expansion, which cannot arise, since [Extract] emits only [PWild],
   [PVar], [PConst] and [PCtor] and the first three impose nothing. *)

(* A one-constructor type is a record.  Unconditionally: a constructor whose
   arguments F* did not name gets the positional names [_0], [_1], ..., which
   are perfectly good field names, and making the conversion unconditional
   means no [EProj] anywhere is left pointing at a variant. *)
let record_verdict (dt:dtype) : ML bool =
  (* Section 5.0.1: a realized type's OCaml shape is the hand-written one, so
     the question is not what Custard would choose but what the source said,
     which is what a realization mirrors.  [FStar.Pervasives.dtuple4] is a
     one-constructor *variant* in F* and in [FStar_Pervasives.ml]; making a
     record of it would name fields the realization does not have.
     [FStarC.Parser.Frontend.code_fragment] is a record in both, and leaving it
     a variant would emit a constructor pattern for an OCaml record. *)
  if has_flag dt.dt_flags Realized then has_flag dt.dt_flags SourceRecord else
  if Builtins.keeps_tuple_ctor dt.dt_name then false else
  match dt.dt_body with
  | TVariant [(_, fs)] -> Cons? fs
  | _ -> false

(* [_0], [_1], ... are the names a constructor's unnamed arguments get.  A
   constructor made only of those keeps them, renumbered, rather than growing
   [_0__1]-shaped ones. *)
let positional (f:string) : ML bool =
  String.strlen f > 1 && String.substring f 0 1 = "_"

(* R's declaration, when R is a type whose fields can be taken out of it:
   exactly one constructor (or a record), and at least one field. *)
let record_body (look:name -> ML (option dtype)) (n:name)
  : ML (option (list string & option name & list (string & cty))) =
  match look n with
  | Some t ->
    (match t.dt_body with
     | TRecord fs -> if Cons? fs then Some (t.dt_params, None, fs) else None
     | TVariant [(cn, fs)] -> if Cons? fs then Some (t.dt_params, Some cn, fs) else None
     | _ -> None)
  | None -> None

(* The plan for each of [dt]'s constructors that has at least one marked field.
   A field whose type turns out not to be a record keeps its place; only the
   marker goes.

   [ex_ctor] names R's constructor, because the rewriting runs before the
   record conversion above is applied and so still sees R as a variant. *)
let strip_inline (c:cty) : cty =
  match c with TInline c -> c | c -> c

(* Section 115.  [ex_src] is the middle record's field list *as the rewriting
   will leave it*, not as it was declared, because a middle record may have an
   inlined field of its own.

   The two sides of the rewrite disagreed otherwise.  Patterns expand
   innermost-first, so [O (M (I a b) c) d] had already become a four-argument
   [M]-free pattern by the time the outer plan was applied, while the outer
   declaration was built from [middle]'s two declared fields -- "expects 3
   fields, matched 4", an internal failure on a program F* had accepted.

   Expanding the middle record first makes every consumer agree: the outer
   declaration gets the same fields the pattern splices, [ex_take] sees a
   constructor application of the arity [ex_src] describes, and [EProj] names
   fields that are really there.  The recursion reuses this same function, so
   a chain of any depth is expanded by the rule that handles one link, and
   [seen] bounds a malformed cycle.

   Section 116.  [seen] is the chain of types currently being expanded, and it
   replaces a fuel counter that this used to carry.  Fuel made the expansion
   of a type depend on *who asked*: the plan for the outermost of eleven
   inlined records described the tenth with the budget eleven levels of
   nesting had left, while the tenth's own declaration was rewritten from a
   fresh budget and so kept one more field.  Declaration and pattern then
   disagreed -- "expects 12 fields, matched 13", an internal failure on a
   program F* had accepted, and one that appeared only past the tenth link.

   A chain has no such bound to run out of.  The expansion of a type is the
   same however deep the request that reached it, because the only thing
   [seen] can stop is a type reaching *itself*, which is the case fuel was
   really there for and which [check_finite] has already rejected: a record
   inlined into itself has no finite size. *)
let rec ctor_plan (look:name -> ML (option dtype)) (seen:list string)
                  (fs : list (string & cty)) : ML fplan =
  let allpos = fs |> List.for_all (fun (f, _) -> positional f) in
  let next : HashTable.t string int = HashTable.create 1 in
  let fresh (f:string) (g:string) : ML string =
    if allpos
    then begin
      let i = (match HashTable.try_find next "n" with Some i -> i | None -> 0) in
      HashTable.add next "n" (i + 1);
      "_" ^ string_of_int i
    end
    else if g = "" then f else f ^ "_" ^ g in
  fs |> List.map (fun (f, c) ->
    match c with
    | TInline (TApp (rn, args))
        when not (seen |> List.existsb (fun k -> k = key rn)) ->
      (match expanded_body look (key rn :: seen) rn args with
       | Some (rc, src) ->
         let dst = src |> List.map (fun (g, gt) -> (fresh f g, gt)) in
         (f, f, Some { ex_ty = TApp (rn, args); ex_type = rn; ex_ctor = rc;
                       ex_src = src; ex_dst = dst })
       | None -> (f, fresh f "", None))
    | _ -> (f, fresh f "", None))

(* [rn]'s constructor and its fields after [rn]'s own inlining has been
   applied -- exactly the field list its declaration will be rewritten to. *)
and expanded_body (look:name -> ML (option dtype)) (seen:list string) (rn:name)
                  (args:list cty)
  : ML (option (option name & list (string & cty))) =
  match record_body look rn with
  | Some (ps, rc, rfs) ->
    if List.length ps <> List.length args then None
    else begin
      let sm = List.zip ps args in
      let rfs = rfs |> List.map (fun (g, gt) -> (g, subst_cty sm gt)) in
      if not (rfs |> List.existsb (fun (_, c) -> TInline? c))
      then Some (rc, rfs)
      else
        let pl = ctor_plan look seen rfs in
        Some (rc, List.zip rfs pl |> List.collect (fun ((_, c), (_, g', ex)) ->
                    match ex with
                    | Some ex -> ex.ex_dst
                    | None -> [(g', strip_inline c)]))
    end
  | None -> None

let ctor_plans (look:name -> ML (option dtype)) (dt:dtype) : ML (list (name & fplan)) =
  if has_flag dt.dt_flags Realized then [] else
  match dt.dt_body with
  | TVariant cs ->
    cs |> List.collect (fun (cn, fs) ->
      if not (fs |> List.existsb (fun (_, c) -> TInline? c)) then []
      else [(cn, ctor_plan look [key dt.dt_name] fs)])
  | _ -> []

(* A field whose type mentions a type variable the declaration does not bind
   is a *polymorphic* field: [FStarC.Class.Monad.monad] is a class over
   [m : Type -> Type], so its [return] has type [#a:Type -> a -> m a] and the
   [a] is bound by the field, not by [monad].  Neither the IR's type language
   nor an OCaml record field without an explicit universal can say that, and
   [m a] is already [TAny] for the same reason, so the honest reading is that
   the field has no representation on either side.

   This has to happen before anything reads a field's type: the layout
   analysis, the verdicts, and section 5.4's coercion insertion all take a
   declared field type at its word. *)
let close_fields (d:decl) : ML decl =
  match d with
  | DType dt ->
    let bound (v:string) : ML bool = dt.dt_params |> List.existsb (fun p -> p = v) in
    let rec close (c:cty) : ML cty =
      match c with
      | TVar v -> if bound v then c else TAny
      | TApp (n, args) -> TApp (n, List.map close args)
      | TArrow (a, e, b) -> TArrow (close a, e, close b)
      | TTuple cs -> TTuple (List.map close cs)
      | TBuf c -> TBuf (close c)
      | TRef (k, c) -> TRef (k, close c)
      | TInline c -> TInline (close c)
      | c -> c in
    let fields (fs : list (string & cty)) : ML (list (string & cty)) =
      fs |> List.map (fun (f, c) -> (f, close c)) in
    DType { dt with dt_body =
      match dt.dt_body with
      | TAbbrev c -> TAbbrev (close c)
      | TRecord fs -> TRecord (fields fs)
      | TVariant cs -> TVariant (cs |> List.map (fun (cn, fs) -> (cn, fields fs)))
      | TAbstract -> TAbstract }
  | d -> d

let run (imports:list (dtype & type_info)) (prog:program)
  : ML (program & list (name & type_info) & verdicts) =
  let prog = List.map close_fields prog in
  let t = { types   = HashTable.create 100;
            erased  = HashTable.create 100;
            layouts = HashTable.create 100;
            ctors   = HashTable.create 100;
            pinned  = HashTable.create 10;
            fresh   = mk_ref 0 } in
  prog |> List.iter (fun d ->
    match d with
    | DType dt -> HashTable.add t.types (key dt.dt_name) dt
    | _ -> ());
  (* Seed the imported verdicts *before* the analysis, and mark them pinned.
     Seeding rather than excluding is the point: [rw_decl] below looks every
     type and constructor up in these same tables, so a use of an imported
     type is rewritten by the upstream unit's decisions instead of being left
     alone or, worse, rewritten by a locally re-derived guess. *)
  imports |> List.iter (fun (dt, ti) ->
    let k = key dt.dt_name in
    HashTable.add t.pinned k ();
    HashTable.add t.erased k ti.ti_erased;
    HashTable.add t.layouts k ti.ti_layout;
    ti.ti_ctors |> List.iter (fun cl -> HashTable.add t.ctors (key cl.cl_name) (k, cl)));
  Prof.timed "l.erasure" (fun () -> erasure_fixpoint t);
  Prof.timed "l.layouts" (fun () -> compute_layouts t);
  Prof.timed "l.ctors" (fun () -> register_ctors t);
  (* Before the rewrite below, which reads a constructor's arity. *)
  let prog = Prof.timed "l.eta_ctors" (fun () -> eta_ctors t prog) in
  if Options.custard_dump_layouts () then begin
    FStarC.Format.print_string "Custard layouts:\n";
    HashTable.iter t.layouts (fun k l ->
      FStarC.Format.print2 "  %s : %s\n" k (layout_to_string l))
  end;
  let prog' = Prof.timed "l.rewrite" (fun () -> prog |> List.collect (rw_decl t)) in

  (* The representation verdicts are read off the program as this pass leaves
     it -- erasure has already deleted the fields it deletes, and a plan must
     describe the fields that are actually there. *)
  let final : HashTable.t string dtype = HashTable.create 100 in
  (* An imported declaration is the one its interface carries, which is the
     one the backend will print; a local one is what [rw_decl] just produced.
     Each is what the rewriter that applies the plan will actually see. *)
  imports |> List.iter (fun (dt, _) -> HashTable.add final (key dt.dt_name) dt);
  prog' |> List.iter (fun d ->
    match d with
    | DType dt -> HashTable.add final (key dt.dt_name) dt
    | _ -> ());
  let look (n:name) : ML (option dtype) = HashTable.try_find final (key n) in

  let vd = { vd_records = HashTable.create 50; vd_plans = HashTable.create 50 } in
  (* An imported type's verdict is adopted rather than re-derived.  It would
     come out the same either way -- that is the whole point of computing it
     here -- but an interface should say what it means, and pinning keeps that
     true across a future change to the functions above. *)
  imports |> List.iter (fun (dt, ti) ->
    (* The declaration an interface carries is the one its unit finally
       printed, so a type that became a record arrives as [TRecord] and the
       constructor the verdict is keyed on is only in [ti_ctors]. *)
    (if ti.ti_record then
       match dt.dt_body, ti.ti_ctors with
       | TRecord _, [cl] -> HashTable.add vd.vd_records (key cl.cl_name) dt.dt_name
       | TVariant [(cn, _)], _ -> HashTable.add vd.vd_records (key cn) dt.dt_name
       | _ -> ());
    ti.ti_plans |> List.iter (fun (cn, pl) -> HashTable.add vd.vd_plans (key cn) pl));
  let derived : HashTable.t string (bool & list (name & fplan)) = HashTable.create 50 in
  prog' |> List.iter (fun d ->
    match d with
    | DType dt when None? (HashTable.try_find t.pinned (key dt.dt_name)) ->
      let is_rec = record_verdict dt in
      let plans = ctor_plans look dt in
      HashTable.add derived (key dt.dt_name) (is_rec, plans);
      (match dt.dt_body with
       | TVariant [(cn, _)] when is_rec -> HashTable.add vd.vd_records (key cn) dt.dt_name
       | _ -> ());
      plans |> List.iter (fun (cn, pl) -> HashTable.add vd.vd_plans (key cn) pl)
    | _ -> ());

  (* The verdicts this run *derived*, which is what an interface exports; a
     pinned one came from somewhere else and is that unit's to export. *)
  let infos =
    HashTable.keys t.types |> List.collect (fun k ->
      if Some? (HashTable.try_find t.pinned k) then [] else
      match HashTable.try_find t.types k, HashTable.try_find t.layouts k with
      | Some d, Some l ->
        let is_rec, plans =
          match HashTable.try_find derived k with
          | Some v -> v
          | None -> (false, []) in
        [(d.dt_name,
          { ti_erased = (match HashTable.try_find t.erased k with Some b -> b | None -> false);
            ti_layout = l;
            ti_ctors  = ctor_layouts t d;
            ti_record = is_rec;
            ti_plans  = plans })]
      | _ -> []) in
  (prog', infos, vd)
