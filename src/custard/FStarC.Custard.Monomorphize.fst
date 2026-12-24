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

(** Type monomorphization (section 5.0).

    Under [--custard_monomorphize_types], rule 4 of section 3.1 has already
    marked every *function*'s type binders [Mono], so no function is left
    polymorphic.  What survives is the polymorphic *type declarations* they
    mention: [list] is still one declaration with one parameter, and the
    program refers to it as [TApp (list, [int])] here and [TApp (list, [bool])]
    there.  C has no such thing, so this pass gives each distinct
    instantiation a declaration of its own.

    It is an IR-to-IR pass rather than part of the extractor, for three
    reasons.  The extractor's job -- deciding what to compile and at what
    instantiation -- is already delicate, and this needs none of it: by the
    time the IR exists every type is ground, so the set of instantiations is
    simply what is written in the program.  A separate pass can be run or not
    run without the other backends noticing.  And nested instantiations
    ([list (list int)]) fall out of a worklist rather than having to be
    threaded through the demand-driven loop.

    It runs *before* the layout analysis, which is what earns the second half
    of section 5.0: with no type variables left the uniformity rule is vacuous,
    so layouts may be computed per instantiation.

    Constructor names are renamed with their *owner's* suffix rather than one
    of their own, so that a use site can find the right one knowing only the
    type it is building or matching -- which every use site does know. *)
module FStarC.Custard.Monomorphize

open FStarC
open FStarC.Effect
open FStarC.List
open FStarC.Class.Show
open FStarC.BaseTypes
open FStarC.Const
open FStarC.Custard.Syntax

module HashTable = FStarC.HashTable
module Pprint = FStarC.Pprint
module String = FStarC.String
module Options = FStarC.Options

(* -------------------------------------------------------------------- *)
(* Keys and hints                                                       *)
(* -------------------------------------------------------------------- *)

(* Types are ground by now, so a printed [cty] is a perfectly good key. *)
let key_of (n:name) (args:list cty) : ML string =
  string_of_name n ^ "<" ^ String.concat "," (args |> List.map show) ^ ">"

(* The readable half of an instantiation's name.  [list__int] beats [list__7],
   and the whole point of Custard's naming is that the output can be read; the
   numeric fallback in [request] is only for shapes with no short spelling. *)
(* Section 30.15.  Bounded, in depth and in width, and both bounds are load
   bearing.  Unbounded, this is a *structural* rendering of a type, and an
   instantiation's name feeds the next one's hint through [n.spec] -- so a
   type that nests doubles the name at every level.  A twelve-deep
   accumulating environment produced a C identifier of 57,361 characters,
   which C99 does not promise to distinguish past 63 and which is quadratic to
   print besides.  It is also quadratic to *build*: the hint is recomputed per
   request over a type whose size is the thing that is growing.

   Truncating can only make two hints collide, and [request]'s [pick] already
   resolves a collision by numbering, so nothing is lost but spelling. *)
let hint_width : int = 48
let hint_depth : int = 4

let rec hint_of_cty (fuel:int) (c:cty) : ML string =
  if fuel <= 0 then "x"
  else
  let sub (c:cty) : ML string = hint_of_cty (fuel - 1) c in
  match c with
  | TVar v -> v
  | TInt (s, w) ->
    (match s with Signed -> "int" | Unsigned -> "uint") ^
    (match w with
     | W8 -> "8" | W16 -> "16" | W32 -> "32"
     | W64 -> "64" | W128 -> "128" | WSizet -> "size")
  | TFloat Float32 -> "float32"
  | TFloat Float64 -> "float64"
  | TFloat Float16 -> "float16"
  | TFloat BFloat16 -> "bfloat16"
  | TApp (n, []) -> (match n.spec with Some s -> n.id ^ "_" ^ s | None -> n.id)
  | TApp (n, args) -> n.id ^ "_" ^ String.concat "_" (args |> List.map sub)
  | TBuf c -> sub c ^ "_ptr"
  | TRef (_, c) -> sub c ^ "_ref"
  | TInline c -> hint_of_cty fuel c
  | TTuple cs -> "tup" ^ String.concat "_" (cs |> List.map sub)
  | TUnit -> "unit"
  | TExn -> "exn"
  | TArrow _ -> "fn"
  | TAny -> "any"
  (* Section 69.  A value argument of a templated external type.  It is part
     of the hint because it is part of what distinguishes two instantiations,
     and a name that read the same for [bitset 32] and [bitset 64] would be
     the wrong hint for both. *)
  | TConst (CInt (v, _, _)) -> show v
  | TConst (CBool b) -> if b then "true" else "false"
  | TConst _ -> "const"

let clip (s:string) : ML string =
  if String.length s <= hint_width then s
  else String.substring s 0 hint_width

(* -------------------------------------------------------------------- *)
(* State                                                                *)
(* -------------------------------------------------------------------- *)

(* Large and passed around much more often than built: boxed under Cherry,
   so that passing it is passing a pointer. *)
[@@FStar.Attributes.cherry_boxed]
type state = {
  (* Every type declaration, by name: needed to read a constructor's field
     types back when descending into a pattern. *)
  types:  HashTable.t string dtype;
  (* Constructor -> the variant declaring it, for a scrutinee whose type the
     extractor could not tell (see [mono_pat]). *)
  ctor_owner: HashTable.t string dtype;
  (* Type declarations that must stay polymorphic: see [frozen]. *)
  frozen: HashTable.t string bool;
  (* Instantiation key -> the name its clone got. *)
  names:  HashTable.t string name;
  (* Suffixes already handed out, so that a hint collision falls back to a
     number rather than silently merging two different instantiations. *)
  taken:  HashTable.t string bool;
  (* Section 13.8.  Linked units' names for their instantiations. *)
  seeds:  HashTable.t string name;
  (* A linked clone's name -> the instantiation it stands for. *)
  seed_owner: HashTable.t string (name & list cty);
  (* Instantiation key -> its declaration and arguments, for [run]'s result. *)
  insts:  HashTable.t string (name & list cty);
  clones: ref (list dtype);
  (* Instantiations whose body has not been built yet.  Building one can
     demand others, hence a worklist rather than recursion. *)
  todo:   ref (list (name & name & list cty));
  (* Section 64.  Every external declaration, by name, and the clones made
     of the polymorphic ones.  An external that still has [dx_typars] when
     the IR exists is one the extractor could not specialize, because the
     calls to it were synthesized by a rule and so were never F* call sites
     with arguments to read.  They are ordinary [EQual] type applications by
     now, though, which is all this pass ever needs. *)
  exts:      HashTable.t string dexternal;
  ext_names: HashTable.t string name;
  (* Referenced with *no* type arguments, which is the only way dropping the
     polymorphic declaration can leave something dangling. *)
  ext_bare:  HashTable.t string bool;
  ext_clones: ref (list dexternal);
}

(* An external is realized by hand-written code in the target language, which
   this pass cannot rewrite: if [FStar.String.concat] is realized at
   ['a list], then [list] has to stay one polymorphic declaration and every
   use of it has to agree.  So a type mentioned in an external's signature is
   frozen, along with everything reachable from it.  In C, where nothing is
   realized polymorphically, this set is empty.

   A [Realized] or [Imported] type declaration is frozen for the same reason,
   and more directly: its representation is fixed outside this program -- by
   the hand-written OCaml, or by the unit that already compiled it -- and it
   is not emitted here, so a clone of it would be a name that no module
   defines.  [FStar.Pervasives.Native]'s [option] and [tupleN] are the ones
   that matter: without this, [option int] asked for a clone
   [FStar_Pervasives_Native.option__int] that the realization has never heard
   of, and every module using one failed to compile.

   Only on the OCaml path.  [Realized] records that a *hand-written OCaml*
   module defines the type (section 8.2); the C backends link none of them and
   emit the declaration themselves, so there freezing would leave a type
   variable behind and C has no representation for one.

   A [Modelled] declaration (section 20) is frozen on every path, and for a
   sharper reason than the others: karamel matches a slice as an *application*
   of its lid, and an application with no arguments is not one, so the type
   has to keep its parameter or the hook cannot fire.  The transitivity earns
   its keep here -- a struct with a slice field must not be cloned
   per-instantiation either, or karamel's lifetime fixpoint would not find the
   [TApp] inside it. *)
let freeze_realized () : ML bool = Options.codegen () = Some Options.OCaml

(* Section 47.2.  An external type's C spelling is a fixed string -- the
   [custard_extern] target, taken verbatim since §45.1 -- and it does not
   depend on the type's arguments, because there is nowhere in a target string
   for an argument to go.  ([TExtern] indexed by its arguments was proposed in
   round 45 and withdrawn in the same round.)

   So [frag half FragA 16 16 16 RM] and [frag half FragAcc 16 16 16 LAcc] are
   both `auto&', and the arguments are F*-side indices that C never sees.
   Dropping them here is what makes the type printable at all: [decl_of]
   resolves an external only at [TApp (n, [])], and any application at all was
   "the polymorphic type ... has no C representation".

   This also retires a freeze that was over-broad.  A type mentioned in an
   external's signature is frozen (below) on the reasoning that a clone of it
   would name a declaration the realization does not define -- true in general,
   and vacuous when the type carries its own C name, since every clone would
   spell the same target.  Now no clone is requested, so there is nothing to
   freeze.  The workaround was an unindexed external plus an abbreviation
   carrying the indices; that still works and is arguably better style, but it
   is no longer forced. *)
let is_extern_type (st:state) (n:name) : ML bool =
  match HashTable.try_find st.types (string_of_name n) with
  | Some d -> d.dt_flags |> List.existsb Extern?
  | None -> false

(* Section 69.  An external type whose target *is* indexed by its arguments.
   The paragraph above says an external's arguments are dropped because there
   is nowhere in a target string for one to go; a template is exactly the
   target string that has somewhere, so for one of those they are kept. *)
let is_template_type (st:state) (n:name) : ML bool =
  match HashTable.try_find st.types (string_of_name n) with
  | Some d -> Some? (extern_template_of_flags d.dt_flags)
  | None -> false

let is_poly (st:state) (n:name) : ML bool =
  if Some? (HashTable.try_find st.frozen (string_of_name n)) then false
  else match HashTable.try_find st.types (string_of_name n) with
  | Some d -> Cons? d.dt_params
  | None -> false

(* An external the extractor left polymorphic.  [dx_typars] is empty for every
   external that reached its instantiations through [margs], so this is exactly
   the rule-synthesized case. *)
let is_poly_extern (st:state) (n:name) : ML bool =
  match HashTable.try_find st.exts (string_of_name n) with
  | Some d -> Cons? d.dx_typars
  | None -> false

(* A constructor's name is a function of its owner's, which is what lets a use
   site rename it knowing only the type. *)
let with_spec (owner:name) (n:name) : name = { n with spec = owner.spec }

(* [dt_params] are the declaration's variables in order, so the substitution is
   positional.  A length mismatch would be an extractor bug; keeping what we
   can degrades to the polymorphic behaviour rather than crashing. *)
let rec zip_params (ps:list string) (args:list cty) : list (string & cty) =
  match ps, args with
  | p :: ps, a :: args -> (p, a) :: zip_params ps args
  | _ -> []

(* -------------------------------------------------------------------- *)
(* Requesting an instantiation                                          *)
(* -------------------------------------------------------------------- *)

let rec has_tvar (c:cty) : ML bool =
  match c with
  | TVar _ -> true
  | TArrow (a, _, b) -> has_tvar a || has_tvar b
  | TTuple cs | TApp (_, cs) -> List.existsb has_tvar cs
  | TBuf c | TRef (_, c) | TInline c -> has_tvar c
  | _ -> false

(* The declaration being rewritten, for {!request}'s diagnostic. *)
let cur_decl : ref (option name) = mk_ref None

(* Section 5.0.2.  The instantiations made at a type variable, on Cherry, with
   the declaration that asked for each.  They are judged by {!check_tvar_clones}
   once their layouts are known. *)
let tvar_clones : ref (list (name & name & list cty & option name)) = mk_ref []

let taken_key (n:name) (spec:string) : ML string =
  string_of_name ({ n with spec = None }) ^ "__" ^ spec

(* Section 13.8.  Collision numbering makes a name depend on everything else
   the run instantiated, so a unit that a linked unit already named an
   instantiation for must take that name rather than recompute one. *)
let fresh_name (st:state) (key:string) (n:name) (args:list cty) : ML name =
  match HashTable.try_find st.seeds key with
  | Some nm -> nm
  | None ->
    let hint = String.concat "_" (args |> List.map (hint_of_cty hint_depth)) in
    let base = clip ((match n.spec with Some s -> s ^ "_" | None -> "") ^ hint) in
    (* Told apart by a hash of the key, not by the order of the requests: that
       order changes with any edit, and a type's name is in every file that
       uses it. *)
    let rec pick (i:int) : ML string =
      let cand =
        if i = 0 then base else
        base ^ "_" ^ name_hash key ^ (if i = 1 then "" else "_" ^ show i) in
      let k = taken_key n cand in
      if Some? (HashTable.try_find st.taken k) then pick (i + 1)
      else (HashTable.add st.taken k true; cand) in
    { n with spec = Some (pick 0) }

let request (st:state) (n:name) (args:list cty) : ML name =
  let key = key_of n args in
  match HashTable.try_find st.names key with
  | Some nm -> nm
  | None ->
    let nm = fresh_name st key n args in
    if Options.custard_cherry () && List.existsb has_tvar args then
      tvar_clones := (nm, n, args, !cur_decl) :: !tvar_clones;
    (* Register before building the body: a recursive type -- [list], whose
       [Cons] mentions [list a] -- must find this name rather than loop. *)
    HashTable.add st.names key nm;
    HashTable.add st.insts key (n, args);
    st.todo := (n, nm, args) :: !st.todo;
    nm

(* A type abbreviation is not a representation, so it is not an instantiation
   either: [bytes = list uint32] has to be looked through both to find the
   instantiation a use site means and to keep [nat] and [int] from asking for
   two different clones of the same thing.  The layout pass unfolds
   abbreviations anyway, right after this one, so nothing is lost by doing it
   here.  Fuel guards against a malformed cycle rather than a real program.

   Section 77.5.  [ctors] also unfolds a [NoUnfold] abbreviation, for
   [resolve_owner] and [shape_of]: the abbreviation owns no constructors, and
   its clone's suffix need not be its body's, so a constructor renamed after
   it can name another instance's (tests/custard/CNoUnfoldMatch.fst). *)
let rec unfold_cty (st:state) (ctors:bool) (fuel:int) (c:cty) : ML cty =
  if fuel <= 0 then c
  else match c with
  (* Section 13.8.  A linked unit's clone, named in an imported signature:
     read as the instantiation it stands for, so that it is renamed and
     matched like the same type written out. *)
  | TApp (n, []) when Some? (HashTable.try_find st.seed_owner (string_of_name n)) ->
    let p, a = Some?.v (HashTable.try_find st.seed_owner (string_of_name n)) in
    unfold_cty st ctors (fuel - 1) (TApp (p, a))
  | TApp (n, args) ->
    (match HashTable.try_find st.types (string_of_name n) with
     (* Section 115.  Not a *realized* abbreviation.  [FStar.Dyn.dyn] is a
        name for an F* model of a type whose OCaml implementation is
        hand-written; unfolding it puts the model in the emitted signature and
        the program no longer refers to the type it actually has.  A
        realization is precisely the statement that the name, not the body, is
        what the target knows.

        Only on the OCaml path, as with {!freeze_realized}: a C backend links
        no hand-written OCaml and emits the abbreviation itself, so there the
        name is just the body.  Keeping it made [FStarC.Reflection.Types.name
        & typ] and [list string & term] two different clones of [tuple2]. *)
     | Some ({ dt_body = TAbbrev _; dt_flags = fl })
       when has_flag fl Realized && freeze_realized () -> c
     (* Section 77.  The same argument as the line above, for a name the
        program gave itself rather than one a realization owns: the point of
        [--custard_no_unfold] is that the abbreviation, not the body, is what
        the target is to see. *)
     | Some ({ dt_body = TAbbrev _; dt_flags = fl })
       when has_flag fl NoUnfold && not ctors -> c
     | Some ({ dt_body = TAbbrev b; dt_params = ps }) ->
       (* An eta-contracted abbreviation -- [type t = flat_set], which binds
          nothing and stands for a type constructor -- takes more arguments
          than it has parameters, and the surplus belongs to whatever the body
          names.  It has to be attached before unfolding again, or the body
          would be unfolded with its own parameter still free (see the same
          case in {!FStarC.Custard.Layout.resolve}). *)
       let np = List.length ps in
       (* An abbreviation applied to *fewer* arguments than it has parameters
          cannot be unfolded: the body would keep the missing parameters as
          free variables, which is worse than the abbreviation it replaced.
          Only [TApp] can carry the remaining arguments, so a partial
          application stays as written. *)
       if List.length args < np then c else
       let used, extra =
         if List.length args > np then List.splitAt np args else (args, []) in
       let b = subst_cty (zip_params ps used) b in
       let b = match extra, b with
               | [], _ -> b
               | _, TApp (m, a) -> TApp (m, a @ extra)
               | _ -> b in
       unfold_cty st ctors (fuel - 1) b
     | _ -> c)
  | _ -> c

(* Replace every instantiated [TApp] by a reference to its clone.  The
   arguments are rewritten first, so [list (list int)] asks for [list__int]
   before asking for the outer one. *)
let rec mono_cty (st:state) (c:cty) : ML cty =
  (* The unfolded form is what is *returned*, not merely what is matched on:
     an abbreviation that stands for something other than a [TApp] -- [sid_t =
     U16.t] in the DICE example -- would otherwise survive, and a use site
     that wrote [option sid_t] would ask for a different clone than one that
     wrote [option U16.t] even though the two are the same type.  With
     [--custard_monomorphize_types] those are two C structs with identical
     fields and no conversion between them. *)
  let c = unfold_cty st false 100 c in
  match c with
  | TApp (n, args) ->
    if is_template_type st n
    then TApp (n, args |> List.map (mono_cty st)) else
    if is_extern_type st n then TApp (n, []) else
    let args = args |> List.map (mono_cty st) in
    if is_poly st n then TApp (request st n args, []) else
    (* Section 13.8.  An instantiation a linked unit made, of a type this one
       never declares -- [list string] in the payload of an imported
       exception.  [unfold_cty] has just read the linked unit's clone back as
       that instantiation; it has to come back to the same clone, or a type
       the link already defines is cloned again from a declaration this unit
       does not have. *)
    (match Cons? args, HashTable.try_find st.seeds (key_of n args) with
     | true, Some nm -> TApp (nm, [])
     | _ -> TApp (n, args))
  | TArrow (a, e, b) -> TArrow (mono_cty st a, e, mono_cty st b)
  | TBuf c -> TBuf (mono_cty st c)
  | TRef (k, c) -> TRef (k, mono_cty st c)
  | TInline c -> TInline (mono_cty st c)
  | TTuple cs -> TTuple (cs |> List.map (mono_cty st))
  | TVar _ | TInt _ | TFloat _ | TUnit | TExn | TAny | TConst _ -> c

(* The instantiation a use site is building or matching.  [None] means the
   type was not polymorphic, so its constructors keep their names. *)
let resolve_owner (st:state) (t:cty) : ML (option (name & list cty)) =
  match unfold_cty st true 100 t with
  | TApp (n, args) when is_poly st n -> Some (n, args)
  | _ -> None

(* The declaration a type names, and the arguments it is applied at, whether or
   not it will be cloned.  Renaming a constructor and reading its field types
   back are two different questions, and only the first of them is about
   cloning: a *frozen* [tuple2] keeps its name but its fields are still at the
   arguments the use site wrote, and answering [] for them leaves a subpattern
   matched at a bare [TVar] -- which resolves nothing, so a constructor nested
   inside it silently keeps its polymorphic name while its type is cloned. *)
let shape_of (st:state) (t:cty) : ML (option (name & list cty)) =
  match unfold_cty st true 100 t with
  | TApp (n, args) -> Some (n, args)
  | _ -> None

(* A type that is already an instance -- one a linked unit cloned, and this
   one imports under its specialized name (section 12.4) -- is not
   polymorphic, so [resolve_owner] finds no owner for it; but its
   constructors carry its suffix all the same.  The payload of an imported
   exception is the case that needs it: [FStarC.Errors.Error]'s fields are
   [tuple4@...] by the time this unit reads them, and a pattern matching them
   names [Mktuple4]. *)
let instance_owner (st:state) (t:cty) : ML (option name) =
  match mono_cty st t with
  | TApp (n, []) when Some? n.spec && Some? (HashTable.try_find st.seed_owner (string_of_name n)) -> Some n
  | _ -> None

(* [resolve_owner] hands back the arguments as they were *written*, since a
   constructor's field types have to be substituted with those.  The clone,
   though, is keyed on the rewritten arguments -- that is what [mono_cty] uses
   -- so a use site has to rewrite them before asking. *)
let request_inst (st:state) (n:name) (args:list cty) : ML name =
  request st n (args |> List.map (mono_cty st))

(* The field types of constructor [cn] of [owner] at [args] -- the types the
   subpatterns of a [PCtor] are matched at.  Read off the *original*
   polymorphic declaration, so no clone body has to exist yet. *)
(* Section 64.  The value-level twin of {!request}, and deliberately built the
   same way: one clone per distinct type vector, named from a hint so the
   output stays readable, and registered before the body so that nothing asks
   twice.

   It needs no worklist.  A type's clone can demand another type's -- [list
   (list int)] -- but an external has no body, so substituting into its
   signature is the whole of the work and can be done here. *)
let request_extern (st:state) (n:name) (args:list cty) : ML name =
  let key = key_of n args in
  match HashTable.try_find st.ext_names key with
  | Some nm -> nm
  | None ->
    let nm = fresh_name st key n args in
    HashTable.add st.ext_names key nm;
    HashTable.add st.insts key (n, args);
    (match HashTable.try_find st.exts (string_of_name n) with
     | None -> ()
     | Some d ->
       let sub = zip_params d.dx_typars args in
       st.ext_clones :=
         { d with dx_name = nm; dx_typars = [];
                  dx_ty = mono_cty st (subst_cty sub d.dx_ty) }
         :: !st.ext_clones);
    nm

(* Exception constructors' field types, which are monomorphic. *)
let exn_fields : ref (HashTable.t string (list cty)) = mk_ref (HashTable.create 0)

let ctor_fields (st:state) (owner:name) (args:list cty) (cn:name) : ML (list cty) =
  match HashTable.try_find st.types (string_of_name owner) with
  | Some ({ dt_body = TVariant cs; dt_params = ps }) ->
    let sub = zip_params ps args in
    (match cs |> List.tryFind (fun (c, _) -> string_of_name c = string_of_name cn) with
     (* [TInline] is a note to [Simplify] about how the field is stored, not
        part of its type; a subpattern is matched against the type. *)
     | Some (_, fs) -> fs |> List.map (fun (_, c) ->
                         subst_cty sub (match c with TInline c -> c | c -> c))
     | None -> [])
  (* An imported single-constructor type is already laid out as a record. *)
  | Some ({ dt_body = TRecord fs; dt_params = [] }) ->
    fs |> List.map (fun (_, c) -> match c with TInline c -> c | c -> c)
  | _ -> []

(* The same, for a record: the types its fields are matched at, by name. *)
let record_fields (st:state) (owner:name) (args:list cty) : ML (list (string & cty)) =
  match HashTable.try_find st.types (string_of_name owner) with
  | Some ({ dt_body = TRecord fs; dt_params = ps }) ->
    let sub = zip_params ps args in
    fs |> List.map (fun (f, c) ->
      (f, subst_cty sub (match c with TInline c -> c | c -> c)))
  | _ -> []

(* -------------------------------------------------------------------- *)
(* Rewriting the program                                                *)
(* -------------------------------------------------------------------- *)

(* The pre-rewrite type of every variable in scope.  A [PCtor] has to be
   renamed against the instantiation its scrutinee has, and the IR's only
   other candidate -- the scrutinee node's [ty] field -- is best-effort
   metadata that is often [TAny].  Binder types, by contrast, are exactly what
   this pass is rewriting, so they are known precisely. *)
type env = list (string & cty)

let lookup (env:env) (x:string) : ML (option cty) =
  match env |> List.tryFind (fun (y, _) -> y = x) with
  | Some (_, c) -> Some c
  | None -> None

(* Patterns are rewritten *top down*, against the type the scrutinee had before
   rewriting: that type says which instantiation the constructor belongs to,
   and its field types say the same for the subpatterns.  Done this way it
   needs only the original declarations, so it does not matter whether the
   clone has been built yet.

   A subpattern whose type could not be worked out is rewritten against [TAny],
   which leaves any constructor inside it alone.  That can only happen if the
   declaration table disagrees with the term, which would be an extractor bug;
   the symptom is then a dangling name in the output rather than a wrong
   one.

   The bindings a pattern introduces are returned along with it, so that a
   [match] inside a branch can be resolved the same way. *)
let rec mono_pat (st:state) (t:cty) (p:pat) : ML (pat & env) =
  let t = unfold_cty st false 100 t in
  match p with
  (* The scrutinee's type is not always known: a call to a definition that has
     not been extracted yet has type [any] (Extract.callee_sig).  A
     constructor of a type with no parameters says the type itself, and its
     field types then say the subpatterns', so a polymorphic constructor
     nested inside it is still renamed. *)
  | PCtor (cn, _) when TAny? t
                     && (match HashTable.try_find st.ctor_owner (string_of_name cn) with
                         | Some d -> Nil? d.dt_params
                         | None -> false) ->
    mono_pat st (TApp ((Some?.v (HashTable.try_find st.ctor_owner (string_of_name cn))).dt_name, [])) p
  | PCtor (cn, ps) ->
    let fields =
      match shape_of st t with
      | Some (n, args) -> ctor_fields st n args cn
      | None ->
        (match HashTable.try_find !exn_fields (string_of_name cn) with
         | Some fs -> fs
         | None -> []) in
    (* [| Sg_Let of bool & list letbinding] has one (inlined) tuple field, but
       a pattern written against a curried declaration of the same
       constructor -- the [FStar.Stubs] view of a compiler type -- has one
       subpattern per component, as the field will have once
       [Simplify.inline_fields] has spread it out. *)
    let fields =
      match fields with
      | [TApp (n, ts)] when n.ns = ["FStar"; "Pervasives"; "Native"]
                           && FStarC.Util.starts_with n.id "tuple"
                           && List.length ps > 1
                           && List.length ts = List.length ps -> ts
      (* The converse, for an imported declaration (section 116): its tuple
         field was spread out upstream, and the pattern still has one. *)
      | _ :: _ :: _ ->
        (match ps with
         | [PTuple qs] when List.length qs = List.length fields -> [TTuple fields]
         | [PCtor (tc, qs)] when tc.ns = ["FStar"; "Pervasives"; "Native"]
                              && FStarC.Util.starts_with tc.id "Mktuple"
                              && List.length qs = List.length fields ->
           [TApp ({ tc with id = "tuple" ^ show (List.length fields); spec = None }, fields)]
         | _ -> fields)
      | _ -> fields in
    let cn' =
      match resolve_owner st t with
      | Some (owner, args) -> with_spec (request_inst st owner args) cn
      | None ->
        match instance_owner st t with
        | Some o -> with_spec o cn
        | None -> cn in
    let ps', env = mono_pats st fields ps in
    (PCtor (cn', ps'), env)
  | PRecord (tn, fs) ->
    let fields =
      match shape_of st t with
      | Some (n, args) -> record_fields st n args
      | None -> [] in
    let tn' =
      match resolve_owner st t with
      | Some (owner, args) -> request_inst st owner args
      | None -> tn in
    let fs', env = List.fold_left (fun (acc, env) (f, q) ->
      let ft = (match fields |> List.tryFind (fun (g, _) -> g = f) with
                | Some (_, ft) -> ft
                | None -> TAny) in
      let q', env' = mono_pat st ft q in
      (acc @ [(f, q')], env @ env')) ([], []) fs in
    (PRecord (tn', fs'), env)
  | PTuple ps ->
    let ps', env = mono_pats st (match t with TTuple cs -> cs | _ -> []) ps in
    (PTuple ps', env)
  | POr ps ->
    (* Every branch of an [or] binds the same variables, so one pass suffices. *)
    let ps', envs = ps |> List.map (mono_pat st t) |> List.unzip in
    (POr ps', (match envs with e :: _ -> e | [] -> []))
  | PVar x -> (p, [(x, t)])
  | PWild | PConst _ -> (p, [])

and mono_pats (st:state) (ts:list cty) (ps:list pat) : ML (list pat & env) =
  match ts, ps with
  | t :: ts, p :: ps ->
    let p', e1 = mono_pat st t p in
    let ps', e2 = mono_pats st ts ps in
    (p' :: ps', e1 @ e2)
  | [], p :: ps ->
    let p', e1 = mono_pat st TAny p in
    let ps', e2 = mono_pats st [] ps in
    (p' :: ps', e1 @ e2)
  | _, [] -> ([], [])

let rec mono_expr (st:state) (env:env) (x:expr) : ML expr =
  (* A node's type is read *before* it is rewritten, since the pre-rewrite form
     is the one that still says which instantiation a constructor belongs to.
     For a variable the environment is authoritative; [ty] is the fallback. *)
  let type_of (e:expr) : ML cty =
    match e.e with
    | EVar v -> (match lookup env v with Some c -> c | None -> e.ty)
    | _ -> e.ty in
  let owner_of (t:cty) : ML (option name) =
    match resolve_owner st t with
    | Some (o, args) -> Some (request_inst st o args)
    | None -> instance_owner st t in
  let rename (t:cty) (cn:name) : ML name =
    match owner_of t with Some o -> with_spec o cn | None -> cn in
  let go = mono_expr st env in
  let e' =
    match x.e with
    | EConst _ | EVar _ | EAny | EAbort _ | EUnreachable _ -> x.e
    | EQual (n, args) ->
      let args = args |> List.map (mono_cty st) in
      (* Section 64.  The type arguments are on the node either way; what
         changes for a polymorphic external is that they now select a
         declaration instead of being coerced away against an [any]. *)
      if is_poly_extern st n
      then
        if Cons? args
        then EQual (request_extern st n args, [])
        else
          (* No type arguments to select an instantiation with, and the
             declaration this names is about to be dropped.  Recorded rather
             than reported here, because a use is not an error until we know
             the declaration really went away. *)
          (HashTable.add st.ext_bare (string_of_name n) true; EQual (n, args))
      else EQual (n, args)
    | ELet (v, t, e1, e2) ->
      ELet (v, mono_cty st t, go e1, mono_expr st ((v, t) :: env) e2)
    | EApp (h, es) -> EApp (go h, es |> List.map go)
    | EFun (bs, b) ->
      let env = (bs |> List.map (fun (b:binder) -> (b.b_name, b.b_ty))) @ env in
      EFun (bs |> List.map (fun (b:binder) -> { b with b_ty = mono_cty st b.b_ty }),
            mono_expr st env b)
    | EMatch (sc, brs) ->
      let t = type_of sc in
      EMatch (go sc, brs |> List.map (mono_branch st env t))
    | ETry (e, brs) -> ETry (go e, brs |> List.map (mono_branch st env TAny))
    | EIf (c, a, b) -> EIf (go c, go a, go b)
    | ESeq (a, b) -> ESeq (go a, go b)
    | ECtor (cn, es) -> ECtor (rename x.ty cn, es |> List.map go)
    | ERaise e1 -> ERaise (go e1)
    | ETuple es -> ETuple (es |> List.map go)
    | ERecord (n, fs) ->
      let n' = match owner_of x.ty with Some o -> o | None -> n in
      ERecord (n', fs |> List.map (fun (f, e) -> (f, go e)))
    | EProj (e, cn, f) -> EProj (go e, rename (type_of e) cn, f)
    | EDiscrim (e, cn) -> EDiscrim (go e, rename (type_of e) cn)
    | ECast (e, c) -> ECast (go e, mono_cty st c)
    | ECoerce (e, c) -> ECoerce (go e, mono_cty st c)
    | EOp (o, es) -> EOp (o, es |> List.map go)
    | EWhile (c, b) -> EWhile (go c, go b)
  in
  { x with e = e'; ty = mono_cty st x.ty }

and mono_branch (st:state) (env:env) (t:cty) (br:branch) : ML branch =
  let p, g, b = br in
  let p', bound = mono_pat st t p in
  let env = bound @ env in
  (p',
   (match g with Some g -> Some (mono_expr st env g) | None -> None),
   mono_expr st env b)

(* -------------------------------------------------------------------- *)
(* Building the clones                                                  *)
(* -------------------------------------------------------------------- *)

let rec drain (st:state) : ML unit =
  match !st.todo with
  | [] -> ()
  | (orig, nm, args) :: rest ->
    st.todo := rest;
    (match HashTable.try_find st.types (string_of_name orig) with
     | None -> ()
     | Some d ->
       let sub = zip_params d.dt_params args in
       let f (c:cty) : ML cty = mono_cty st (subst_cty sub c) in
       let body =
         match d.dt_body with
         | TAbbrev c -> TAbbrev (f c)
         | TRecord fs -> TRecord (fs |> List.map (fun (x, c) -> (x, f c)))
         | TVariant cs ->
           TVariant (cs |> List.map (fun (cn, fs) ->
                       (with_spec nm cn, fs |> List.map (fun (x, c) -> (x, f c)))))
         | TAbstract -> TAbstract in
       st.clones := { d with dt_name = nm; dt_params = []; dt_body = body }
                    :: !st.clones);
    drain st

(* -------------------------------------------------------------------- *)
(* Entry point                                                          *)
(* -------------------------------------------------------------------- *)

let run (seeds:list (string & name & list cty & name)) (reserved:list name) (imported:list decl) (prog:program) : ML (program & list (string & name & list cty & name)) =
  let st = { types  = HashTable.create 100;
             ctor_owner = HashTable.create 100;
             frozen = HashTable.create 10;
             names  = HashTable.create 100;
             taken  = HashTable.create 100;
             seeds  = HashTable.create 100;
             seed_owner = HashTable.create 100;
             insts  = HashTable.create 100;
             clones = mk_ref [];
             todo   = mk_ref [];
             exts       = HashTable.create 20;
             ext_names  = HashTable.create 20;
             ext_bare   = HashTable.create 20;
             ext_clones = mk_ref [] } in
  exn_fields := HashTable.create 20;
  tvar_clones := [];
  (* Section 13.8.  Already monomorphic, so they are never cloned; a local
     pattern on one of their constructors still needs its field types. *)
  imported |> List.iter (fun d ->
    match d with
    | DType t when None? (HashTable.try_find st.types (string_of_name t.dt_name)) ->
      HashTable.add st.types (string_of_name t.dt_name) t;
      (match t.dt_body with
       | TVariant cs -> cs |> List.iter (fun (c, _) -> HashTable.add st.ctor_owner (string_of_name c) t)
       | _ -> ())
    (* And an exception's: a handler in this unit for one a linked unit
       declares matches its payload, which is already at its instance type
       ({!instance_owner}). *)
    | DExn x -> HashTable.add !exn_fields (string_of_name x.de_name) x.de_args
    | _ -> ());
  (* A specialization [Extract] or a linked unit already named shares the
     clone's namespace -- [failwith@option_t] may be either -- and so the
     clone's C symbol. *)
  let reserve (n:name) : ML unit =
    match n.spec with
    | Some sp -> HashTable.add st.taken (taken_key n sp) true
    | None -> () in
  reserved |> List.iter reserve;
  imported |> List.iter (fun d -> reserve (name_of_decl d));
  prog |> List.iter (fun d -> reserve (name_of_decl d));
  seeds |> List.iter (fun (k, n, args, nm) ->
    if None? (HashTable.try_find st.seeds k) then begin
      HashTable.add st.seeds k nm;
      HashTable.add st.seed_owner (string_of_name nm) (n, args);
      match nm.spec with
      | Some sp -> HashTable.add st.taken (taken_key nm sp) true
      | None -> ()
    end);
  prog |> List.iter (fun d ->
    match d with
    | DExn x -> HashTable.add !exn_fields (string_of_name x.de_name) x.de_args
    | DType t ->
      HashTable.add st.types (string_of_name t.dt_name) t;
      (match t.dt_body with
       | TVariant cs -> cs |> List.iter (fun (c, _) -> HashTable.add st.ctor_owner (string_of_name c) t)
       | _ -> ());
      HashTable.add st.taken (string_of_name t.dt_name) true
    | DExternal x ->
      HashTable.add st.exts (string_of_name x.dx_name) x;
      HashTable.add st.taken (string_of_name x.dx_name) true
    | _ -> ());
  (* Freezing is transitive: a frozen [list] mentions [option] in no way here,
     but if it did, that [option] could not be cloned either. *)
  let rec freeze (fuel:int) (c:cty) : ML unit =
    if fuel <= 0 then () else
    match c with
    | TApp (n, args) ->
      let k = string_of_name n in
      args |> List.iter (freeze (fuel - 1));
      if None? (HashTable.try_find st.frozen k) then begin
        HashTable.add st.frozen k true;
        match HashTable.try_find st.types k with
        | Some d ->
          (match d.dt_body with
           | TAbbrev c -> freeze (fuel - 1) c
           | TRecord fs -> fs |> List.iter (fun (_, c) -> freeze (fuel - 1) c)
           | TVariant cs ->
             cs |> List.iter (fun (_, fs) ->
                     fs |> List.iter (fun (_, c) -> freeze (fuel - 1) c))
           | TAbstract -> ())
        | None -> ()
      end
    | TArrow (a, _, b) -> freeze (fuel - 1) a; freeze (fuel - 1) b
    | TBuf c | TRef (_, c) | TInline c -> freeze (fuel - 1) c
    | TTuple cs -> cs |> List.iter (freeze (fuel - 1))
    | TVar _ | TInt _ | TFloat _ | TUnit | TExn | TAny | TConst _ -> () in
  prog |> List.iter (fun d ->
    match d with
    | DExternal x when freeze_realized () -> freeze 100 x.dx_ty
    (* Cherry clones an exception's field types like any other: its
       constructors are local, and their layout is the clones'. *)
    | DExn e when not (Options.custard_cherry ()) -> e.de_args |> List.iter (freeze 100)
    | DType t when t.dt_flags |> List.existsb (function
                     | Modelled -> true | _ -> false) ->
      freeze 100 (TApp (t.dt_name, []))
    | DType t when freeze_realized ()
                && t.dt_flags |> List.existsb (function
                     | Realized | Imported _ -> true | _ -> false) ->
      freeze 100 (TApp (t.dt_name, []))
    | _ -> ());
  (* The polymorphic declarations are replaced by their instantiations, so they
     are dropped here and everything else is rewritten in place.  Emission
     order does not matter: [Simplify.scc] sorts the whole program
     topologically at the end of phase 4, which is after this runs. *)
  let rest = prog |> List.collect (fun d ->
    cur_decl := Some (name_of_decl d);
    match d with
    (* Section 47.2.  Kept, and with its parameters dropped so that the
       declaration agrees with the [TApp (n, [])] every use site is now
       rewritten to.  It has to be kept: the declaration is what carries the
       [Extern] flag, and [PrintC.decl_of] reads the target off it. *)
    | DType t when is_extern_type st t.dt_name -> [DType { t with dt_params = [] }]
    | DType t when Cons? t.dt_params && is_poly st t.dt_name -> []
    | DType t when Cons? t.dt_params ->
      (* Frozen: kept as it is, and its parameters with it. *)
      [DType t]
    | DType t ->
      let body = match t.dt_body with
                 | TAbbrev c -> TAbbrev (mono_cty st c)
                 | TRecord fs -> TRecord (fs |> List.map (fun (x, c) -> (x, mono_cty st c)))
                 | TVariant cs ->
                   TVariant (cs |> List.map (fun (cn, fs) ->
                               (cn, fs |> List.map (fun (x, c) -> (x, mono_cty st c)))))
                 | TAbstract -> TAbstract in
      [DType { t with dt_body = body }]
    | DLet l ->
      [DLet { l with
              dl_typars  = [];
              dl_binders = l.dl_binders |> List.map (fun (b:binder) ->
                             { b with b_ty = mono_cty st b.b_ty });
              dl_ret     = mono_cty st l.dl_ret;
              dl_body    = mono_expr st
                             (l.dl_binders |> List.map (fun (b:binder) ->
                                (b.b_name, b.b_ty)))
                             l.dl_body }]
    (* Section 64.  A polymorphic external is replaced by its instantiations,
       exactly as a polymorphic type is.  Dropping it is the point and not
       merely tidiness: its own signature still mentions the type variable,
       and there is no C for that -- keeping it would trade one error 368 for
       another on the same declaration. *)
    | DExternal x when Cons? x.dx_typars -> [DExternal x]
    | DExternal x -> [DExternal { x with dx_ty = mono_cty st x.dx_ty }]
    | DExn e -> [DExn { e with de_args = e.de_args |> List.map (mono_cty st) }]
    | DModule m ->
      [DModule { m with dm_types = m.dm_types |> List.map (fun (f, c) -> (f, mono_cty st c)) }]) in
  cur_decl := None;
  drain st;
  (* Section 64.  The polymorphic externals are dropped here rather than in
     the pass above, because "was it instantiated?" is not answerable until
     every declaration has been walked: the call that instantiates one may
     be in a definition that comes later in the list.

     Dropping an uninstantiated one is not in itself a problem: with no
     instantiation there is no call either, so nothing dangles, and a plugin
     registers its roots once for every program it is loaded into -- most of
     which will legitimately use only some of them.

     What *is* a problem is a reference carrying no type arguments, because
     that names the declaration being dropped and nothing replaces it.  That
     is a rule that forgot to put the instantiation on the [EQual] it built,
     and it is the §36.2 failure again: a dangling name whose symptom is a
     link error in generated C. *)
  let rest = rest |> List.collect (fun d ->
    match d with
    | DExternal x when Cons? x.dx_typars ->
      if None? (HashTable.try_find st.ext_bare (string_of_name x.dx_name)) then []
      else
        FStarC.Errors.raise_error0 FStarC.Errors.Codes.Error_CustardPolyExternalUnused ([
          Pprint.arbitrary_string
            ("Custard: the external " ^ string_of_name x.dx_name ^
             " is polymorphic, and it is referred to with no type \
              arguments, so there is no type to declare it at.");
          Pprint.arbitrary_string
            "A polymorphic external is emitted once per instantiation, and \
             an instantiation comes from the type arguments on the reference \
             to it.  With none, there is nothing to emit and the reference \
             would name a symbol that does not exist.";
          Pprint.arbitrary_string
            "If this is a rule, put the argument's type on the EQual node it \
             builds.  Otherwise give the declaration a monomorphic type."])
    | d -> [d]) in
  let inst (k:string) (nm:name) (acc:list (string & name & list cty & name)) : ML (list (string & name & list cty & name)) =
    match HashTable.try_find st.insts k with
    | Some (n, args) -> (k, n, args, nm) :: acc
    | None -> acc in
  (* Sorted, so that the .cui does not depend on the hash tables' order, which
     differs between a compiler built with OCaml and one built with Cherry. *)
  let named = HashTable.fold st.names inst (HashTable.fold st.ext_names inst [])
    |> List.sortWith (fun (k1, _, _, n1) (k2, _, _, n2) ->
         let c = String.compare k1 k2 in
         if c <> 0 then c else String.compare (string_of_name n1) (string_of_name n2)) in
  rest @ (List.rev !st.ext_clones |> List.map (fun d -> DExternal d))
       @ (List.rev !st.clones |> List.map (fun d -> DType d)),
  named

(* Section 5.0.2.  On Cherry a type variable is [any], so a clone at one --
   [list@'a], whose [hd] is boxed -- has a different layout from the clone a
   value was built at -- [list@int], whose [hd] is not.  Both are a
   [cherry_obj *] in C, so the program compiled and then read its fields at the
   wrong representation.  A clone that collapsed to its one field, or was
   erased, has no layout of its own: [id@'a] is just [any], and the coercions
   at its uses convert it like any other.  Everything else is refused. *)
let check_tvar_clones (infos:list (name & type_info)) : ML unit =
  List.rev !tvar_clones |> List.iter (fun (nm, n, args, decl) ->
    let k = string_of_name nm in
    match infos |> List.tryFind (fun (m, _) -> string_of_name m = k) with
    | Some (_, ({ ti_layout = L_struct _ })) ->
      FStarC.Errors.raise_error0 FStarC.Errors.Codes.Error_CustardTypeVarInstantiation ([
        Pprint.arbitrary_string
          ("Custard: the type " ^ show (TApp (n, args)) ^ " is instantiated at a \
            type variable" ^
           (match decl with
            | Some d -> " in " ^ string_of_name d
            | None -> "") ^ ".");
        Pprint.arbitrary_string
          "Cherry represents a type variable as a boxed [any], so this \
           instantiation has a different layout from the one at the concrete \
           type a value is built at, and the two cannot be told apart at \
           runtime.";
        Pprint.arbitrary_string
          "This happens when a polymorphic function is called through a \
           dictionary passed at runtime (FStar.Custard.dyn) and the method \
           builds or inspects a value of a polymorphic datatype -- for example \
           a monad instance over [option].  Make the call specializable, or \
           use a type that does not depend on the type variable."])
    | _ -> ())
