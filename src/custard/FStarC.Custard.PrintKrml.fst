(*
   Copyright 2008-2025 Microsoft Research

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
module FStarC.Custard.PrintKrml

open FStarC
open FStarC.Effect
open FStarC.List
open FStarC.Class.Show
open FStarC.Const
open FStarC.Custard.Syntax

module K    = FStarC.Custard.KrmlAst
module Krml = FStarC.Custard.KrmlAst
module HashTable = FStarC.HashTable
module BU   = FStarC.Util
module E    = FStarC.Errors
module Options = FStarC.Options
module B    = FStarC.Custard.Builtins
module Simplify = FStarC.Custard.Simplify
module PC   = FStarC.Custard.PrintC

open FStarC.Errors.Msg

(* -------------------------------------------------------------------- *)
(* Environment                                                          *)
(* -------------------------------------------------------------------- *)

(* karamel's terms are in De Bruijn form, so the only state the translation
   needs is the two scopes.  [ctor_arity] is here because karamel has no
   discriminator node: [Foo? e] has to become a match, and writing the match
   requires knowing how many fields to ignore. *)
type kenv = {
  names:      list string;
  names_t:    list string;
  ctor_arity: HashTable.t string int;
  (* An external symbol has no type-parameter list in karamel's AST -- and C has
     no polymorphism to give it one -- so a type variable in its signature is
     approximated by [any] instead of being reported as unbound. *)
  tvars_any:  bool;
}

let extend (env:kenv) (x:string) : kenv = { env with names = x :: env.names }
let extend_t (env:kenv) (x:string) : kenv = { env with names_t = x :: env.names_t }

(* The declaration being translated, for the diagnostics below.  Section 69.4:
   a free variable used to leave this backend as a bare OCaml [Failure] --
   no error number, no location, and no name to look at -- while the direct C
   backend raised a numbered error that said which definition was broken.
   The defect is the same one either way, so the message should be too. *)
let current : ref string = mk_ref "<none>"

let reject_ir (#a:Type) (what:string) : ML a =
  E.raise_error0 E.Error_CustardNoCRepresentation
    [text ("Custard: " ^ what ^ " reached the karamel backend, in "
           ^ !current ^ ".");
     text "No binder in this definition introduces it.";
     text "This is a compiler bug: please report it, with the definition \
           named above."]

let find (env:kenv) (x:string) : ML int =
  try List.index (fun y -> y = x) env.names
  with _ -> reject_ir ("the unbound variable " ^ x)

let find_t (env:kenv) (x:string) : ML int =
  try List.index (fun y -> y = x) env.names_t
  with _ -> reject_ir ("the unbound type variable " ^ x)

(* A name for a binder Custard invents, that no reference in scope can resolve
   to.  [find] takes the first match, so reusing a name already bound would
   capture every outer use of it. *)
let fresh_local (env:kenv) (base:string) : ML string =
  let rec go (n:int) : ML string =
    let x = if n = 0 then base else base ^ show n in
    if env.names |> List.existsb (fun y -> y = x) then go (n + 1) else x in
  go 0

(* -------------------------------------------------------------------- *)
(* Names                                                                *)
(* -------------------------------------------------------------------- *)

(* karamel joins an lident with underscores to make a C identifier, so the
   namespace may as well be the F* one -- and it has to be, because karamel
   recognizes its own builtins ([Prims.op_Addition], the [FStar.UInt32]
   operators, the Pulse primitives) by their fully qualified name.  Only the
   specialization suffix is new. *)
(* Section 65.2.  A datatype that contains itself, which karamel needs told
   about.

   [Prims.list]'s field [tl] has the type being declared, so a C struct for it
   is of infinite size and the compiler says so; the Rust enum has the same
   problem and rustc suggests a [Box].  karamel's answer is the [GCType] flag,
   which puts the indirection in and warns that the result needs a collector --
   and karamel's own builtin [Prims.list] carries it, which is why this never
   showed up before Custard's copies stopped colliding with those builtins.
   Custard set it on nothing, so every recursive datatype it compiled was one
   karamel could not lay out.

   Reachability rather than a direct self-reference, because mutual recursion
   between two datatypes has exactly the same problem and neither of them
   mentions itself.  The fixpoint is over the whole program's type graph and
   converges in at most one pass per type.

   *By value* only.  A type that reaches itself through a pointer, a buffer or
   a slice is already indirect and lays out perfectly well; asking karamel to
   add a second indirection changes what the type is.  [PulseSliceRec] is the
   case -- its [tree] reaches itself through a [Pulse.Lib.Slice.slice], which
   is EverParse's [cbor_raw] in miniature -- and marking it turned a
   [&[tree]] field into a [&[&[tree]]].  So the traversal descends into
   [TApp]'s arguments, since a datatype applied to a datatype does contain it,
   but stops at [TBuf], [TRef] and the modelled slice, and does not follow a
   function type at all.

   A [TApp]'s argument counts by value only at a parameter the head *uses* by
   value.  [Pulse.Lib.Slice.slice t] is a record [{ elt: t*; len: size_t }]:
   it mentions [t] only under a pointer, so [slice cbor_raw] contains no
   [cbor_raw] however the slice itself is spelled.  The krml-model test above
   catches this for the Rust backend, where the slice is a borrow karamel
   models, and not for C, where Custard emits the record and the head is an
   ordinary declaration -- EverParse's [cbor_array] holds a
   [slice cbor_raw] and was being marked, after which karamel's [GcTypes]
   pass rewrote it to a pointer and [DataTypes] met a field access on one.
   So the by-value parameter positions are a fixpoint of their own, over the
   same type graph: a parameter is by value if the body reaches it outside
   every pointer, itself passed only at by-value positions.  A head with no
   declaration here (an external type) is assumed to use all of them. *)
let type_body_ctys (t:dtype) : ML (list cty) =
  match t.dt_body with
  | TAbbrev c -> [c]
  | TRecord fs -> fs |> List.map snd
  | TVariant cs -> cs |> List.collect (fun (_, fs) -> fs |> List.map snd)
  | _ -> []

(* Which of [c]'s type variables does it reach by value, given the current
   approximation [tbl] of every head's by-value parameter positions? *)
let rec by_value_vars (tbl:HashTable.t string (list bool)) (c:cty) : ML (list string) =
  match c with
  | TVar x -> [x]
  | TApp (n, args) ->
    (* Section 20: karamel models the Pulse slice as a borrow, so a field of
       slice type holds a pointer and not the elements. *)
    if B.is_krml_model n.ns then []
    else
      let bs = HashTable.try_find tbl (string_of_name n) in
      args |> List.mapi (fun i a ->
        let by_value = match bs with
                       | None -> true
                       | Some bs -> if i < List.length bs then List.nth bs i else true in
        if by_value then by_value_vars tbl a else [])
           |> List.flatten
  | TInline c -> by_value_vars tbl c
  | TBuf _ | TRef (_, _) | TArrow _ -> []
  | _ -> []

let by_value_param_table (p:program) : ML (HashTable.t string (list bool)) =
  let params : HashTable.t string (list string) = HashTable.create 100 in
  let bodies : HashTable.t string (list cty) = HashTable.create 100 in
  let tbl    : HashTable.t string (list bool) = HashTable.create 100 in
  let _ = p |> List.iter (fun d ->
            match d with
            | DType t ->
              let n = string_of_name t.dt_name in
              HashTable.add params n t.dt_params;
              HashTable.add bodies n (type_body_ctys t);
              HashTable.add tbl n (t.dt_params |> List.map (fun _ -> false))
            | _ -> ()) in
  (* Monotone in the number of positions marked, so it terminates; the keys are
     fixed and each pass can only turn a [false] into a [true]. *)
  let rec fixpoint () : ML unit =
    let changed = HashTable.keys tbl |> List.map (fun n ->
      let ps  = match HashTable.try_find params n with Some ps -> ps | None -> [] in
      let cur = match HashTable.try_find tbl n with Some bs -> bs | None -> [] in
      let vars = match HashTable.try_find bodies n with
                 | Some cs -> cs |> List.collect (by_value_vars tbl)
                 | None -> [] in
      let next = ps |> List.map (fun x -> List.mem x vars) in
      if next = cur then false
      else (HashTable.add tbl n next; true)) in
    if List.existsb (fun b -> b) changed then fixpoint () in
  fixpoint ();
  tbl

let rec by_value_names (tbl:HashTable.t string (list bool)) (c:cty) : ML (list string) =
  match c with
  | TApp (n, args) ->
    if B.is_krml_model n.ns then []
    else
      let bs = HashTable.try_find tbl (string_of_name n) in
      string_of_name n :: (args |> List.mapi (fun i a ->
        let by_value = match bs with
                       | None -> true
                       | Some bs -> if i < List.length bs then List.nth bs i else true in
        if by_value then by_value_names tbl a else [])
                                |> List.flatten)
  | TInline c -> by_value_names tbl c
  | TBuf _ | TRef (_, _) | TArrow _ -> []
  | _ -> []

let rec_type_table (p:program) : ML (HashTable.t string bool) =
  let by_value = by_value_param_table p in
  let refs : HashTable.t string (list string) = HashTable.create 100 in
  let _ = p |> List.iter (fun d ->
            match d with
            | DType t ->
              let body = type_body_ctys t |> List.collect (by_value_names by_value) in
              HashTable.add refs (string_of_name t.dt_name) body
            | _ -> ()) in
  let out : HashTable.t string bool = HashTable.create 20 in
  let _ = HashTable.keys refs |> List.iter (fun start ->
            let seen : HashTable.t string bool = HashTable.create 20 in
            let rec go (n:string) : ML bool =
              if n = start && Some true = HashTable.try_find seen n then true
              else if Some true = HashTable.try_find seen n then false
              else begin
                HashTable.add seen n true;
                match HashTable.try_find refs n with
                | None -> false
                | Some ns -> ns |> List.existsb (fun m -> m = start || go m)
              end in
            match HashTable.try_find refs start with
            | Some ns when ns |> List.existsb (fun m -> m = start || go m) ->
              HashTable.add out start true
            | _ -> ()) in
  out

let rec_types : ref (HashTable.t string bool) = mk_ref (HashTable.create 0)


(* Section 77.  A type abbreviation nothing refers to is dropped on the Rust
   backend.

   Custard has no *use* of an abbreviation to emit: {!Layout.resolve} unfolds
   every one at every occurrence, so a [TAbbrev] declaration reaching here is
   already dead by construction unless some other declaration names it -- and
   the only way that happens is [Realized], which [resolve] deliberately does
   not unfold.  Emitting the dead ones was harmless in C, where a [typedef] is
   structurally transparent, and it is not harmless in Rust.

   karamel's monomorphization (Monomorphization.ml, the
   [DType (lid, _, 0, 0, Abbrev (TApp _ | TCgApp _))] case) reads an
   abbreviation of an *applied* type as the name the programmer has chosen for
   that instance, and registers [lid] in its [state] table under the key
   [(head, args)].  Registration is by declaration and not by use, so every
   later occurrence of that instance anywhere in the program is rewritten to
   [TQualified lid] -- including occurrences Custard wrote structurally and
   meant structurally.  For most heads that is exactly right and is how a
   consumer names a monomorphic instance.  It is wrong for the heads karamel's
   Rust backend translates *natively*: [AstToMiniRust.translate_type_with_config]
   sends [Pulse.Lib.Slice.slice t] to [Ref (_, Shared, Slice t)] by a
   structural arm that never consults its [types] environment, while
   [TQualified lid] goes through [lookup_type] to [Name lid].  The two arms
   then disagree about one and the same type and [possibly_convert] falls
   through to "type mismatch; t=&[u8] ... t_ret=m::ugly".

   So a single [let ugly = S.slice U8.t] anywhere in the program is enough to
   break every unrelated function that takes a slice, whether or not the
   abbreviation is used.

   Only abbreviations of a *modelled* head are dropped, and only unreferenced
   ones.  karamel's rewrite is right for every other head and is how a
   consumer names a monomorphic instance -- section 70.1 roots an
   abbreviation precisely so that [iter_t] is what the header says instead of
   a mangled internal encoding, and that must keep working.  The modelled
   heads are exactly the ones the Rust backend also translates structurally,
   so they are exactly the ones where the two answers can differ.  Dropping
   one changes no type Custard emits: the alias was equal to its body, and
   every occurrence already prints as the body. *)
let dead_abbrev_table (p:program) : ML (HashTable.t string bool) =
  let out : HashTable.t string bool = HashTable.create 20 in
  if Options.codegen () <> Some Options.KrmlRust then out
  else begin
    let modelled_abbrev (t:dtype) : ML bool =
      match t.dt_body with
      | TAbbrev (TApp (n, _)) -> B.is_krml_model_name n.ns n.id
      | _ -> false in
    let is_cand (d:decl) : ML bool =
      match d with
      | DType t -> Some true = HashTable.try_find out (string_of_name t.dt_name)
      | _ -> false in
    p |> List.iter (fun d ->
      match d with
      | DType t when modelled_abbrev t -> HashTable.add out (string_of_name t.dt_name) true
      | _ -> ());
    (* Dropping one candidate can make another unreferenced, so this is a
       fixpoint and not a sweep.  Each round drops at least one candidate or
       stops, hence the bound. *)
    let rec go (fuel:int) : ML unit =
      if fuel <= 0 then () else begin
        let changed = mk_ref false in
        p |> List.iter (fun d ->
          if is_cand d then () else
            Simplify.decl_deps d |> List.iter (fun n ->
              if Some true = HashTable.try_find out n then begin
                HashTable.remove out n; changed := true
              end));
        if !changed then go (fuel - 1)
      end in
    go (List.length p + 1);
    out
  end

let dead_abbrevs : ref (HashTable.t string bool) = mk_ref (HashTable.create 0)


(* Section 65.1.  The declarations Custard compiles whose lident karamel
   already has a definition for.

   karamel prepends its own [Prims] to every program it is given
   ([Builtin.prepare]: "prims is a special-case, as it is not extracted by
   F*"), and that [Prims] defines [list], [dtuple2] and the [Mkdtuple2]
   projectors.  It is a reasonable thing for karamel to do, because in the ML
   pipeline nothing else defines them.  Custard is whole-program and compiles
   them from their F* sources, so both definitions arrive, under one lident,
   and they do not agree: karamel's [dtuple2] is a variant with fields [fst]
   and [snd], F*'s is a record with [_1] and [_2].

   Which of the two wins is not something either side chose.  The symptom is
   karamel's checker rejecting Custard's *own* code against karamel's
   definition of Custard's own type -- "record or union type data Mkdtuple2
   { fst; snd } doesn't have a field named _2" -- naming a declaration whose
   two halves are individually correct.

   So Custard's copies move out of the way.  The predicate is
   {!B.is_realized_module}, which is the same one {!FStarC.Custard.Split} uses
   to put those declarations in a file of their own; this makes the lident
   agree with the file rather than adding a second rule.  Only declarations
   Custard actually emits a body for are in the table: an external or a
   modelled type resolves to a definition someone else wrote, and renaming it
   would be renaming away from that definition rather than towards it.

   Moved by lowercasing the namespace: [Prims.list] becomes [prims.list],
   printed [prims_list].  An F* module name is capitalized, so no F* module
   can be called that, and neither can karamel's own [Prims]. *)
let shadowed : ref (HashTable.t string bool) = mk_ref (HashTable.create 0)

let lident_of_name (n:name) : ML K.lident =
  (* Every value name reaches karamel through here, which is what
     [B.krml_compat_name] needs: mapping a reference but not the declaration it
     resolves to renames the use away from its own definition.  Before the
     specialization suffix, since the table is keyed on the source name. *)
  let ns, id = B.krml_compat_name n.ns n.id in
  let id = match n.spec with
           | None -> id
           | Some s -> id ^ "__" ^ s in
  let ns = if Some true = HashTable.try_find !shadowed (string_of_name n)
           then List.map String.lowercase ns else ns in
  (ns, id)

(* The external types of the program being printed, by mangled name, mapped to
   the C name they are declared under.  karamel does not prefix an lident whose
   namespace is empty, so an entry here reaches the C output verbatim. *)
let extern_types : ref (HashTable.t string string) = mk_ref (HashTable.create 0)

let type_lident_of_name (n:name) : ML K.lident =
  let lid = lident_of_name n in
  match HashTable.try_find !extern_types (string_of_name n) with
  | Some t -> ([], t)
  | None -> lid

(* Section 45.3.  The same table for external *values*, which did not have
   one.  The [DExternal] was emitted under the [@@custard_extern] target and
   every call site was emitted under the F* name, so the translation unit
   declared one symbol and called another: nothing defined the name that was
   called, nothing called the name that was declared, and karamel had no
   reason to complain about either.  A link error at best. *)
let extern_values : ref (HashTable.t string string) = mk_ref (HashTable.create 0)

let value_lident_of_name (n:name) : ML K.lident =
  match HashTable.try_find !extern_values (string_of_name n) with
  | Some t -> ([], t)
  | None -> lident_of_name n

(* [FStar.Pervasives.Native.tupleN] and its constructor, recognized by name
   because that is all a printer has.  Only ever true on the Rust path: on
   every other the declaration is compiled and these are ordinary names. *)
let is_tuple_type_name (n:name) : ML bool =
  n.ns = ["FStar"; "Pervasives"; "Native"] &&
  FStarC.Util.starts_with n.id "tuple" &&
  Options.codegen () = Some Options.KrmlRust

let is_tuple_ctor_name (n:name) : ML bool =
  n.ns = ["FStar"; "Pervasives"; "Native"] &&
  FStarC.Util.starts_with n.id "Mktuple" &&
  Options.codegen () = Some Options.KrmlRust

(* Section 92.  A constructor's name inside a variant, without the namespace
   the mangled name carries.  A variant's arms are scoped to the variant --
   there is no way to name [Some] outside the [option] it belongs to, in C
   where karamel builds the tag out of the type's lident and the arm's name,
   or in Rust where it prints as [option__uint8_t::Some].  So the namespace
   adds nothing but length, and it is the difference between a generated
   [enum] that a hand-written consumer can name and one it cannot: karamel's
   own extraction writes [None], and a snapshot consumer pattern-matching on
   it does not build against [FStar_Pervasives_Native_None].

   The specialization hint stays, because that part is not redundant: two
   monomorphizations of one constructor are two different arms.  Only the
   *emitted* name changes; the arity table stays keyed on the mangled name,
   since that one is global and two unrelated types may each have an [A]. *)
let ctor_name (n:name) : ML string =
  match n.spec with
  | None -> n.id
  | Some s -> n.id ^ "__" ^ s

(* Section 38.  karamel's [width] carries the two float formats itself, so
   this is a rename and nothing more. *)
let krml_fwidth (fw:fwidth) : ML K.width =
  match fw with
  | Float32 -> K.Float32
  | Float64 -> K.Float64
  (* Section 66.  karamel's [width] has no 16-bit float, and inventing one
     here would mean emitting a [K.Float32] that is not one. *)
  | Float16 | BFloat16 ->
    FStarC.Errors.raise_error0 FStarC.Errors.Codes.Error_CustardNoCRepresentation [
      FStarC.Errors.Msg.text
        ("Custard: " ^ fwidth_to_string fw ^ " has no krml representation.");
      FStarC.Errors.Msg.text
        "karamel's IR has no 16-bit floating-point width (section 66).";
      FStarC.Errors.Msg.text
        "Extract with --codegen C, which emits these as a two-byte \
         struct with the arithmetic in the support header." ]

(* Section 43.2.  karamel's [EConstant] carries the literal as text, and what
   may go in that text depends on who reads it back.

   The Rust backend prints it very nearly verbatim, and Rust spells every base
   exactly as F* does, so Rust keeps all four.  karamel's C path does not print
   it verbatim -- something on the way renormalizes -- and an octal [017] comes
   back out as decimal *seventeen*.  So the C path is given only the base that
   survives the trip, and decimal for the rest.  A base is for the reader; the
   value is not negotiable. *)
let krml_int_lit (v:int) (b:int_base) : ML string =
  if Options.codegen () = Some Options.KrmlRust then int_lit_to_string v b
  else match b with
       | Hex -> int_lit_to_string v Hex
       | _   -> int_lit_to_string v Dec

(* Rejection, hoisted above its first use: section 125.5's special float
   values are refused here, and that is the earliest refusal in the file. *)

(* Section 44.1.  A construct karamel's AST cannot hold has to stop the
   extraction, and it has to say so the way the C backend says it: a numbered
   diagnostic naming the construct, not a [failwith].  The three sites that
   used one also said "the C backend" from a file that is not it, which sends
   a reader looking in the wrong printer.

   Section 46.3.  Whether the *other* backend accepts the construct is a fact
   about each site, not about the karamel backend, so each site says it.  The
   shared sentence used to hedge with "may", and the hedge was wrong at four
   of the six sites: only a string and a float pattern survive the crossing.
   Sending a reader to a backend that will refuse them too is a worse answer
   than saying there is nowhere to go. *)
let krml_reject_with (#a:Type) (what:string) (where:string) : ML a =
  E.raise_error0 E.Error_CustardNoCRepresentation
    [text ("Custard: " ^ what ^ " has no karamel representation.");
     text ("The karamel backend's AST has no node for it, so there is no \
            translation to give.  " ^ where)]

(* The construct is karamel's limitation alone. *)
let krml_reject_c_ok (#a:Type) (what:string) : ML a =
  krml_reject_with what
    "The direct C backend (--codegen C) does accept it."

(* No backend has it; the program has to change. *)
let krml_reject (#a:Type) (what:string) : ML a =
  krml_reject_with what
    "The direct C backend (--codegen C) has no representation for \
     it either."

(* Section 50.2.  A third scope, which the two above cannot express.  karamel
   *does* have the construct -- its own AST holds it and its C backend emits
   it -- and what is missing is one of karamel's *targets*.  Saying "no
   karamel representation" here would send a reader to look for a node that
   is there.  Refusing per backend is §46.3 at one more level of resolution:
   which backend accepts a construct is a fact about the site, and so is
   which of karamel's own targets does. *)
let krml_reject_rust (#a:Type) (what:string) (why:string) : ML a =
  E.raise_error0 E.Error_CustardNoCRepresentation
    [text ("Custard: " ^ what ^ " has no representation in karamel's Rust \
            backend.");
     text why;
     text "Both C routes accept it: --codegen KrmlC and \
           --codegen C."]

(* Section 43.3.  karamel's C printer has no suffix for [Float32]
   (karamel/lib/PrintC.ml:245 falls through to [empty]), so a binary32 constant
   goes out bare -- which is a [double] -- and the [(float)] karamel then
   inserts fixes the type and not the value.  Decimal to binary64 to binary32
   is a double rounding, and for some decimals the two land on different
   floats.  Writing the suffix here makes the literal a [float] before the cast
   sees it, and the cast becomes the no-op it was meant to be.

   Not on the Rust path, where the suffix is [f32] and karamel writes it, and
   not at [Float64], where bare is already [double]. *)
let krml_float_lit (fw:fwidth) (v:float_lit) : ML string =
  (* Section 125.5.  karamel's [EConstant] carries the literal as *text* and
     its own [valid_float_literal] is the decimal grammar alone, so there is
     no spelling of a NaN or an infinity to hand it: karamel would emit the
     characters and the C compiler would not read them back. *)
  (match v with
   | FLNan -> krml_reject_c_ok "a NaN literal"
   | FLInf _ -> krml_reject_c_ok "an infinity literal"
   | FLNum _ -> ());
  let s = float_lit_to_string v in
  if Float32? fw && Options.codegen () = Some Options.KrmlC then s ^ "f" else s

let krml_width (sw : signedness & iwidth) : ML K.width =
  match sw with
  | (Signed, W8) -> K.Int8
  | (Signed, W16) -> K.Int16
  | (Signed, W32) -> K.Int32
  | (Signed, W64) -> K.Int64
  | (Signed, WSizet) -> K.PtrdiffT
  | (Unsigned, W8) -> K.UInt8
  | (Unsigned, W16) -> K.UInt16
  | (Unsigned, W32) -> K.UInt32
  | (Unsigned, W64) -> K.UInt64
  | (Unsigned, WSizet) -> K.SizeT
  (* Section 119.  karamel has no 128-bit width, which is why the rule that
     makes one is gated on the direct C backend.  Unreachable, and a
     [failwith] rather than a diagnostic for that reason. *)
  | (_, W128) ->
    failwith "Custard: a 128-bit machine integer reached the krml backend"

let krml_op (o:op) : ML K.op =
  match o with
  | Add -> K.Add | AddW -> K.AddW | Sub -> K.Sub | SubW -> K.SubW
  | Mult -> K.Mult | MultW -> K.MultW | Div -> K.Div | DivW -> K.DivW
  | Mod -> K.Mod
  | BOr -> K.BOr | BAnd -> K.BAnd | BXor -> K.BXor
  | BShiftL -> K.BShiftL | BShiftR -> K.BShiftR | BNot -> K.BNot
  | Eq -> K.Eq | Neq -> K.Neq | Lt -> K.Lt | Lte -> K.Lte
  | Gt -> K.Gt | Gte -> K.Gte
  | And -> K.And | Or -> K.Or | Not -> K.Not
  (* Section 49.1.  The buffer operations are karamel *expressions*
     ([EBufRead] and its siblings), not operators, so every one of them is
     handled at the [EOp] site in [krml_expr] and none reaches here.  Named
     rather than left to fall off the end: the reviewer's round-48 audit read
     this function as total over 22 operators, which it is only because the
     other eight are intercepted upstream, and that is worth saying where
     someone counting them will read it.  (Section 52.0: the count was wrong
     too.  There are 24 above, not 22.  An audit that reads a match and
     counts gets both the totality and the arity wrong in the same glance,
     which is the argument for [make check-partial] rather than for reading
     more carefully.) *)
  | BufRead | BufWrite | BufSub | BufFree | BufNull | BufIsNull
  | BufBlit | BufCreate _ | BufLit | BufUnconst ->
    failwith "Custard: a buffer operation is not a karamel operator"
  (* Section 120.  Karamel has nodes of its own for both halves of this, so
     it never reaches the operator table. *)
  | Commented _ ->
    failwith "Custard: a comment is not a karamel operator"
  | RcInc | RcDec | RefNew | RefGet | RefSet | RefPeek | RefUnpeek | Reset _ | Reuse _ | ResetFree | Update _ | IArr _ | Dyn _ | PBuf _
  | ExnRaise | ExnPending | ExnTake | ExnExit ->
    failwith "Custard: reference counting is not a karamel operator"
  | ClosureNew | ClosureCall ->
    failwith "Custard: a Pulse closure is not a karamel operator"

(* -------------------------------------------------------------------- *)
(* Types                                                                *)
(* -------------------------------------------------------------------- *)

(* The primitive types karamel knows natively.  Everything else is a
   [TQualified], which karamel resolves against the declarations we emit. *)
let is_string_cty (t:cty) : bool =
  match t with
  | TApp (n, []) ->
    None? n.spec && String.concat "." (n.ns @ [n.id]) = "Prims.string"
  | _ -> false

let prim_type (n:name) : option K.typ =
  match (if Some? n.spec then "" else String.concat "." (n.ns @ [n.id])) with
  | "Prims.unit" -> Some K.TUnit
  | "Prims.bool" -> Some K.TBool
  | "Prims.int" -> Some (K.TInt K.CInt)
  | "Prims.string" -> Some (K.TQualified (["Prims"], "string"))
  (* Section 46.2.  [FStar.Char] is a realized module (section 8.2), so its
     [char] arrived here as an opaque [TQualified] and got an opaque
     [typedef struct FStar_Char_char_s FStar_Char_char;] -- against krmllib's
     own [typedef uint32_t FStar_Char_char;] in
     [include/krml/internal/types.h], which is included unconditionally.  The
     unit did not compile, and needed no character *constant* to not compile:
     a char in argument position was enough.

     The representation was never in doubt.  krmllib says [uint32_t] and
     [PrintC.builtin_type] has said [uint32_t] since section 6; the krml path
     was the one place that had not been told.  Saying it here also retires
     the declaration, because [krml_decl] drops a [DType] whose name has a
     [prim_type] -- the type is the target's, so it is not ours to declare. *)
  | "FStar.Char.char" -> Some (K.TInt K.UInt32)
  | _ -> None

(* The definitions karamel supplies itself.  It prepends a [Prims] file of its
   own to every program ([Krml.Builtin.prepare]) holding the arithmetic on
   [Prims.int] -- which it compiles to [krml_checked_int_t], a machine integer
   with an overflow check, since C has no unbounded integer.  Custard reaches
   the same operators as ordinary externals, and emitting a declaration for
   one is a duplicate that karamel rejects outright ("duplicate global name in
   identical namespace").  Ours is the one to drop: karamel's is what its own
   translation of the *uses* refers to. *)
let karamel_declares (n:name) : ML bool =
  let ns, id = lident_of_name n in
  match String.concat "." (ns @ [id]) with
  | "Prims.op_Addition"
  | "Prims.op_Subtraction"
  | "Prims.op_Multiply"
  | "Prims.op_Division"
  | "Prims.op_Modulus"
  | "Prims.op_Minus"
  | "Prims.op_LessThan"
  | "Prims.op_LessThanOrEqual"
  | "Prims.op_GreaterThan"
  | "Prims.op_GreaterThanOrEqual"
  | "Prims.pow2"
  | "Prims.abs"
  | "Prims.strcat"
  | "Prims.string_of_int" -> true
  | _ -> false

let rec krml_typ (env:kenv) (t:cty) : ML K.typ =
  match t with
  | TUnit -> K.TUnit
  | TAny -> K.TAny
  (* karamel has no exceptions; every *use* of one is already an [EAbortS],
     so the type only has to be something it can carry. *)
  | TExn -> K.TAny
  | TInt sw -> K.TInt (krml_width sw)
  | TFloat fw -> K.TInt (krml_fwidth fw)
  | TVar x -> if env.tvars_any then K.TAny else K.TBound (find_t env x)
  | TArrow (a, _, b) -> K.TArrow (krml_typ env a, krml_typ env b)
  | TTuple ts -> K.TTuple (ts |> List.map (krml_typ env))
  (* karamel has no separate reference type: a [ref] is a one-element buffer,
     which is exactly what the operations on it already say.  But nothing
     would free an ML reference's buffer. *)
  | TRef (RGc, _) ->
    krml_reject_with "a garbage-collected reference (FStar.All.ref or \
                      FStarC.Effect.ref)"
      "Nothing would free it: use a Pulse reference, which is freed \
       explicitly, or --codegen Cherry, which counts references."
  | TBuf t | TRef (_, t) -> K.TBuf (krml_typ env t)
  (* Section 49.1.  Removed by [Simplify.inline_fields]; see the same case in
     [PrintC.decl_of]. *)
  | TInline _ ->
    failwith "Custard: an inline-field marker reached the karamel backend"
  (* Section 69. *)
  | TConst _ ->
    E.raise_error0 E.Error_CustardBadTemplateArg [
      text "Custard: an external type with a template target reached the karamel backend.";
      text "A template-id is a C++ construction: [wmma::fragment<matrix_a, \
            16, 16, 16, half, row_major>] is one type and \
            [wmma::fragment<matrix_b, ...>] another, and neither the OCaml \
            nor the karamel type language has anywhere to put the \
            arguments.  Section 69 is a C-backend feature (--codegen \
            C).";
      text "The unparameterized form still works everywhere: a \
            [@@custard_extern] target with no [{0}] placeholder names one \
            target type and its arguments are dropped." ]
  | TApp (n, args) when Cons? args &&
                        (match HashTable.try_find !extern_types (string_of_name n) with
                         | Some t -> is_template (template_of_string t)
                         | None -> false) ->
    E.raise_error0 E.Error_CustardBadTemplateArg [
      text "Custard: an external type with a template target reached the karamel backend.";
      text "A template-id is a C++ construction: [wmma::fragment<matrix_a, \
            16, 16, 16, half, row_major>] is one type and \
            [wmma::fragment<matrix_b, ...>] another, and neither the OCaml \
            nor the karamel type language has anywhere to put the \
            arguments.  Section 69 is a C-backend feature (--codegen \
            C).";
      text "The unparameterized form still works everywhere: a \
            [@@custard_extern] target with no [{0}] placeholder names one \
            target type and its arguments are dropped." ]
  | TApp (n, []) ->
    (match prim_type n with
     | Some t -> t
     | None -> K.TQualified (type_lident_of_name n))
  (* Section 20.  On the Rust path a tuple has to reach karamel as a tuple:
     [split_at]'s result is destructured by [OptimizeMiniRust.retrieve_pair_
     type], which fails -- crashes, rather than reporting -- on anything that
     is not [Tuple [t; t]].  The type stays polymorphic and undeclared
     ([Builtins.is_krml_model_name]) so that it is still an application here
     and its arguments are still visible. *)
  | TApp (n, args) when is_tuple_type_name n -> K.TTuple (args |> List.map (krml_typ env))
  | TApp (n, args) -> K.TApp (type_lident_of_name n, args |> List.map (krml_typ env))

let binder_of (env:kenv) (b:binder) : ML K.binder =
  { K.name = b.b_name; K.typ = krml_typ env b.b_ty; K.mut = false; K.meta = [] }

let dummy_binder (x:string) : K.binder =
  { K.name = x; K.typ = K.TAny; K.mut = false; K.meta = [] }

(* -------------------------------------------------------------------- *)
(* Constants                                                            *)
(* -------------------------------------------------------------------- *)

let krml_const (c:constant) : ML K.expr =
  match c with
  | CUnit -> K.EUnit
  | CBool b -> K.EBool b
  | CString s -> K.EString s
  (* karamel's [EConstant] carries the literal as text, so this is where the
     value is spelled again -- in whichever base the target reads back
     unchanged (section 43.2). *)
  | CInt (v, b, None) -> K.EConstant (K.CInt, krml_int_lit v b)
  | CInt (v, b, Some sw) -> K.EConstant (krml_width sw, krml_int_lit v b)
  | CFloat (v, fw) -> K.EConstant (krml_fwidth fw, krml_float_lit fw v)
  (* Section 46.1.  A character constant is the [uint32_t] code point that
     [prim_type] and [PrintC.constant] both already say the type is.  This was
     an [EAbortS] naming "the C backend", which was wrong twice over: it
     compiled a *Rust* program that panicked at run time, and the direct C
     backend it named is precisely the one that has always handled this. *)
  | CChar c -> K.EConstant (K.UInt32, show (FStar.Char.int_of_char c))

(* -------------------------------------------------------------------- *)
(* Patterns                                                             *)
(* -------------------------------------------------------------------- *)

(* Pattern variables are bound left to right, and the environment threaded
   through says in which order karamel will see them. *)
let rec krml_pat (env:kenv) (p:pat) : ML (kenv & K.pattern) =
  match p with
  | PWild -> (extend env "_", K.PVar (dummy_binder "_"))
  | PVar x -> (extend env x, K.PVar (dummy_binder x))
  | PConst CUnit -> (env, K.PUnit)
  | PConst (CBool b) -> (env, K.PBool b)
  | PConst (CInt (v, b, None)) -> (env, K.PConstant (K.CInt, krml_int_lit v b))
  | PConst (CInt (v, b, Some sw)) ->
    (env, K.PConstant (krml_width sw, krml_int_lit v b))
  (* Section 46.1.  Once the type is [uint32_t] a character pattern is an
     integer pattern, and refusing it here while the direct C backend matches
     on it would be the same disagreement in a new place. *)
  | PConst (CChar c) ->
    (env, K.PConstant (K.UInt32, show (FStar.Char.int_of_char c)))
  (* Section 44.1.  karamel's [pattern] has no case for a string, float or
     character constant.  This used to fall to a fresh variable pattern -- and
     a variable pattern matches *everything*, so the branch swallowed the
     scrutinee and every branch after it was dead code, with no diagnostic on
     either krml backend.  A pattern the backend cannot translate has to stop
     the extraction, as [POr] above already does: the alternative is not a
     worse translation, it is a different program.

     Section 50.2.  Which backends accept it now depends on which one is
     running.  On KrmlC a *flat* string match is desugared before reaching
     here (section 48.3), so anything that does reach here is a nested one,
     which the direct C backend refuses too.  On KrmlRust the desugaring is
     switched off wholesale, so this fires on shapes both C routes handle,
     and sending the reader to the direct C backend alone would omit the
     nearer answer. *)
  | PConst (CString _) ->
    if Options.codegen () = Some Options.KrmlRust
    then krml_reject_rust "a string pattern"
           "A flat string match is compiled to a comparison chain using \
            krmllib's __eq__Prims_string, which is C and has no Rust \
            counterpart."
    else krml_reject_c_ok "a string pattern"
  (* Unreachable from F* source: the parser refuses a float literal in pattern
     position (Error 168) for both [1.0] and [1.0f].  Kept because the IR
     admits one and a rule could build it, and [c_ok] because [PrintC.pat_tests]
     would compare it with [==]. *)
  | PConst (CFloat _) -> krml_reject_c_ok "a floating-point pattern"
  (* Section 48.1.  Dead today -- all six constants are covered above -- and
     deliberately the *strict* refusal, because the day a seventh constructor
     makes this reachable is the day someone reads it, and there is no reason
     to think the direct C backend will have grown a case for it either. *)
  | PConst _ -> krml_reject "this constant pattern"
  | PCtor (n, ps) when is_tuple_ctor_name n ->
    let env, ps = krml_pats env ps in
    (env, K.PTuple ps)

  | PCtor (n, ps) ->
    let env, ps = krml_pats env ps in
    (env, K.PCons (ctor_name n, ps))
  | PRecord (_, fs) ->
    let env, ps = krml_pats env (fs |> List.map snd) in
    (env, K.PRecord (List.zip (fs |> List.map fst) ps))
  | PTuple ps ->
    let env, ps = krml_pats env ps in
    (env, K.PTuple ps)
  (* karamel has no or-pattern; the first alternative is not a sound choice, so
     refuse rather than miscompile. *)
  | POr _ ->
    krml_reject "a pattern disjunction"

and krml_pats (env:kenv) (ps:list pat) : ML (kenv & list K.pattern) =
  match ps with
  | [] -> (env, [])
  | p :: ps ->
    let env, p = krml_pat env p in
    let env, ps = krml_pats env ps in
    (env, p :: ps)

(* -------------------------------------------------------------------- *)
(* Expressions                                                          *)
(* -------------------------------------------------------------------- *)

let rec krml_expr (env:kenv) (e:expr) : ML K.expr =
  match e.e with
  | EConst c -> krml_const c
  | EVar x -> K.EBound (find env x)
  | EQual (n, []) -> K.EQualified (value_lident_of_name n)
  | EQual (n, tys) ->
    K.ETypApp (K.EQualified (value_lident_of_name n),
               tys |> List.map (krml_typ env))

  | ELet (x, t, e1, e2) ->
    let b = { K.name = x; K.typ = krml_typ env t; K.mut = false; K.meta = [] } in
    K.ELet (b, krml_expr env e1, krml_expr (extend env x) e2)

  | EApp (hd, args) -> K.EApp (krml_expr env hd, args |> List.map (krml_expr env))

  | EFun (bs, body) ->
    let env' = bs |> List.fold_left (fun env (b:binder) -> extend env b.b_name) env in
    K.EFun (bs |> List.map (binder_of env), krml_expr env' body, krml_typ env body.ty)

  (* Section 48.3.  karamel's [pattern] cannot hold a string constant, but that
     is a fact about its *patterns*, not about strings: karamel compares two of
     them properly, through [__eq__Prims_string], which krmllib realizes as
     [strcmp (...) == 0].  So a match on a string becomes the same if-chain
     [PrintC.pat_tests] already builds for the direct C backend, and the
     refusal that used to stand here goes away.

     Deliberately narrow.  Only a match whose *scrutinee* is a string and whose
     every pattern is a string constant, a variable or a wildcard is rewritten;
     a string constant nested inside a constructor pattern is still refused,
     because getting that right means compiling patterns in general and the
     refusal is honest in the meantime.  The subset is what F* source produces
     for a string match. *)
  | EMatch (scrut, brs) when is_string_match scrut brs ->
    string_match env scrut brs

  | EMatch (scrut, brs) ->
    K.EMatch (krml_expr env scrut, brs |> List.map (krml_branch env))

  | EIf (c, t, f) -> K.EIfThenElse (krml_expr env c, krml_expr env t, krml_expr env f)

  (* [ESequence] is variadic in karamel, but nesting is equivalent and keeps
     this a local rewrite.  karamel requires every element but the last to
     have type unit, though, so a discarded value has to be bound instead. *)
  | ESeq (e1, e2) when e1.ty = TUnit ->
    K.ESequence [krml_expr env e1; krml_expr env e2]
  | ESeq (e1, e2) ->
    (* [TAny] rather than [krml_typ env e1.ty]: a discarded value's type is of
       no interest to anyone, and Custard is happy to leave a call's result
       type as [TAny], which would then clash with what karamel infers.

       Except for a pointer, where what karamel infers is wrong for us.  A
       discarded [let mut x = e] -- Pulse allows one, and EverParse's
       [cbor_validate_det'] has one -- reaches karamel as a stack allocation
       of one element, and [Checker.best_buffer_type] reads an untyped binder
       bound to one as an *array*, [bool[1]], not a pointer.  karamel then
       rewrites size-one stack arrays back into scalars whose address is
       taken, replacing the [ignore] argument with [&x] while leaving the type
       argument saying [bool[1]], and its own checker rejects the result.
       Annotating the binder is enough: with the type given, nothing is
       inferred and the rewrite and the annotation agree.

       The name matters, and must not be [_].  karamel's use analysis, finding
       the binder unread, rewrites the binding into [let b = e1 in ignore b],
       and its Rust backend prints a binder's name verbatim: a binder named
       [_] then yields [ignore(_)], and [_] is not an expression in Rust.  (In
       C it is harmless, because that backend renames.)  Any ordinary
       identifier works, and karamel prepends its own [_] if the binder really
       does end up unread, which is what Rust wants anyway.

       Freshened against the enclosing scope because [find] resolves a
       reference by the *first* matching name: [Rename] gives a local its bare
       source spelling, so a program with its own [uu__discarded] in scope would
       otherwise have every reference to it captured by this binder. *)
    let x = fresh_local env "uu__discarded" in
    let t = match e1.ty with
            | TBuf _ | TRef (_, _) -> krml_typ env e1.ty
            | _ -> K.TAny in
    let b = { K.name = x; K.typ = t; K.mut = false; K.meta = [] } in
    K.ELet (b, krml_expr env e1, krml_expr (extend env x) e2)

  | ECtor (n, args) when is_tuple_ctor_name n ->
    K.ETuple (args |> List.map (krml_expr env))

  | ECtor (n, args) ->
    K.ECons (krml_typ env e.ty, ctor_name n, args |> List.map (krml_expr env))

  | ETuple es -> K.ETuple (es |> List.map (krml_expr env))

  | ERecord (_, fs) ->
    K.EFlat (krml_typ env e.ty, fs |> List.map (fun (f, x) -> (f, krml_expr env x)))

  | EProj (e1, _, f) -> K.EField (krml_typ env e1.ty, krml_expr env e1, f)

  (* karamel has no discriminator, so [Foo? e] becomes a match whose first
     branch ignores all of [Foo]'s fields and whose second is a catch-all --
     which in karamel is a variable pattern, there being no wildcard. *)
  | EDiscrim (e1, n) ->
    let arity = match HashTable.try_find env.ctor_arity (mangled_name n) with
                | Some n -> n
                | None -> 0 in
    let wilds = List.map (fun _ -> K.PVar (dummy_binder "_")) (repeat_unit arity) in
    K.EMatch (krml_expr env e1,
              [ (K.PCons (ctor_name n, wilds), K.EBool true);
                (K.PVar (dummy_binder "_"), K.EBool false) ])

  (* Karamel has the one node; the distinction has already done its work in
     the passes above, and both are a cast in the C it emits. *)
  | ECast (e1, t) | ECoerce (e1, t) -> K.ECast (krml_expr env e1, krml_typ env t)

  (* The buffer operations are karamel nodes rather than operators: the C
     backend needs to see the address computation, not a call. *)
  | EOp ({ po_op = BufCreate l }, [init; len]) ->
    K.EBufCreate ((match l with LStack -> K.Stack | LHeap -> K.ManuallyManaged),
                  krml_expr env init, krml_expr env len)
  | EOp ({ po_op = BufRead }, [b; i]) ->
    K.EBufRead (krml_expr env b, krml_index env b i)
  | EOp ({ po_op = BufWrite }, [b; i; v]) ->
    K.EBufWrite (krml_expr env b, krml_index env b i, krml_expr env v)
  | EOp ({ po_op = BufSub }, [b; i]) ->
    K.EBufSub (krml_expr env b, krml_index env b i)
  | EOp ({ po_op = BufFree }, [b]) -> K.EBufFree (krml_expr env b)
  | EOp ({ po_op = BufNull }, []) ->
    K.EBufNull (match e.ty with TBuf t | TRef (_, t) -> krml_typ env t | _ -> K.TAny)
  | EOp ({ po_op = BufIsNull }, [b]) ->
    (* karamel has no [is_null], so compare against a null of the same type.
       Equality on pointers is the *polymorphic* one, and karamel types that
       only through an explicit type application naming the operand type -- as
       the [Eq]/[Neq] case below does.  Left as a bare [EOp (Eq, Bool)] the
       checker reads the width as the operand type, decides the arguments
       should be booleans, and drops the whole declaration as not Low\*. *)
    let t = match b.ty with TBuf t | TRef (_, t) -> krml_typ env t | _ -> K.TAny in
    let pt = K.TBuf t in
    K.EApp (K.ETypApp (K.EOp (K.Eq, K.Bool), [pt]),
            [krml_expr env b; K.EBufNull t])
  | EOp ({ po_op = BufBlit }, [src; dst; len]) ->
    let zero = K.EConstant (K.SizeT, "0") in
    K.EBufBlit (krml_expr env src, zero, krml_expr env dst, zero, krml_expr env len)
  (* Section 71.  karamel has the node already, and [Eternal] is the lifetime
     that means static storage duration -- which is what a static array is.
     karamel's own C backend then emits the same [const] declaration this
     one's does. *)
  | EOp ({ po_op = BufLit }, elems) ->
    K.EBufCreateL (K.Eternal, elems |> List.map (krml_expr env))
  (* Section 71.  Nothing to say: karamel tracks constness itself, from the
     lifetime, and adding a cast here would only get in its way. *)
  | EOp ({ po_op = BufUnconst }, [b]) -> krml_expr env b

  (* Section 120.  Karamel distinguishes a comment wrapped around an
     expression from a standalone one, and Custard's single node covers both:
     an empty [after] on a unit operand is the standalone form, which is how
     [Pulse.Lib.Comment.comment] is built.  Emitting the wrapped form for it
     would put the comment around a [()] karamel then has to find a place
     for. *)
  | EOp ({ po_op = Commented (before, "") }, [{ e = EConst CUnit }]) ->
    K.EStandaloneComment before
  | EOp ({ po_op = Commented (before, after) }, [b]) ->
    K.EComment (before, krml_expr env b, after)

  (* Decidable equality at no particular width is *polymorphic*: karamel types
     it only through an explicit type application naming the operand type
     ([Checker.infer], the [ETApp (EOp (Eq|Neq), _)] case). *)
  (* Section 50.2.  At *string* type that equality is realized by krmllib's
     [__eq__Prims_string], which is C (krmllib/c/prims.c) and has no Rust
     counterpart.  Handed to karamel's Rust backend it does not fail, it
     crashes -- "ERROR translating type of __eq__Prims_string" and then a
     [Not_found] with no output file -- so the refusal has to be here.  This
     is the older half of the bug the string-match desugaring widened: plain
     [s = t] on strings has crashed the Rust path since strings did. *)
  | EOp ({ po_op = o; po_ty = None }, args)
      when (Eq? o || Neq? o) && Cons? args &&
           Options.codegen () = Some Options.KrmlRust &&
           (match args with a :: _ -> is_string_cty a.ty | [] -> false) ->
    krml_reject_rust "string equality"
      "It is realized by krmllib's __eq__Prims_string, a C function with no \
       Rust counterpart, so karamel's Rust backend fails to translate it."

  | EOp ({ po_op = o; po_ty = None }, args)
      when (Eq? o || Neq? o) && Cons? args ->
    let t = match args with a :: _ -> krml_typ env a.ty | [] -> K.TAny in
    K.EApp (K.ETypApp (K.EOp (krml_op o, K.Bool), [t]),
            args |> List.map (krml_expr env))

  (* An operator is a value in karamel, so it is always applied. *)
  | EOp (o, args) ->
    let w = match o.po_ty with
            | Some (PInt sw) -> krml_width sw
            | Some (PFloat fw) -> krml_fwidth fw
            | None -> (match o.po_op with
                       (* [Eq]/[Neq] at no particular width is F*'s decidable
                          equality; karamel's convention for it is [Bool]. *)
                       | And | Or | Not | Eq | Neq -> K.Bool
                       | _ -> K.CInt) in
    K.EApp (K.EOp (krml_op o.po_op, w), args |> List.map (krml_expr env))

  | EWhile (c, body) -> K.EWhile (krml_expr env c, krml_expr env body)

  | EAny -> K.EAny
  | EAbort s | EUnreachable s -> K.EAbortS s

  (* Section 46.3.  These were one [EAbortS], which is a *translation*, not a
     refusal -- and for [ETry] a translation that discards the expression it
     was protecting.  A [try safe 7ul with _ -> 99ul] whose body never raises
     became a bare abort: not the wrong answer, no answer, and karamel said
     only "the exception has no counterpart and was dropped", at Warning
     level, exit 0.

     [ETry] is refused, as the direct C backend already refuses it.  [ERaise]
     may stay an abort *because* [ETry] is refused: with no handler anywhere
     in an accepted program, every raise is uncaught, and an uncaught raise is
     abnormal termination.  That is also what keeps [krml_typ]'s
     [TExn -> TAny] honest -- the value is never inspected. *)
  | ETry _ -> krml_reject "an exception handler"
  | ERaise _ -> K.EAbortS "Custard: an uncaught exception was raised"

and is_string_match (scrut:expr) (brs:list branch) : ML bool =
  (* Section 50.2.  The chain compares with [__eq__Prims_string], which is a
     krmllib *C* primitive with no Rust counterpart, so the desugaring is
     C-only.  Ungated it turned a clean refusal into a karamel crash on the
     Rust path. *)
  Options.codegen () = Some Options.KrmlC &&
  is_string_cty scrut.ty &&
  Cons? brs &&
  brs |> List.for_all (fun (p, g, _) ->
    None? g && (match p with
                | PConst (CString _) | PVar _ | PWild -> true
                | _ -> false)) &&
  (* F* exhaustiveness gives a string match a catch-all, and without one there
     is no expression to end the chain with.  Refusing beats inventing an
     abort: an abort here would be a translation again (section 46.1). *)
  (match List.last brs with
   | (PVar _, _, _) | (PWild, _, _) -> true
   | _ -> false)

and string_match (env:kenv) (scrut:expr) (brs:list branch) : ML K.expr =
  (* The scrutinee is bound once: it may be a call, and the chain mentions it
     once per branch. *)
  (* Section 50.1.  Freshened, like every other binder Custard invents: [find]
     takes the first match, so a plain "scrut" captures every reference to a
     source variable of that name -- silently, and with the guard reading the
     scrutinee instead of the parameter. *)
  let x = fresh_local env "scrut" in
  let st = krml_typ env scrut.ty in
  let b = { K.name = x; K.typ = st; K.mut = false; K.meta = [] } in
  let env' = extend env x in
  let rec chain (brs:list branch) : ML K.expr =
    match brs with
    | [] -> krml_reject "a string match with no catch-all"
    | (PWild, _, body) :: _ -> krml_expr env' body
    | (PVar y, _, body) :: _ ->
      (* The bound name is the scrutinee, which is already in scope here. *)
      let yb = { K.name = y; K.typ = st; K.mut = false; K.meta = [] } in
      K.ELet (yb, K.EBound (find env' x), krml_expr (extend env' y) body)
    | (PConst (CString v), _, body) :: rest ->
      (* Polymorphic equality, so the type application is required: left as a
         bare [EOp (Eq, Bool)] karamel's checker reads the width as the operand
         type and drops the declaration as not Low*, exactly as the null-pointer
         case above notes. *)
      K.EIfThenElse (K.EApp (K.ETypApp (K.EOp (K.Eq, K.Bool), [st]),
                             [K.EBound (find env' x); K.EString v]),
                     krml_expr env' body,
                     chain rest)
    | _ -> krml_reject "a string pattern" in
  K.ELet (b, krml_expr env scrut, chain brs)

and krml_branch (env:kenv) (br:branch) : ML K.branch =
  let p, g, body = br in
  let env', p = krml_pat env p in
  match g with
  | None -> (p, krml_expr env' body)
  | Some _ -> krml_reject "a pattern guard"

and repeat_unit (n:int) : ML (list unit) =
  if n <= 0 then [] else () :: repeat_unit (n - 1)

(* A reference holds one value, not a run, so its read, write and address are
   all at index 0.  karamel prints [b[EZeroForDeref]] as [*b] (and
   [&b[EZeroForDeref]] as [b]), which is how C spells an access through a
   pointer to one value; a literal 0 would print as [b[0U]], which is how it
   spells the first element of an array. *)
and krml_index (env:kenv) (b:expr) (i:expr) : ML K.expr =
  match b.ty, i.e with
  | TRef (_, _), EConst (CInt (0, _, w)) ->
    (* karamel only accepts [UInt32] and [SizeT] indices. *)
    K.EZeroForDeref (match w with
                     | Some (Unsigned, WSizet) -> K.SizeT
                     | _ -> K.UInt32)
  | _ -> krml_expr env i

(* -------------------------------------------------------------------- *)
(* Declarations                                                         *)
(* -------------------------------------------------------------------- *)

let krml_flags (fs : list flag) : ML (list K.flag) =
  fs |> List.collect (fun f ->
    match f with
    | Private -> [K.Private]
    (* An erased declaration has no runtime content; telling karamel so lets it
       complain if one ever survives into C. *)
    | Erased -> [K.MustDisappear]
    (* Section 36.3.  These say nothing to Custard and everything to the C
       karamel emits, which is why they exist: a CUDA kernel *is* the
       [__global__] qualifier on its definition, and a plugin that lifts one
       has no other way to say so.  Carried through rather than interpreted --
       Custard does not know what the string means and does not need to. *)
    | Comment c -> [K.Comment c]
    | Prologue s -> [K.Prologue s]
    | Epilogue s -> [K.Epilogue s]
    | CInline -> [K.CInline]
    (* Section 68.  karamel's own [Macro], so that the two backends emit the
       same [#define] and a consumer's C does not have to know which one
       produced the header. *)
    | CMacro -> [K.Macro]
    (* karamel's own [IfDef], for the same reason: the flag only means
       anything to the pass that turns a test of the constant into a [#if]. *)
    | CIfDef -> [K.IfDef]
    (* Section 140.  karamel's own [StaticAssert], which prints the global as
       [static_assert(body, msg)] where a macro would go, and keeps it through
       bundling although nothing refers to it. *)
    | StaticAssert s -> [K.StaticAssert s]
    (* Section 51.6.  karamel's [IfDef] spells the condition as the flag's
       name, and this flag's condition is arbitrary text it has no field
       for; an [extern] it would read instead is a link error. *)
    | IfDef _ ->
      E.raise_error0 E.Error_CustardBadIfDef [
        text "Custard: [@@custard_c_ifdef] is supported by the direct-to-C \
              backend only.";
        text "With karamel, use [@@CIfDef], whose condition is the name." ]
    | _ -> [])

let with_typars (env:kenv) (ps : list string) : ML kenv =
  ps |> List.fold_left extend_t env

let krml_decl (env:kenv) (d:decl) : ML (option K.decl) =
  (match d with
   | DLet l -> current := string_of_name l.dl_name
   | DType t -> current := string_of_name t.dt_name
   | _ -> ());
  match d with
  (* A type karamel knows natively must not be redeclared: uses of it are
     translated to the native form, so the declaration would be dead at best
     and contradictory at worst. *)
  | DType { dt_name = n } when Some? (prim_type n) -> None

  (* Section 42.6.  A declaration a linked unit already compiled.  Its body is
     not here to emit -- a `.cui` strips it -- and emitting one would be the
     whole point of separate compilation undone, so what is left is the
     declaration: karamel's [DExternal], which is exactly what karamel's own
     [-library] rewrites a definition into ([Builtin.make_abstract_function_-
     or_global]).  The symbol is the home unit's, under the home unit's name,
     and the prototype comes from the interface rather than from anything this
     run derived. *)
  | DLet l when Some? (imported_unit d) ->
    (* The `.krml` format has no arity on a [DExternal] -- karamel's own
       [InputAstToAst] fills in zero for both the type and the const-generic
       one -- so a polymorphic import would reach karamel as a signature
       mentioning variables nothing binds, and karamel's checker would report
       it against a declaration this run did not write.  Say it here, where
       the unit that has to change is still the subject. *)
    if Cons? l.dl_typars then
      E.raise_error0 E.Fatal_ExtractionUnsupported [
        text ("Custard: " ^ string_of_name l.dl_name ^ " comes from a linked \
              unit and is polymorphic, which karamel's declaration form \
              cannot express.");
        text "Monomorphize it in the unit that compiles it (--custard_monomorphize_types), \
             or compile both units together."
      ];
    let env = with_typars env l.dl_typars in
    let ty = List.fold_right (fun (b:binder) acc -> K.TArrow (krml_typ env b.b_ty, acc))
                             l.dl_binders (krml_typ env l.dl_ret) in
    Some (K.DExternal (None, krml_flags l.dl_flags, value_lident_of_name l.dl_name, ty,
                       l.dl_binders |> List.map (fun (b:binder) -> b.b_name)))

  | DLet l ->
    let env = with_typars env l.dl_typars in
    let n_t = List.length l.dl_typars in
    let flags = krml_flags l.dl_flags in
    let env' = l.dl_binders |> List.fold_left
                 (fun env (b:binder) -> extend env b.b_name) env in
    let body = krml_expr env' l.dl_body in
    (match l.dl_binders with
     | [] -> Some (K.DGlobal (flags, value_lident_of_name l.dl_name, n_t,
                              krml_typ env l.dl_ret, body))
     | bs -> Some (K.DFunction (None, flags, n_t, krml_typ env l.dl_ret,
                                value_lident_of_name l.dl_name,
                                bs |> List.map (binder_of env), body)))

  (* Section 20: karamel supplies a modelled *type* itself and recognizes it at
     the use, as [TApp (lid, [t])], which [krml_typ] already emits for any
     applied name.  A declaration here would be a second and conflicting
     answer to what the type is -- karamel drops its own models' type
     declarations for exactly that reason ([Builtin.make_abstract] keeps only
     abbreviations).  The model's *operations* are a different matter and are
     emitted: karamel's checker resolves every reference before the Rust pass
     rewrites it, so dropping them is "no corresponding implementation". *)
  | DType t when has_flag t.dt_flags Modelled -> None

  (* Section 77. *)
  | DType t when Some true = HashTable.try_find !dead_abbrevs (string_of_name t.dt_name) -> None

  | DType t ->
    let env = with_typars env t.dt_params in
    let n_t = List.length t.dt_params in
    (* Section 65.2.  A type that contains itself has no layout without an
       indirection, and [GCType] is how karamel is told to put one in. *)
    let flags = krml_flags t.dt_flags
                @ (if Some true = HashTable.try_find !rec_types (string_of_name t.dt_name)
                   then [K.GCType] else []) in
    let lid = lident_of_name t.dt_name in
    (match t.dt_body with
     | TAbbrev c -> Some (K.DTypeAlias (lid, flags, n_t, krml_typ env c))
     | TRecord fs ->
       Some (K.DTypeFlat (lid, flags, n_t,
                          fs |> List.map (fun (f, c) -> (f, (krml_typ env c, false)))))
     | TVariant cs ->
       Some (K.DTypeVariant (lid, flags, n_t,
               cs |> List.map (fun (cn, fs) ->
                 (ctor_name cn,
                  fs |> List.map (fun (f, c) -> (f, (krml_typ env c, false)))))))
     | TAbstract ->
       (* An external type is declared by a header karamel does not know
          about, so emitting an abstract struct for it would be a conflicting
          redeclaration.  Its uses already print as the plain C name. *)
       if t.dt_flags |> List.existsb Extern? then None
       else Some (K.DTypeAbstractStruct lid))

  | DExternal x when None? x.dx_target && karamel_declares x.dx_name -> None

  | DExternal x ->
    (* A [@@custard_extern "f"] symbol is declared under exactly that C name;
       karamel does not prefix a lident whose namespace is empty. *)
    let lid = match x.dx_target with
              | Some t -> ([], t)
              | None -> value_lident_of_name x.dx_name in
    (* Section 20.  An ordinary external's type variables print as [TAny],
       because the hand-written realization really is polymorphic and C's
       answer to that is a void pointer.  A model's do not: karamel is going
       to rewrite every use of it into a Rust operator, and Rust has no cast
       from [any] -- the translation fails outright with "no casts in Low* ->
       Rust".  The variables it binds are the right answer, and reach karamel
       as [TBound]. *)
    let env = if has_flag x.dx_flags Modelled
              then with_typars env x.dx_typars
              else { env with tvars_any = true } in
    (* And a model is only good for the operations karamel really rewrites.
       An unrecognized one reaches Rust as a call to a function nothing ever
       defines, so say so here rather than let rustc find it. *)
    if has_flag x.dx_flags Modelled &&
       not (B.is_known_krml_model_op x.dx_name.ns x.dx_name.id)
    then E.raise_error0 E.Fatal_ExtractionUnsupported [
      text ("Custard: " ^ string_of_name x.dx_name ^ " is in a module karamel \
            models on this backend, but karamel has no translation for it.");
      text "Only the operations karamel recognizes can be used from a modelled \
           module; use the F* definition through --codegen KrmlC, or \
           extend the model in karamel."
    ];
    (* Section 45.3.  And the header that declares it.  The C backend emits
       the [@@custard_c_header] include itself; this path emitted nothing, so
       the header karamel produced declared the symbol under its own
       signature instead of using the real one, and the source that needed
       the real declaration never saw it.  karamel's [Prologue] is verbatim
       text before the declaration, which is what an include is. *)
    let flags = krml_flags x.dx_flags @
                (match x.dx_header with
                 | Some h -> [K.Prologue ("#include \"" ^ h ^ "\"")]
                 | None -> []) in
    Some (K.DExternal (None, flags, lid, krml_typ env x.dx_ty, []))

  | DExn e ->
    E.log_issue0 E.Warning_DefinitionNotTranslated [
      text ("Custard: the exception " ^ string_of_name e.de_name ^
            " has no karamel counterpart and was dropped.")
    ];
    None

  (* Section 133.  Refused by the extractor on every backend but OCaml. *)
  | DModule _ -> failwith "Custard: a functor instance reached the karamel backend"

(* -------------------------------------------------------------------- *)
(* Entry point                                                          *)
(* -------------------------------------------------------------------- *)

let ctor_table (p:program) : ML (HashTable.t string int) =
  let t = HashTable.create 100 in
  p |> List.iter (fun d ->
    match d with
    | DType { dt_body = TVariant cs } ->
      cs |> List.iter (fun (cn, fs) -> HashTable.add t (mangled_name cn) (List.length fs))
    | _ -> ());
  t

let extern_type_table (p:program) : ML (HashTable.t string string) =
  let t = HashTable.create 20 in
  p |> List.iter (fun d ->
    match d with
    | DType ty ->
      ty.dt_flags |> List.iter (fun f ->
        match f with
        | Extern (Some target, _) -> HashTable.add t (string_of_name ty.dt_name) target
        | _ -> ())
    | _ -> ());
  t

(* A global [rename_let] (a [CName] flag, which {!FStarC.Custard.Extract}
   sets for KrmlC as for direct C) names the declaration and every use of
   it exactly so: an lident with an empty namespace, which karamel prints
   unprefixed. *)
let cname_of_flags (fs:list flag) : ML (option string) =
  List.tryPick (fun f -> match f with CName s -> Some s | _ -> None) fs

(* Section 31.4.  The direct backend refuses a rename it cannot honor
   ({!FStarC.Custard.PrintC.build_renames}); karamel would print either case
   as asked, leaving the C compiler to reject it or, for two definitions of
   one name, possibly the linker to pick one.  So KrmlC refuses them too,
   with the same error and wording: a name that is not an available C/C++
   identifier, and a name two declarations request. *)
let check_krml_renames (p:program) : ML unit =
  let seen : HashTable.t string string = HashTable.create 20 in
  p |> List.iter (fun d ->
    let req = match d with
              | DExternal x -> cname_of_flags x.dx_flags
              | DLet l -> cname_of_flags l.dl_flags
              | _ -> None in
    match req with
    | None -> ()
    | Some s ->
      let src = string_of_name (name_of_decl d) in
      if not (PC.is_c_identifier s) || PC.reserved_c_name s then
        E.raise_error0 E.Error_CustardExportCollision [
          text ("Custard: rename_let on " ^ src ^ " requests `" ^ s ^
                "', which is not an available C/C++ identifier.");
          text "Choose a non-reserved name using ASCII letters, digits and \
                underscores, not starting with a digit." ];
      (match HashTable.try_find seen s with
       | Some other when other <> src ->
         E.raise_error0 E.Error_CustardExportCollision [
           text ("Custard: " ^ other ^ " and " ^ src ^ " are both named `" ^
                 s ^ "' in the generated C.");
           text "Two declarations cannot share one C name." ]
       | _ -> HashTable.add seen s src))

let extern_value_table (p:program) : ML (HashTable.t string string) =
  check_krml_renames p;
  let t = HashTable.create 20 in
  p |> List.iter (fun d ->
    match d with
    | DExternal x ->
      (match x.dx_target, cname_of_flags x.dx_flags with
       | Some target, _ when target <> "" ->
         HashTable.add t (string_of_name x.dx_name) target
       | _, Some c -> HashTable.add t (string_of_name x.dx_name) c
       | _ -> ())
    | DLet l ->
      (match cname_of_flags l.dl_flags with
       | Some c -> HashTable.add t (string_of_name l.dl_name) c
       | None -> ())
    | _ -> ());
  t

(* A karamel file name is the F* module path joined with underscores --
   [String.concat "_" module_name] in {!FStarC.Extraction.Krml.translate_module}
   -- and karamel's own [-bundle] and [-no-prefix] rebuild the same string from
   their dotted arguments before comparing ([Bundles.in_api_list]).  So the
   translation is one line, but it has to be exactly this one: a file named
   with dots matches no pattern, and the diagnostic for that is karamel saying
   the module does not exist. *)
let krml_file_name (m:string) : ML string =
  String.concat "_" (String.split ['.'] m)

let decls_of (p:program) : ML (list K.decl) =
  let env = { names = []; names_t = []; ctor_arity = ctor_table p; tvars_any = false } in
  p |> List.collect (fun d ->
    match krml_decl env d with
    | Some d -> [d]
    | None -> [])

(* Section 65.1.  Which of Custard's own declarations have to move out of
   karamel's way; see {!shadowed}.  A declaration qualifies when Custard emits
   a body for it *and* its module is one that already has a definition on this
   backend -- an external, a modelled type and a realized type all resolve to
   someone else's, and are exactly the ones that must keep their names. *)
let shadow_table (p:program) : ML (HashTable.t string bool) =
  let t = HashTable.create 20 in
  (* Section 42.6.  A declaration a linked unit compiled counts as emitted: the
     home unit's printer asked this same question about it and moved it, so the
     name in the object file this run links against is the moved one.  Asking a
     narrower question here would have the consumer reference the name the
     producer did not use. *)
  let emits (d:decl) : ML bool =
    match d with
    | DExternal _ -> false
    | DType ty -> not (has_flag ty.dt_flags Realized)
                  && not (has_flag ty.dt_flags Modelled)
    | _ -> true in
  p |> List.iter (fun d ->
    let n = name_of_decl d in
    if emits d && B.is_realized_module n.ns
    then HashTable.add t (string_of_name n) true);
  t

(* Sections 69 and 70.2.  Two C++ constructions with no counterpart here.  A
   template-id -- [wmma::fragment<matrix_a, 16, 16, 16, half,
   row_major>] -- is one, and karamel's type language has
   nowhere to put its arguments.  Two instantiations of a templated external
   type are two different target types, so dropping the arguments here would
   silently conflate them; say so instead. *)
let reject_target_only_types (p:program) : ML unit =
  p |> List.iter (fun d ->
    match d with
    | DType ty ->
      ty.dt_flags |> List.iter (fun f ->
        match f with
        | Extern (Some target, _) when is_template (template_of_string target) ->
          E.raise_error0 E.Error_CustardBadTemplateArg [
            text
              ("Custard: the external type " ^ string_of_name ty.dt_name ^
               " has a template target, and templates reached the karamel backend.");
            text
              ("Its target spelling [" ^ target ^ "] has a placeholder for an \
                argument, so two instantiations of it are two different \
                target types; karamel has no such construction.  Section 69 \
                is a C-backend feature (--codegen C).");
            text
              "The unparameterized form still works everywhere: a \
               [@@custard_extern] target with no [{0}] placeholder names one \
               target type, and its arguments are dropped." ]
        | CReference ->
          E.raise_error0 E.Error_CustardBadReference [
            text
              ("Custard: the external type " ^ string_of_name ty.dt_name ^
               " is [@@custard_c_reference], and reference bindings reached \
                the karamel backend.");
            text
              "The attribute says that values of the type are handles, so a \
               binding of one has to alias rather than copy -- which is C++ \
               [T &x = ...], and karamel has no way to spell it.  Emitting a \
               copy instead would compile and be wrong, which is the exact \
               failure the attribute exists to prevent.";
            text
              "Section 70.2 is a C-backend feature (--codegen C)." ]
        | _ -> ())
    | _ -> ())

(* Section 42.6.  The karamel file a declaration a linked unit compiled goes
   into: the one its home unit emitted it from.  karamel names the C file and
   its header after the karamel file, so a consumer that regroups an imported
   declaration would regenerate the upstream header under a second name --
   and the whole reason section 42.2 has the consumer include the producer's
   header is that two spellings of one declaration is what goes wrong.  With
   the file name kept, karamel writes the same [SepLibK.h] the producer's own
   run wrote, holding the prototypes and nothing else.

   A split producer recorded the file per declaration ([ue_home]); an unsplit
   one emitted everything into one file named after the unit. *)
let import_file (d:decl) : ML string =
  match imported_home d with
  | Some m -> krml_file_name m
  | None -> (match imported_unit d with
             | Some u -> krml_file_name u
             | None -> "Custard")

(* The file this run's own declarations go into when the output is not split.
   Named after the unit, when there is one: two units whose karamel files were
   both called [Custard] would have karamel write two different [Custard.h]s,
   and a consumer has exactly one include path. *)
let own_file () : ML string =
  match Options.custard_unit () with
  | Some u -> krml_file_name u
  | None -> "Custard"

(* Group the imported declarations by {!import_file}, preserving the order in
   which the files were first seen, and put them ahead of everything else:
   karamel reads a file list in order and a reference forward is one it has to
   resolve later. *)
let import_files (p:program) : ML (list (string & program)) =
  let chunks : HashTable.t string (ref (list decl)) = HashTable.create 20 in
  let order : ref (list string) = mk_ref [] in
  p |> List.iter (fun d ->
    if Some? (imported_unit d) then
      let f = import_file d in
      let r = match HashTable.try_find chunks f with
              | Some r -> r
              | None -> let r = mk_ref [] in
                        HashTable.add chunks f r; order := f :: !order; r in
      r := d :: !r
    else ());
  List.rev !order |> List.map (fun f ->
    (f, (match HashTable.try_find chunks f with
         | Some r -> List.rev !r
         | None -> [])))

let print_program (p:program) : ML (list Krml.file) =
  reject_target_only_types p;
  extern_types := extern_type_table p;
  extern_values := extern_value_table p;
  shadowed := shadow_table p;
  rec_types := rec_type_table p;
  dead_abbrevs := dead_abbrev_table p;
  let imports = import_files p in
  let mine = p |> List.filter (fun d -> None? (imported_unit d)) in
  (* Custard is whole-program, so unsplit there is exactly one karamel "file"
     of this run's own; karamel is free to split the C output as it likes.
     That is enough for C and not for Rust, where the karamel file is the
     crate module and [-bundle]'s patterns are written against F* module
     names: see {!print_split} and section 65. *)
  (imports |> List.map (fun (f, ds) -> (f, decls_of ds)))
  @ [(own_file (), decls_of mine)]

(* [ctor_arity] is consulted for constructors that may live in another file, so
   it is built from the whole program and not from the piece being printed;
   likewise the two extern tables, which are global refs.  Nothing else in
   [krml_decl] is per-file, which is what makes splitting a regrouping of the
   same output rather than a different translation. *)
let print_split (fs : list (string & program)) : ML (list Krml.file) =
  let whole = fs |> List.collect snd in
  reject_target_only_types whole;
  extern_types := extern_type_table whole;
  extern_values := extern_value_table whole;
  shadowed := shadow_table whole;
  rec_types := rec_type_table whole;
  dead_abbrevs := dead_abbrev_table whole;
  let arity = ctor_table whole in
  (* Section 42.6.  An imported declaration goes into the file its home unit
     emitted it from, whatever this run's split decided: [Split.avoid] moves a
     declaration out of a file name an upstream unit owns, which is right for
     the code this unit compiles and exactly wrong for the code it did not. *)
  let fs = import_files whole
           @ (fs |> List.map (fun (m, p) ->
                (krml_file_name m, p |> List.filter (fun d -> None? (imported_unit d))))) in
  fs |> List.collect (fun (m, p) ->
    let env = { names = []; names_t = []; ctor_arity = arity; tvars_any = false } in
    let ds = p |> List.collect (fun d ->
               match krml_decl env d with
               | Some d -> [d]
               | None -> []) in
    (* Section 75.3.  An empty module is kept.  karamel selects on module
       names in [-bundle] and [-no-prefix] and treats a name it was not given
       as fatal, so a module that emits nothing still has to be present for
       the consumer's flags to resolve against -- which is what karamel's own
       input, one file per module F* extracted, already gives it.  karamel
       writes no source for an empty module, so keeping it costs a record. *)
    [(m, ds)])

let write_files (fn:string) (fs : list Krml.file) : ML unit =
  FStarC.Custard.KrmlJson.write_file fn (Krml.current_version, fs)

let write_program (fn:string) (p:program) : ML unit =
  write_files fn (print_program p)
