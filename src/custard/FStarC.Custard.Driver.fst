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
module FStarC.Custard.Driver

open FStarC
open FStarC.Effect
open FStarC.List
open FStarC.Custard.Syntax
open FStarC.Errors.Msg
open FStarC.Class.Show

module HashTable = FStarC.HashTable
module BU    = FStarC.Util
module E     = FStarC.Errors
module Dep     = FStarC.Parser.Dep
module UF      = FStarC.Syntax.Unionfind
module C       = FStarC.Custard.PrintC
module Cherry  = FStarC.Custard.Cherry
module Krml    = FStarC.Custard.PrintKrml
module Extract = FStarC.Custard.Extract
module Find    = FStarC.Find
module Layout  = FStarC.Custard.Layout
module Monomorphize = FStarC.Custard.Monomorphize
module OCaml   = FStarC.Custard.PrintOCaml
module FS      = FStarC.Custard.PrintFSharp
module Loader  = FStarC.Custard.Loader
module RegEmb  = FStarC.Custard.RegEmb
module Rename  = FStarC.Custard.Rename
module Simplify = FStarC.Custard.Simplify
module Split    = FStarC.Custard.Split
module Ident   = FStarC.Ident
module TcEnv   = FStarC.TypeChecker.Env
module Unit    = FStarC.Custard.Unit
module Prof    = FStarC.Custard.Prof

(* The roots.  Section 4.4: Custard compiles what is reachable from these and
   nothing else, so anything a *hand-written* file calls has to be named,
   since no request Custard can see reaches it.  [--custard_entry] names one;
   [--custard_entrypoints] names a file of them, which is how a plugin ships
   the list of compiler symbols its own realizations call (section 12.13). *)
let entrypoints_of_file (f:string) : ML (list string) =
  if not (FStarC.Filepath.file_exists f) then
    E.raise_error0 E.Error_CustardEntryNotFound [
      text ("Custard cannot read the entry-point file " ^ f ^ ".")
    ]
  else
    BU.file_get_lines f |> List.collect (fun line ->
      let line = BU.trim_string (List.hd (BU.split line "#")) in
      if line = "" then [] else [line])

(* The names from [--custard_entrypoints] files that [--custard_entry] does
   not also give, and those it gives (see [Extract.run]). *)
let entrypoints () : ML (list Ident.lident & list Ident.lident) =
  let explicit = Options.custard_entries () in
  let bulk = Options.custard_entrypoint_files () |> List.collect entrypoints_of_file
             |> List.filter (fun s -> not (List.mem s explicit)) in
  List.map Ident.lid_of_str bulk, List.map Ident.lid_of_str explicit

let main_entry () : ML (option Ident.lident) =
  match Options.custard_main () with
  | Some s -> Some (Ident.lid_of_str s)
  | None -> None

(* -------------------------------------------------------------------- *)
(* --custard_warn_any (sections 3 and 5.4)                              *)
(* -------------------------------------------------------------------- *)

(* The two ways Custard can lose track of what a value looks like at runtime.

   [TAny] is the analogue of the ML extraction's [MLTY_Top]: a type Custard
   could not work out.  Because the program is whole and monomorphic there is
   almost always an answer, so each occurrence is a place where something went
   wrong upstream -- and, unlike the ML extraction's [Obj.magic] sprinkles,
   one that can be pointed at.

   A surviving [ECoerce] is the other half.  Section 5.4 eliminates a coercion
   when the two sides have the same layout, and fuses nested ones; what is left
   is a coercion between representations Custard believes are genuinely
   different, which in OCaml is an [Obj.magic] and in C a reinterpretation.

   An [ECast] is never reported: it is not lost information at all but the
   width conversion the source asked for, a real call into [FStar.Int.Cast].
   Keeping the two apart in the IR is what makes that a matter of which node
   this is rather than of inspecting the types on either side.

   A coercion to or from [TAny] is not reported either.  It is the
   *consequence* of a [TAny], inserted by
   {!FStarC.Custard.Simplify.coerce_prog} at exactly the boundary where one
   meets a concrete type; the [TAny] itself is reported at the binder, field
   or result carrying it, and repeating the complaint once per use would bury
   it. *)
let lost_cast (e:expr) (t:cty) : bool =
  match e.ty, t with
  | TAny, _ | _, TAny -> false
  | _ -> true

let warn_any (prog:program) : ML unit =
  let sites : ref (list string) = mk_ref [] in
  let note (s:string) : ML unit = sites := s :: !sites in
  (* Under Cherry a [TAny] is [FStar.Dyn.dyn], whose value carries its type
     information, so nothing is lost; PrintC rejects a coercion into one. *)
  let cherry = Options.custard_cherry () in
  let rec any_cty (c:cty) : ML bool =
    match c with
    | TAny -> not cherry
    | TArrow (a, _, b) -> any_cty a || any_cty b
    | TApp (_, args) -> args |> List.existsb any_cty
    | TTuple cs -> cs |> List.existsb any_cty
    | TBuf c | TRef (_, c) | TInline c -> any_cty c
    | TVar _ | TInt _ | TFloat _ | TUnit | TExn | TConst _ -> false in
  let at (where:string) (c:cty) : ML unit =
    if any_cty c then note ("the " ^ where ^ " has type " ^ show c) in
  let rec go (x:expr) : ML unit =
    (match x.e with
     | ECoerce (e1, t) when lost_cast e1 t ->
       note ("a coercion from " ^ show e1.ty ^ " to " ^ show t)
     | _ -> ());
    let sub (es:list expr) : ML unit = es |> List.iter go in
    match x.e with
    | EConst _ | EVar _ | EQual _ | EAny | EAbort _ | EUnreachable _ -> ()
    | ELet (v, t, e1, e2) -> at ("binding of '" ^ v ^ "'") t; sub [e1; e2]
    | EApp (h, es) -> sub (h :: es)
    | EFun (bs, b) ->
      bs |> List.iter (fun (b:binder) -> at ("binder '" ^ b.b_name ^ "'") b.b_ty);
      go b
    | EMatch (sc, brs) -> go sc; brs |> List.iter go_branch
    | ETry (e, brs) -> go e; brs |> List.iter go_branch
    | EIf (c, a, b) -> sub [c; a; b]
    | ESeq (a, b) -> sub [a; b]
    | ECtor (_, es) | ETuple es | EOp (_, es) -> sub es
    | ERaise e1 -> go e1
    | ERecord (_, fs) -> sub (fs |> List.map snd)
    | EProj (e, _, _) | EDiscrim (e, _) -> go e
    | ECast (e, _) | ECoerce (e, _) -> go e
    | EWhile (c, b) -> sub [c; b]
  and go_branch (br:branch) : ML unit =
    let _, g, b = br in
    (match g with Some g -> go g | None -> ());
    go b in
  prog |> List.iter (fun d ->
    sites := [];
    (match d with
     | DLet l ->
       l.dl_binders |> List.iter (fun (b:binder) ->
         at ("binder '" ^ b.b_name ^ "'") b.b_ty);
       at "result" l.dl_ret;
       go l.dl_body
     | DType t ->
       let fields (owner:string) (fs:list (string & cty)) : ML unit =
         fs |> List.iter (fun (f, c) -> at ("field '" ^ owner ^ "." ^ f ^ "'") c) in
       (match t.dt_body with
        | TAbbrev c -> at "definition" c
        | TRecord fs -> fields (string_of_name t.dt_name) fs
        | TVariant cs ->
          cs |> List.iter (fun (cn, fs) -> fields (string_of_name cn) fs)
        | TAbstract -> ())
     | DExternal x -> at "declaration" x.dx_ty
     | DExn e -> e.de_args |> List.iter (at "exception argument")
     | DModule m -> m.dm_types |> List.iter (fun (f, c) -> at ("type member '" ^ f ^ "'") c));
    (* Section 51.2, corrected in 53.3.  An external with a type parameter is
       a particular and recognizable case of this, and the generic message did
       not say so: the reader is told the declaration's type has an [any] in
       it and left to work out that the reason is polymorphism.  The first
       version of this text said an external is never specialized, which is
       false -- under [--custard_monomorphize_types] the parameters are
       substituted.  What does not happen is a per-instantiation *symbol*, so
       what the reader needs to know is that the collision is at the C name,
       and that the workaround needs [@@custard_c_header] to be a workaround
       at all. *)
    let extra =
      match d with
      | DExternal x when Cons? x.dx_typars ->
        [text ("'" ^ string_of_name x.dx_name ^ "' is external and \
                polymorphic, in " ^ show (List.length x.dx_typars) ^
               " type parameter(s): " ^ String.concat ", " x.dx_typars ^ ".");
         text "Specialization does not rescue this.  Even where the type \
               parameters are substituted -- under \
               --custard_monomorphize_types they are -- an external's C \
               declaration is a single fixed symbol with a single prototype, \
               so several instantiations collide rather than becoming \
               separate copies (error 384).  Without that flag each type \
               parameter simply becomes [any], which is this warning.";
         text "Give the parameter a concrete type.  If the C target really \
               does accept several types -- a variadic macro, say -- declare \
               one external per type vector, all with the same \
               [@@custard_extern] target name, and give each one \
               [@@custard_c_header \"...\"] as well.  The header is not \
               optional: it is what makes Custard emit no prototype of its \
               own, and without it the several declarations of one symbol are \
               what error 384 refuses."]
      | _ -> [] in
    match List.rev !sites with
    | [] -> ()
    | ss ->
      E.log_issue0 E.Warning_CustardLostRepresentation
        (text ("Custard lost the representation of " ^
               show (List.length ss) ^ " value(s) in '" ^
               string_of_name (name_of_decl d) ^ "':")
         :: (ss |> List.map (fun s -> text ("- " ^ s)))
         @ extra
         @ [text "A whole, monomorphic program mostly should not need these: \
                  each one is a place where the code generated to cross into \
                  and out of it is unchecked -- an Obj.magic in OCaml, a \
                  reinterpretation in C. Some are unavoidable, notably a class \
                  over a type constructor, which no OCaml type can name."]))

(* Check that every requested entry point actually resolves to a definition we
   can see.  Getting this wrong is by far the most likely user error, and the
   resulting "empty program" would otherwise be silent. *)
let check_entrypoints (deps:Dep.deps) (env:TcEnv.env) (roots:list Ident.lident) : ML unit =
  (* The extraction loop loads a module when it first reaches one of its
     definitions ({!FStarC.Custard.Loader}), so at this point the environment
     holds only what the driver happened to load: an entry in a module that is
     not loaded yet is not an error, and loading it here would clash with the
     interface the driver already has.  Those entries are checked after the
     fact instead, by {!Extract.run}, which reports one that produced no
     declaration.  What is worth catching early is a typo in a module the
     driver *did* load, which is the common case. *)
  roots |> List.iter (fun l ->
    (* A root may name a *module* rather than a definition (section 13.3), and
       then there is nothing to look up.  Checked first, because a module name
       need not have a namespace at all and [Ident.lid_of_ids] rejects the
       empty list. *)
    if Loader.module_is_loaded deps env (Ident.string_of_lid l) then () else
    let m = match Ident.ns_of_lid l with
            | [] -> ""
            | ns -> Ident.string_of_lid (Ident.lid_of_ids ns) in
    if m = "" || Loader.module_is_loaded deps env m then
      match TcEnv.lookup_sigelt env l with
      | Some _ -> ()
      | None ->
        E.log_issue0 E.Error_CustardEntryNotFound [
          text ("Custard entry point " ^ Ident.string_of_lid l ^ " is not in scope.");
          text "Make sure the module defining it is among the input files."
        ])

(* -------------------------------------------------------------------- *)
(* Unit interfaces (section 12)                                         *)
(* -------------------------------------------------------------------- *)

let imported_type_infos (imports:list (decl & option type_info))
  : ML (list (dtype & type_info)) =
  imports |> List.collect (fun (d, ti) ->
    match d, ti with
    | DType dt, Some ti -> [(dt, ti)]
    | _ -> [])

(* The imported declarations, which [Simplify] reads but never rewrites: a
   type's representation is settled and reaches it in the [verdicts], and a
   value's declared type is a boundary that a coercion may have to be inserted
   at (section 5.4). *)
let imported_decls (imports:list (decl & option type_info)) : ML (list decl) =
  imports |> List.map fst

(* What a unit exports.  Everything it emits, so that a downstream unit never
   has to compile any of it again -- including the re-specializations it made
   of *its* upstream's definitions, which are just as much this unit's code as
   anything else it emitted (section 12.6).

   [Inline] declarations are the exception, and are excluded rather than
   forgotten: they are the projectors and discriminators that are substituted
   at their uses and never emitted at all, so exporting one would name a symbol
   that does not exist.  A downstream unit re-derives them, which costs
   nothing.

   A [DLet]'s body is dropped.  A `.cui` is an interface: what a downstream
   unit needs is the name to call and the signature to call it at.  Keeping the
   body would invite exactly the thing separate compilation is here to prevent. *)
let unit_entries (keys:list (string & string)) (homes:HashTable.t string string)
                 (prog:program) (infos:list (name & type_info))
  : ML (list Unit.entry) =
  (* Both lookups are once per declaration over a list as long as the program,
     which is quadratic in it and was the second-largest phase of extracting
     the compiler (section 12.14).  Indexing them first makes it linear. *)
  let key_map : HashTable.t string string = HashTable.create 100 in
  (* [tryPick] takes the first match, so a later duplicate must not win. *)
  keys |> List.iter (fun (n', k) ->
    if None? (HashTable.try_find key_map n') then HashTable.add key_map n' k);
  let info_map : HashTable.t string type_info = HashTable.create 100 in
  infos |> List.iter (fun (n', ti) ->
    let k = string_of_name n' in
    if None? (HashTable.try_find info_map k) then HashTable.add info_map k ti);
  let key_of (n:name) : ML (option string) =
    HashTable.try_find key_map (string_of_name n) in
  let info_of (n:name) : ML (option type_info) =
    HashTable.try_find info_map (string_of_name n) in
  prog |> List.collect (fun d ->
    if has_flag (decl_flags d) Inline || Some? (imported_unit d) then [] else
    (* An external is a hole this unit *leaves*, not a symbol it provides: a
       hand-written realization defines it, or -- as with Pulse's checker,
       whose copy of [PulseSyntaxExtension.ASTBuilder.fsti] has no [.fst] --
       another Custard unit does.  Exporting it would tell a downstream unit
       the symbol is already compiled, and that unit would then skip the very
       definition it was there to contribute; the link would come out with a
       reference and nothing to resolve it against.  Non-owning bindings are
       published separately, without answering an implementation lookup. *)
    if DExternal? d then [] else
    (* Section 42.1.  A C unit's interface is its linking interface: what the
       header declares and nothing else.  A [static] definition offered here
       would be a symbol the consumer cannot name. A static header instead
       defines its private helpers in the consumer's translation unit, so
       their keys are reusable without changing visibility or linkage.
       A split Cherry unit's definitions are not [static], so the consumer
       can name them all and declares the ones its header does not (section
       116.1).  Types are all kept, since
       the header carries the whole type language -- and because that is what
       keeps two headers from defining one [struct] twice (section 42.2). *)
    if Options.codegen_c ()
       && not (Options.custard_static_header ())
       && (match d with DLet dl -> not (C.unit_linkable dl) | _ -> false)
    then [] else
    let d, ti =
      match d with
      | DLet dl -> DLet { dl with dl_body = unit_expr }, None
      | DType dt -> d, info_of dt.dt_name
      | _ -> d, None in
    (* Section 116.  A type needs no request to have an identity.  The clones
       [Monomorphize] makes are created long after extraction, so no request
       key names them -- and the rule below dropped them from the interface
       while exporting the public functions whose signatures mention them.  A
       consumer then had every reason to build its own [duo__uint32] and every
       right to be surprised that the header it had just included already
       defined that [struct].

       A monomorphized type's *name* is its identity.  It is derived from the
       polymorphic declaration and the type vector, but collision numbering
       makes it depend on the rest of the run too, so the unit records the
       names it chose ([ui_mono]) and a consumer reuses them.  So a type with no request key is exported under its name, in a
       namespace of its own so that it cannot be mistaken for one. *)
    let key_of (n:name) : ML (option string) =
      match key_of n, d with
      | None, DType _ -> Some (Unit.type_key n)
      | k, _ -> k in
    match key_of (name_of_decl d) with
    (* A declaration no request created -- a lambda-lifted local function, say
       -- has no key for a downstream unit to recognize it by, and so cannot be
       exported.  It is still emitted; it is just not reusable. *)
    | None -> []
    | Some k -> [{ Unit.ue_key = k; Unit.ue_decl = d; Unit.ue_type = ti;
                   Unit.ue_home =
                     HashTable.try_find homes (string_of_name (name_of_decl d)) }])

let write_unit_iface (st:Extract.state) (homes:HashTable.t string string)
                     (hdr_file:option string) (init:option string)
                     (targets:list (string & string))
                     (c_names:list (string & string))
                     (prog:program) (infos:list (name & type_info))
                     (mono:list (string & name & list cty & name))
  : ML unit =
  match Options.custard_unit () with
  | None -> ()
  | Some u ->
    let keys = HashTable.create 100 in
    Extract.exported_keys st |> List.iter (fun (n, k) -> HashTable.add keys n k);
    let names = HashTable.create 100 in
    targets |> List.iter (fun (n, c) -> HashTable.add names n c);
    let i = {
      Unit.ui_header = {
        Unit.uh_version = Unit.current_version;
        Unit.uh_name    = u;
        Unit.uh_backend = Options.codegen_name ();
        Unit.uh_options = Unit.layout_options ();
        (* Section 115.  The files this unit's IR was extracted from.
           {!Extract.loaded_digests} covers what the loader pulled in on
           demand; the run's own command-line sources are not among them --
           they were type-checked by the ordinary pipeline in this very run --
           and they are exactly the ones an edit is most likely to touch. *)
        (* Section 116.  Recorded as *absolute* paths.  They were recorded as
           the producer spelled them, which is a path relative to the
           producer's working directory; the consumer resolves it against its
           own, does not find a file there, and takes the "shipped without its
           sources" branch -- so the check passed by not running, precisely in
           the separate-directory arrangement it exists for.  A path is only
           meaningful with the directory it was written in, and an absolute
           one carries that with it. *)
        Unit.uh_digests = (Extract.loaded_digests st @
          (Options.file_list () |> List.map (fun f -> (f, BU.digest_of_file f))))
          |> List.map (fun (f, d) -> (FStarC.Filepath.normalize_file_path f, d));
        Unit.uh_no_prefix = Options.custard_c_no_prefix ();
        Unit.uh_header  = hdr_file;
        Unit.uh_init    = init;
        Unit.uh_static_header = Options.custard_static_header ();
        Unit.uh_c_names = c_names;
      };
      Unit.ui_entries = unit_entries (Extract.exported_keys st) homes prog infos;
      (* Functor members resolve through their instance, not a source binding. *)
      Unit.ui_foreign = prog |> List.collect (function
        | DExternal x when None? (imported_unit (DExternal x)) &&
                           not (List.existsb Member? x.dx_flags) ->
          (match HashTable.try_find keys (string_of_name x.dx_name) with
           | Some k ->
             let target = match HashTable.try_find names (string_of_name x.dx_name) with
                          | Some c -> Some c | None -> x.dx_target in
             [{ Unit.uf_key = k; Unit.uf_decl =
                 { x with dx_target = target; dx_flags = Unit.foreign_flags x.dx_flags } }]
           | None -> [])
        | _ -> []);
      Unit.ui_mono = mono;
    } in
    if Options.custard_dump_cui () then
      Format.print_string (Unit.iface_to_string i);
    Unit.write_iface (Find.prepend_output_dir (u ^ ".cui")) i

(* Every phase of section 1.1 is a counter, so that
   [--profile_component FStarC.Custard] answers "where did the time go" for a
   whole-program extraction without a rebuild.  See section 12.14. *)
let phase (name:string) (f : unit -> ML 'a) : ML 'a = Prof.timed name f

let run_phases (deps:Dep.deps) (env:TcEnv.env) : ML unit =
  if Options.custard_hoist_locals () && Options.codegen_name () <> "C" then
    E.raise_error0 E.Fatal_OptionsNotCompatible [
      text "--custard_hoist_locals requires --codegen C.";
      text "It is not implemented for Cherry or the other code generators." ];
  if Options.custard_init_locals () <> "no" && Options.codegen_name () <> "C" then
    E.raise_error0 E.Fatal_OptionsNotCompatible [
      text "--custard_init_locals requires --codegen C.";
      text "It is not implemented for Cherry or the other code generators." ];
  if Options.custard_early_return () <> "no" && Options.codegen_name () <> "C" then
    E.raise_error0 E.Fatal_OptionsNotCompatible [
      text "--custard_early_return requires --codegen C.";
      text "It is not implemented for Cherry or the other code generators." ];
  if Options.custard_line_comments () && Options.codegen_name () <> "C" then
    E.raise_error0 E.Fatal_OptionsNotCompatible [
      text "--custard_line_comments requires --codegen C.";
      text "It is not implemented for Cherry or the other code generators." ];
  C.check_bool_options ();
  if Options.custard_static_header () then begin
    if Options.codegen_name () <> "C" then
      E.raise_error0 E.Fatal_OptionsNotCompatible [
        text "--custard_static_header requires --codegen C.";
        text "It is not implemented for Cherry or the other code generators." ];
    if Some? (Options.custard_main ()) || Options.custard_split () then
      E.raise_error0 E.Fatal_OptionsNotCompatible [
        text "--custard_static_header cannot be combined with \
              --custard_main or --custard_split.";
        text "Compile library roots into one header; compile an executable \
              separately." ]
  end;
  let main = main_entry () in
  (* [--custard_main] is a root too, so that the common case needs only one
     option. *)
  let bulk, roots = entrypoints () in
  let roots = roots @ (match main with Some l -> [l] | None -> []) in
  if Nil? roots && Nil? bulk && Nil? (Options.custard_entry_modules ()) then
    E.raise_error0 E.Fatal_OptionsNotCompatible [
      text "--codegen requires at least one --custard_entry, \
            --custard_entry_module or --custard_main.";
      text "Custard is a whole-program compiler: it extracts exactly the \
                   definitions reachable from the entry points."
    ];
  phase "entrypoints" (fun () -> check_entrypoints deps env (bulk @ roots));
  (* Section 42.6.  [KrmlC] links now; Rust does not, and the reason is in
     karamel rather than here.  A declaration without a body reaches karamel
     as a [DExternal], and its Rust backend translates one into
     [MiniRust.Assumed] -- a promise that something else in the crate defines
     the symbol, which it then prints nothing for.  So a function comes out as
     a call to a path no module declares, and a *global* does not come out at
     all: [AstToMiniRust] looks the declaration up, finds it is not a
     function, and fails with "impossible", which is a karamel crash naming
     none of the two units involved.  Refusing here says which flag and which
     unit. *)
  if (Some? (Options.custard_unit ()) || Cons? (Options.custard_links ()))
     && Options.codegen () = Some Options.KrmlRust then
    E.raise_error0 E.Fatal_OptionsNotCompatible [
      text "Separate compilation (--custard_unit, --custard_link) is not \
            implemented for --codegen KrmlRust.";
      text "karamel's Rust backend has no form for a declaration without a \
            definition: it assumes a function is defined elsewhere in the \
            crate and emits nothing for it, and it cannot translate a global \
            at all.";
      text "Use --codegen KrmlC, OCaml or C, or compile the whole \
            program at once."
    ];
  (* Looking definitions up in the environment instantiates their universes,
     which needs the union-find; by the time a backend runs it has been put in
     read-only mode.  The ML extraction does the same thing. *)
  let st = Extract.init deps env in
  Extract.install_chain_reporter st;
  Extract.set_embedding_hook RegEmb.plugin_embedding_expr;
  let prog = phase "extract" (fun () ->
               UF.with_uf_enabled (fun () ->
                 (* A module named by --custard_entry_module is requested by
                    name just as one named by --custard_entry is, so its
                    plugins are wanted too. *)
                 let requested =
                   bulk @ roots @ (Options.custard_entry_modules ()
                            |> List.map Ident.lid_of_str) in
                 Extract.run st roots bulk main (RegEmb.handle_module st requested))) in
  (* Section 12.4: what a linked unit already compiled.  These never enter the
     program -- renaming or emitting them would defeat the purpose -- but the
     layout analysis has to adopt their verdicts and the backends have to know
     where they live. *)
  let imports = Extract.imports st in
  (* Phase 4 pass 1: let-normalization, before anything that moves a subterm
     (section 6). *)
  let prog = phase "anf" (fun () -> Simplify.anf prog) in
  (* Section 5.0: one type declaration per instantiation.  Before the layout
     analysis, so that with no type variables left it may be precise per
     instantiation rather than uniform. *)
  let prog, mono = if Options.custard_monomorphize_types ()
             then phase "monomorphize" (fun () ->
                    Monomorphize.run (Extract.link_mono_names st)
                                     (Extract.link_decl_names st)
                                     (List.map fst imports) prog)
             else prog, [] in
  (* Section 116.  After the clones exist and before anything reads them. *)
  let prog = phase "adopt" (fun () -> Extract.adopt_type_clones st prog) in
  phase "close-imports" (fun () -> Extract.close_type_imports st prog);
  let imports = Extract.imports st in
  (* Phase 3/4: erasure, newtype collapse and cast elimination (section 5). *)
  let prog, infos, vd =
    phase "layout" (fun () -> Layout.run (imported_type_infos imports) prog) in
  if Options.custard_monomorphize_types () then Monomorphize.check_tvar_clones infos;
  let targets =
    if Options.codegen_c () && Cons? (Options.custard_links ()) then
      C.foreign_targets { C.no_unit with C.cu_no_prefix = Extract.link_no_prefix st }
        (List.map fst imports @ prog)
    else [] in
  let prog = phase "foreign-bindings" (fun () -> Extract.apply_foreign_bindings st targets prog) in
  (* Effect-guarded simplification (sections 6 and 7.3).  [vd] is the
     representation the analysis above settled on; nothing below decides one. *)
  let prog = phase "simplify" (fun () ->
               Simplify.run (imported_decls imports) vd prog) in
  (* Last: the passes above invent names, and the whole point is that what a
     reader sees is stable under everything that happened before. *)
  let prog, infos = phase "rename" (fun () -> Rename.run infos prog) in
  (* Section 12.9: where each declaration ends up, when the output is split.
     Computed before the interface is written, because the interface has to
     record it: a downstream unit qualifies a reference by the *file* the
     declaration was emitted into, not by the unit's name. *)
  (* Section 12.9 for OCaml, section 65 for karamel.  The partition is the
     same one; what differs is why it is wanted.  OCaml needs it because its
     compilation units must form a DAG and the hand-written realizations
     reference modules Custard compiles.  karamel needs it because [-bundle]
     and [-no-prefix] select on file names, and a consumer whose crate or
     header layout is *specified* in those flags cannot express it against a
     program that has collapsed to a single file. *)
  let split_backends = ["OCaml"; "FSharp"; "KrmlC"; "KrmlRust"] in
  let files = if Options.custard_split ()
                 && List.mem (Options.codegen_name ()) split_backends
              then Some (phase "split" (fun () ->
                     Split.run deps (Extract.link_homes st)
                               (List.map fst imports @ prog)))
              else None in
  let homes : HashTable.t string string = HashTable.create 100 in
  let _ = match files with
          | None -> ()
          | Some fs -> fs |> List.iter (fun (m, ds) ->
                         ds |> List.iter (fun d ->
                           HashTable.add homes (string_of_name (name_of_decl d)) m)) in
  (* Custard emits one file for the whole program, so -o is unambiguous here,
     unlike in the per-module backends.  Settled before the interface is
     written, because a C unit's interface has to record the *name* of the
     header a downstream unit includes, and [-o] is what decides it
     (section 42.2). *)
  (* Cherry is the direct-to-C backend with reference counting inserted
     just before printing (cherry.md), so from here on it is "C". *)
  let backend = if Options.custard_cherry () then "C"
                else Options.codegen_name () in
  (* Section 95.  Only the direct-to-C and F# printers read this, so on any
     other backend it would be silently ignored -- and a flag whose whole
     purpose is to change the width of every index is not one to ignore
     quietly. *)
  if Options.custard_sizet_32 () && backend <> "C" && backend <> "FSharp" then
    E.raise_error0 E.Fatal_OptionsNotCompatible [
      text ("--custard_sizet_width 32 is an option of the direct-to-C and F# \
             backends, but this run uses --codegen " ^ backend ^ ".");
      text "karamel decides the width of size_t for itself, and the OCaml \
            backend has no say in it at all."
    ];
  (* Section 122.12.  A flag the F# backend does not implement.  It would
     otherwise be accepted and quietly ignored, and it is a flag whose whole
     point is to change the shape of the output -- so a run that passed it and
     got the other shape would have no way to tell. *)
  if backend = "FSharp" && Some? (Options.custard_unit ()) then
    E.raise_error0 E.Fatal_OptionsNotCompatible [
      text "--custard_unit is not implemented for --codegen FSharp.";
      text "Linking two separately extracted units means one .NET assembly \
            referencing another, which the generated project would have to \
            express; the F# backend compiles one whole program today \
            (section 122.12)."
    ];
  let ofile =
    match Options.output_to () with
    | Some fn -> fn
    | None ->
      (* A named unit's file has to be named after the unit: that is what makes
         its OCaml module name the one downstream units qualify with.  In C
         the unit name is used as written, since nothing capitalizes a C file
         and the header is what a human types into an [#include]. *)
      let base = match Options.custard_unit () with
                 | Some u -> if backend = "C" then u
                             else OCaml.module_name_of_unit u
                 | None -> "Custard" in
      Find.prepend_output_dir
        (if Options.codegen_krml () then base ^ ".krml"
         else match backend with
         | "C" -> base ^ (if Options.custard_static_header () then ".h" else ".c")
         | "FSharp" -> base ^ ".fs"
         | _ -> base ^ ".ml")
  in
  (* The header is named after the source, and the source includes it by that
     name, so the two travel together and a caller has something to include
     (section 24). *)
  let stem =
    let b = FStarC.Filepath.basename ofile in
    (* The suite writes [-o Foo.dc], the default is [Foo.c]: drop whatever the
       extension is rather than matching on one of them. *)
    let parts = FStarC.String.split ['.'] b in
    if List.length parts <= 1 then b
    else FStarC.String.concat "." (List.rev (List.tl (List.rev parts))) in
  (* Section 42.  Empty unless this run was told it is a unit or given one to
     link against; [no_unit] is then exactly the whole-program behaviour. *)
  let cu : C.unit_info =
    if backend <> "C" then C.no_unit
    else { C.cu_name    = Options.custard_unit ();
           C.cu_headers = Extract.link_headers st;
           C.cu_inits   = Extract.link_inits st;
           C.cu_no_prefix = Extract.link_no_prefix st;
           C.cu_c_names = Extract.link_c_names st } in
  if Options.custard_static_header () then begin
    if FStarC.Filepath.basename ofile <> stem ^ ".h" then
      E.raise_error0 E.Fatal_OptionsNotCompatible [
        text ("--custard_static_header requires a .h output file, not " ^ ofile ^ ".");
        text ("Use -o " ^ stem ^ ".h.") ];
    if Cons? cu.C.cu_inits then
      E.raise_error0 E.Fatal_OptionsNotCompatible [
        text "--custard_static_header cannot depend on a unit with runtime initialization.";
        text "Initialize and compile stateful units separately in ordinary C mode." ];
    prog |> List.iter (fun d -> match d with
      | DLet l when List.existsb Entrypoint? l.dl_flags ->
        E.raise_error0 E.Fatal_OptionsNotCompatible [
          text "--custard_static_header cannot generate an executable entry point." ]
      | DLet l when Nil? l.dl_binders && not (List.existsb CMacro? l.dl_flags) &&
                    not (List.existsb StaticAssert? l.dl_flags) ->
        E.raise_error0 E.Fatal_OptionsNotCompatible [
          text ("--custard_static_header cannot emit the non-macro global " ^
                string_of_name l.dl_name ^ ".");
          text "A static definition would create a separate object in every \
                translation unit, changing its identity or shared state.";
          text "Use CMacro for a compile-time constant, or ordinary C output \
                for globals and runtime initialization." ]
      | _ -> ())
  end;
  (* Section 115.  An OCaml unit's compilation unit is named by the file it
     is written to, and a consumer qualifies an imported name by the unit
     name in the `.cui` -- so if [-o] and --custard_unit disagree, the
     consumer emits [NamedUnit.f] against a module called [Other] and the
     failure surfaces as an unbound module in *generated* code, at a place
     with nothing to say about the flag that caused it.  Nothing here can
     choose between the two spellings on the user's behalf: either is a
     plausible intent.  So it is refused, at the producer, naming both. *)
  (if backend = "OCaml" then
     match Options.custard_unit () with
     | Some u when OCaml.module_name_of_unit u <> OCaml.module_name_of_unit stem ->
       E.raise_error0 E.Fatal_OptionsNotCompatible [
         text ("Custard: --custard_unit " ^ u ^ " names the OCaml module " ^
               OCaml.module_name_of_unit u ^ ", but the output file " ^ ofile ^
               " defines the module " ^ OCaml.module_name_of_unit stem ^ ".");
         text "A unit that links against this one qualifies its imports by \
               the unit name, so the two have to agree.";
         text ("Write it to " ^ OCaml.module_name_of_unit u ^ ".ml, or pass \
               --custard_unit " ^ stem ^ ".") ]
     | _ -> ());
  (* After [Rename], because the names a `.cui` exports are the names the
     generated source actually spells. *)
  (* Cherry runs before the interface is written, which records the calling
     convention borrow inference chose for each exported definition. *)
  let cherried =
    if backend = "C" && Options.custard_cherry ()
    then Some (phase "cherry" (fun () -> Cherry.run (List.map fst imports @ prog)))
    else None in
  phase "iface" (fun () ->
    let hdr_file, init =
      if backend = "C"
      then Some (stem ^ ".h"), C.init_globals_name cu (List.map fst imports @ prog)
      else None, None in
    let prog = if Some? cherried then Cherry.record_conventions prog else prog in
    let targets = if backend = "C" && Some? (Options.custard_unit ())
                  then C.foreign_targets cu (List.map fst imports @ prog) else [] in
    let c_names =
      if backend = "C" && Some? (Options.custard_unit ()) &&
         (Options.custard_static_header () ||
          (Options.custard_cherry () && Options.custard_split ()))
      then C.unit_c_names cu (List.map fst imports @ prog)
      else [] in
    write_unit_iface st homes hdr_file init targets c_names prog infos mono);
  if Options.custard_dump_ir () then
    Format.print_string (program_to_string prog ^ "\n");
  if Options.custard_warn_any () then warn_any prog;
  match backend with
  | "OCaml" when Some? files ->
    (* Section 12.9.  One whole-program run, one file per F* source module:
       the hand-written realizations reference modules Custard compiles, and
       OCaml compilation units have to form a DAG. *)
    phase "print" (fun () ->
      OCaml.print_split (Some?.v files) |> List.iter (fun (m, src) ->
        BU.write_file (Find.prepend_output_dir (m ^ ".ml")) src))
  | "KrmlC" | "KrmlRust" when Some? files ->
    (* Section 65.  One karamel file per F* source module, so that karamel's
       own module-level flags have something to select on. *)
    phase "print" (fun () -> Krml.write_files ofile (Krml.print_split (Some?.v files)))
  (* Section 42.6.  The imported declarations are handed to the printer, as
     they are for C and OCaml: what a linked unit compiled reaches karamel as
     a declaration without a body, so that a reference to it resolves and
     karamel emits the [extern] prototype for it. *)
  | "KrmlC" | "KrmlRust" -> Krml.write_program ofile (List.map fst imports @ prog)
  | "C" ->
    let all = (match cherried with
               | Some all ->
                 if Options.custard_dump_ir () then
                   Format.print_string ("(* After Cherry *)\n" ^ program_to_string all ^ "\n");
                 all
               | None -> List.map fst imports @ prog) in
    let hdr, src, extras = phase "print" (fun () -> C.print_program stem cu all) in
    let dir = FStarC.Filepath.dirname ofile in
    BU.write_file (FStarC.Filepath.join_paths dir (stem ^ ".h")) hdr;
    if not (Options.custard_static_header ()) then BU.write_file ofile src;
    phase "write" (fun () -> extras |> List.iter (fun (f, s) -> BU.write_file (FStarC.Filepath.join_paths dir f) s))
  | "OCaml" -> BU.write_file ofile (OCaml.print_program (List.map fst imports @ prog))
  (* Section 122.  One flat module, plus the two files that make the output
     directory build on its own: the support library and the project. *)
  (* Section 122.18.  One F# module per F* source module, plus the project,
     which has to list them in the order F# compiles them -- which is the
     order {!Split.run} produced, since that is dependency order. *)
  | "FSharp" when Some? files ->
    phase "print" (fun () ->
      let rendered = FS.print_split (Some?.v files) in
      rendered |> List.iter (fun (m, src) ->
        BU.write_file (Find.prepend_output_dir (m ^ ".fs")) src);
      FS.project_files stem (List.map fst imports @ prog)
                       (List.map (fun (m, _) -> m ^ ".fs") rendered)
      |> List.iter (fun (f, src) ->
           BU.write_file (Find.prepend_output_dir f) src))
  | "FSharp" ->
    let p = List.map fst imports @ prog in
    BU.write_file ofile (FS.print_program stem p);
    FS.project_files stem p [FStarC.Filepath.basename ofile]
    |> List.iter (fun (f, src) ->
         BU.write_file (FStarC.Filepath.join_paths
                          (FStarC.Filepath.dirname ofile) f) src)
  | b ->
    E.raise_error0 E.Fatal_OptionsNotCompatible [
      text ("Unknown --codegen " ^ b ^ ".");
      text "The backends are OCaml, FSharp, KrmlC, KrmlRust, C \
            and Cherry."
    ]

(* [--profile_component FStarC.Custard] prints the phase breakdown.  Custard
   runs after the last module is checked, so nothing else would report these
   counters; the report is here rather than in [Universal] for that reason. *)
(* Reported on the way out whichever way we leave.  [Universal] calls
   [Profiling.report_and_clear] only after a file type-checks, so an
   extraction that raises would report nothing -- and a run that fails, or one
   that has to be interrupted, is precisely the one worth profiling.  Round 31
   could not get a breakdown out of any CDDL entry for this reason. *)
let run (deps:Dep.deps) (env:TcEnv.env) : ML unit =
  try
    phase "driver" (fun () -> run_phases deps env);
    Prof.report ()
  with e -> (Prof.report (); raise e)
