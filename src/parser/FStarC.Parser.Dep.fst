(*
   Copyright 2008-2014 Nikhil Swamy and Microsoft Research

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

(** This module provides an ocamldep-like tool for F*, invoked with [fstar --dep].
    It also supports scanning individual AST declarations for dependences.
    It is used in many parts of the compiler, including
     * to output a .depend for use with Makefiles, using fstar --dep
     * to check for the dependences of a checked file, used to write out their hashes
     * to scan dependences of a declarations on the fly, for use with fly_deps
    etc.
*)
module FStarC.Parser.Dep

open FStarC.Util { out_channel }
open FStarC.Ident
open FStarC
open FStarC.Effect
open FStarC.List
open FStarC.Parser.AST
open FStarC.Const
open FStarC.Errors
open FStarC.Class.Show
open FStarC.Class.Ord
open FStarC.RBSet
open FStarC.Util

module Const = FStarC.Parser.Const
module BU = FStarC.Util
module Resolve = FStarC.Syntax.NameResolution
module F = FStarC.Format

let fd_enabled = mk_ref (None #bool)

let debug_fly_deps =
  let dbg = FStarC.Debug.get_toggle "fly_deps" in
  fun () -> !dbg

let fly_deps_enabled () =
    match !fd_enabled with
    | Some b -> b
    | None -> 
      let res = 
        if Options.Ext.enabled "fly_deps"
        then (
          if Some? <| Options.dep() //if we're doing dep, then we want a full scan now
          //dump_module: it's a debug feature, but Vale also depends on its output
          //so don't change that yet
          || Options.any_dump_module()
          then (
            if debug_fly_deps ()
            then (
              Format.print_string "Ignoring fly_deps because dep or dump_module is on\n"
            );
            false
          )
          else (
            if debug_fly_deps () then Format.print_string "fly_deps is on!\n";
            true
          )
        )
        else (
          if debug_fly_deps () then Format.print_string "fly_deps is off!\n";
          false
        )
      in
      Format.flush_stdout();
      fd_enabled := Some res;
      res

let with_fly_deps_disabled (f: unit -> ML 'a) : ML 'a =
  let v = !fd_enabled in
  fd_enabled := Some false;
  FStarC.Util.finally (fun _ -> fd_enabled := v) f

(* This is faster than the quadratic BU.remove_dups, since we can use
the total order. *)
let remove_dups_fast (#a:Type) {| ord a |} (xs : list a) : ML (list a) =
  let (acc, _) =
    List.fold_left (fun (acc, acc_set) x ->
      if mem x acc_set
      then (acc, acc_set)
      else (x::acc, add x acc_set)) ([], empty #a #(RBSet.t a) ()) xs
  in
  List.rev acc

let dbg              = Debug.get_toggle "Dep"
let dbg_CheckedFiles = Debug.get_toggle "CheckedFiles"
let debug_print (f: unit -> ML unit) : ML unit = if !dbg then f ()
let profile f c = Profiling.profile f None c

(* Meant to write to a file as an out_channel. If an exception is raised,
the file is deleted. *)
let with_file_outchannel (fn : string) (k : out_channel -> ML 'a) : ML 'a =
  BU.maybe_create_parent fn;
  let outc = BU.open_file_for_writing fn in
  let r =
    try k outc
    with | e -> BU.close_out_channel outc; BU.delete_file fn; raise e
  in
  BU.close_out_channel outc;
  r

(* In case the user passed [--verify_all], we record every single module name we
 * found in the list of modules to be verified.
 * In the [VerifyUserList] case, for every [--verify_module X], we check we
 * indeed find a module [X].
 * In the [VerifyFigureItOut] case, for every file that was on the command-line,
 * we record its module name as one module to be verified.
 *)
type verify_mode =
  | VerifyAll
  | VerifyUserList
  | VerifyFigureItOut

type intf_and_impl = option string & option string

type files_for_module_name = HashTable.t string intf_and_impl

let intf_and_impl_to_string ii =
  match ii with
  | None, None -> "<None>, <None>"
  | Some intf, None -> intf
  | None, Some impl -> impl
  | Some intf, Some impl -> intf ^ ", " ^ impl


let files_for_module_name_to_string (m:files_for_module_name) =
  Format.print_string "Printing the file system map {\n";
  let str_opt_to_string sopt =
    match sopt with
    | None -> "<None>"
    | Some s -> s in
  HashTable.iter m (fun k v -> Format.print2 "%s:%s\n" k (intf_and_impl_to_string v));
  Format.print_string "}\n"

type color = | White | Gray | Black

let all_file_suffixes () =
  let lang_exts = List.map (fun ext -> "." ^ ext) (FStarC.Options.lang_extensions ()) in
  let base = ".fst" :: lang_exts in
  base @ List.map (fun ext -> ext ^ "i") base

(* Strip the first suffix of [all_file_suffixes] that [f] has (and is longer
   than). This runs on every entry of every include directory, so it works on
   bytes: [String.substring] counts code points and is quadratic. A byte suffix
   of a UTF-8 string that is itself valid UTF-8 is also a code point suffix, so
   this agrees with comparing code points. *)
let check_and_strip_suffix (f: string): ML (option string) =
  let open FStarC.SmallInt in
  let lf = String.byte_length f in
  let rec first_match (exts : list string) : ML (option string) =
    match exts with
    | [] -> None
    | ext :: exts ->
      let lext = String.byte_length ext in
      if lf > lext && String.byte_substring f (lf - lext) lf = ext
      then Some (String.byte_substring f zero (lf - lext))
      else first_match exts
  in
  first_match (all_file_suffixes ())

(* Compilation targets.  A file [A.B-s2.qemu-c.fst] belongs to module [A.B]
   and has the tag [s2.qemu-c]; [A.B.fst] is a common file.  See
   [FStarC.Target] and doc/ref/targets.md. *)
let split_target = FStarC.Target.split_target

(* The key of module [key] in the file system map, in context [tgt]. *)
let key_for_target (key:string) (tgt:option string) : string =
  match tgt with
  | None -> key
  | Some t -> key ^ "-" ^ t

(* In public interface *)
let is_interface (f: string): ML bool =
  String.get f (String.length f - 1) = 'i'
let implementation_of_file f =
  if is_interface f then 
    String.substring f 0 (String.length f - 1)
  else f
(* In public interface *)
let is_implementation f =
  not (is_interface f)

(* Keep local names (Inl) and unrestricted includes (Inr) in reverse
   declaration order. A later declaration shadows an earlier one.
   The flag says whether a missing name proves absence. *)
type export_summary = bool & list (either string lident)

type parsing_data = {
    elts : list parsing_data_elt;
    no_prelude : bool;
    exports : option export_summary;
    requires_full_scope : bool;
    check_imports : bool;
    open_hints : list string;
    implicit_modules : list string;
}


let list_of_option = function Some x -> [x] | None -> []

let list_of_pair (intf, impl) =
  list_of_option intf @ list_of_option impl

(* [maybe_module_name_of_file] is called once per dependency edge in the
dependency graph, and is a pure function of the file name and the include
path, so we memoize it, invalidating the cache whenever the include path
changes. *)
let module_name_cache : HashTable.t string (option string) = HashTable.create 100
let module_name_cache_epoch : ref int = mk_ref (-1)

(* In public interface *)
(* The file's stem: its module name followed by its target, if any. *)
let maybe_module_key_of_file f =
  let epoch = Find.epoch () in
  if !module_name_cache_epoch <> epoch then (
    HashTable.clear module_name_cache;
    module_name_cache_epoch := epoch
  );
  match HashTable.try_find module_name_cache f with
  | Some res -> res
  | None ->
    let res = check_and_strip_suffix (Find.module_path_of_file f) in
    HashTable.add module_name_cache f res;
    res

(* In public interface *)
let maybe_module_name_of_file f =
  match maybe_module_key_of_file f with
  | Some stem -> Some (fst (split_target stem))
  | None -> None

(* In public interface *)
let target_of_file f =
  match maybe_module_key_of_file f with
  | Some stem -> snd (split_target stem)
  | None -> None

let module_stem_of_file f =
    match maybe_module_key_of_file f with
    | Some longname ->
      longname
    | None ->
      raise_error0 Errors.Fatal_NotValidFStarFile (
        [ text <| Format.fmt1 "Not a valid FStar file: ‘%s’" f; ] @
        (if Platform.windows && f = ".." then [
          text <| "Note: In Windows-compiled versions of F*, a literal
          asterisk as argument will be expanded to a list of files,
          **even if quoted**. It is possible you provided such an
          argument which got expanded to the list of all files in this
          directory, causing spurious arguments that F* attempts to interpret as files.";
          text <| "Hint: did you perhaps pass --already_cached '*' or similar? You can add
          a comma (',*') to prevent the expansion and retain the behavior.";
        ] else [])
      )

(* In public interface *)
let module_name_of_file f = fst (split_target (module_stem_of_file f))

(* In public interface *)
let lowercase_module_name f = String.lowercase (module_name_of_file f)

(* In public interface *)
let module_key_of_file f =
  let m, t = split_target (module_stem_of_file f) in
  key_for_target (String.lowercase m) t

let namespace_of_module f =
    let lid = Ident.lid_of_path (Ident.path_of_text f) Range.dummyRange in
    match ns_of_lid lid with
    | [] -> None
    | ns -> Some (Ident.lid_of_ids ns)

type file_name = string
type dependence =
    | UseInterface of module_name
    | PreferInterface of module_name
    | UseImplementation of module_name
    | FriendImplementation of module_name
let dep_to_string = function
    | UseInterface f -> "UseInterface " ^ f
    | PreferInterface f -> "PreferInterface " ^ f
    | UseImplementation f -> "UseImplementation " ^ f
    | FriendImplementation f -> "FriendImplementation " ^ f
instance showable_dependence : showable dependence = {
  show = dep_to_string;
}

type dependences = list dependence
let empty_dependences = []
type dep_node = {
    edges:dependences;
    (* A friend, a restricted import or an unresolved name requires the
       ordinary scope and diagnostics. This applies to its importers too. *)
    keep_module:bool;
    color:color
}
type dependence_graph = //maps file names to the modules it depends on
     | Deps of HashTable.t string dep_node //(dependences * color)>
let copy_dep_graph (d:dependence_graph) =
  let Deps m = d in Deps (HashTable.copy m)

let str_of_parsing_data_elt elt =
  let str_of_open_kind = function
    | Open_module -> "P_open_module"
    | Open_namespace -> "P_open_namespace"
  in
  match elt with
  | P_begin_module lid -> "P_begin_module (" ^ (string_of_lid lid) ^ ")"
  | P_open (b, lid) -> "P_open (" ^ (show b) ^ ", " ^ (string_of_lid lid) ^ ")"
  | P_implicit_open_module_or_namespace (k, lid) -> "P_implicit_open_module_or_namespace (" ^ (str_of_open_kind k) ^ ", " ^ (string_of_lid lid) ^ ")"
  | P_dep (b, lid) -> "P_dep (" ^ (string_of_lid lid) ^ ", " ^ (show b) ^ ")"
  | P_alias (id, lid) -> "P_alias (" ^ (string_of_id id) ^ ", " ^ (string_of_lid lid) ^ ")"
  | P_optional_import (id, lid) -> "P_optional_import (" ^ show id ^ ", " ^ string_of_lid lid ^ ")"
  | P_lid lid -> "P_lid (" ^ (string_of_lid lid) ^ ")"
  | P_end_open -> "P_end_open"
  | P_include lid -> "P_include (" ^ string_of_lid lid ^ ")"
  | P_inline_for_extraction -> "P_inline_for_extraction"

instance showable_parsing_data_elt : showable parsing_data_elt = {
  show = str_of_parsing_data_elt;
}

let str_of_parsing_data pd =
  "{ elts = " ^ show pd.elts ^
  "; no_prelude = " ^ show pd.no_prelude ^
  "}"

instance showable_parsing_data : showable parsing_data = {
  show = str_of_parsing_data;
}

let friends (p:parsing_data) : ML (list lident) =
  List.collect
    (function
      | P_dep (true, l) -> [l]
      | _ -> [])
    p.elts

let parsing_data_elt_eq (e1:parsing_data_elt) (e2:parsing_data_elt) =
  match e1, e2 with
  | P_begin_module l1, P_begin_module l2 -> lid_equals l1 l2
  | P_open (b1, l1), P_open (b2, l2) -> b1 = b2 && lid_equals l1 l2
  | P_implicit_open_module_or_namespace (k1, l1), P_implicit_open_module_or_namespace (k2, l2) ->
    k1 = k2 && lid_equals l1 l2
  | P_dep (b1, l1), P_dep (b2, l2) -> b1 = b2 && lid_equals l1 l2
  | P_alias (i1, l1), P_alias (i2, l2) -> string_of_id i1 = string_of_id i2 && lid_equals l1 l2
  | P_lid l1, P_lid l2 -> lid_equals l1 l2
  | P_end_open, P_end_open -> true
  | P_include l1, P_include l2 -> lid_equals l1 l2
  | P_inline_for_extraction, P_inline_for_extraction -> true
  | _, _ -> false

let empty_parsing_data = {
  elts = []; no_prelude = false; exports = None;
  requires_full_scope = false; check_imports = false;
  open_hints = []; implicit_modules = []
}

instance serializable_parsing_data : FStarC.Serialize.serializable parsing_data =
  let open FStarC.Serialize in
  let open FStarC.Syntax.Serialize in
  let ser_open_kind w k = write_tag w (match k with Open_module -> 0uy | Open_namespace -> 1uy) in
  let ser_elt w (e:parsing_data_elt) : ML unit =
    match e with
    | P_begin_module l -> write_tag w 0uy; ser w l
    | P_open (b, l) -> write_tag w 1uy; ser w b; ser w l
    | P_implicit_open_module_or_namespace (k, l) -> write_tag w 2uy; ser_open_kind w k; ser w l
    | P_dep (b, l) -> write_tag w 3uy; ser w b; ser w l
    | P_alias (i, l) -> write_tag w 4uy; ser w i; ser w l
    | P_lid l -> write_tag w 5uy; ser w l
    | P_inline_for_extraction -> write_tag w 6uy
    | P_end_open -> write_tag w 7uy
    | P_include l -> write_tag w 8uy; ser w l
    | P_optional_import (i, l) -> write_tag w 9uy; ser w i; ser w l
  in
  let deser_elt r : ML parsing_data_elt =
    match read_tag r with
    | 0uy -> P_begin_module (deser r)
    | 1uy -> let b : bool = deser r in let l : lident = deser r in P_open (b, l)
    | 2uy ->
      let k =
        match read_tag r with
        | 0uy -> Open_module
        | 1uy -> Open_namespace
        | t -> bad_tag "open_kind" t in
      let l : lident = deser r in
      P_implicit_open_module_or_namespace (k, l)
    | 3uy -> let b : bool = deser r in let l : lident = deser r in P_dep (b, l)
    | 4uy -> let i : ident = deser r in let l : lident = deser r in P_alias (i, l)
    | 5uy -> P_lid (deser r)
    | 6uy -> P_inline_for_extraction
    | 7uy -> P_end_open
    | 8uy -> P_include (deser r)
    | 9uy -> let i : option ident = deser r in let l : lident = deser r in P_optional_import (i, l)
    | t -> bad_tag "parsing_data_elt" t
  in
  {
    ser = (fun w pd ->
      ser_list ser_elt w pd.elts;
      ser w pd.no_prelude;
      ser w pd.exports;
      ser w pd.requires_full_scope;
      ser w pd.check_imports;
      ser w pd.open_hints;
      ser w pd.implicit_modules);
    deser = (fun r ->
      let elts = deser_list deser_elt r in
      let no_prelude : bool = deser r in
      let exports : option export_summary = deser r in
      let requires_full_scope : bool = deser r in
      let check_imports : bool = deser r in
      let open_hints : list string = deser r in
      let implicit_modules : list string = deser r in
      { elts; no_prelude; exports; requires_full_scope; check_imports; open_hints; implicit_modules });
  }

type forwarding = {
    (* Fully qualified use to defining module. The target and search path
       can change between runs, so these routes stay out of .checked files. *)
    routes: HashTable.t string string;
    sources: list file_name;
    friends: list string;
}

(* Large and passed around much more often than built: boxed under Cherry,
   so that passing it is passing a pointer. *)
[@@FStar.Attributes.cherry_boxed]
type deps = {
    (* The checker follows resolved names. Cycle checks and extraction need
       all imports, including modules with initialization effects. *)
    dep_graph:dependence_graph;
    full_graph:dependence_graph;
    file_system_map:files_for_module_name;      //an abstraction of the file system, keys are lowercase module names
    source_overrides:HashTable.t file_name unit;
    valid_namespaces: HashTable.t string (list string);     //all namespaces, mapped to the modules in that namespace
    cmd_line_files:list file_name;              //all command-line files
    all_files:ref (RBSet.t file_name);                   //all files
    interfaces_with_inlining:list module_name;  //interfaces that use `inline_for_extraction` require inlining
    parse_results:HashTable.t file_name parsing_data;
    forwarding:HashTable.t file_name forwarding;
    range_files:HashTable.t string file_name;
    file_deps:HashTable.t file_name (list file_name);
}
let copy_deps (d:deps) : ML deps =
  { d with dep_graph = copy_dep_graph d.dep_graph; all_files=mk_ref (!d.all_files);
           full_graph = copy_dep_graph d.full_graph;
           range_files = HashTable.copy d.range_files;
           parse_results = HashTable.copy d.parse_results;
           forwarding = HashTable.copy d.forwarding; file_deps = HashTable.create 0 }
let deps_try_find (Deps m) k = HashTable.try_find m k
let deps_add_dep (Deps m) k v =
  HashTable.add m k v
let deps_keys (Deps m) = HashTable.keys m
let deps_empty () = Deps (HashTable.create 41)
let mk_deps dg fs ns c a i = {
    dep_graph=dg;
    full_graph=deps_empty ();
    file_system_map=fs;
    source_overrides=HashTable.create 0;
    valid_namespaces=ns;
    cmd_line_files=c;
    all_files=mk_ref a;
    interfaces_with_inlining=i;
    parse_results=HashTable.create 40;
    forwarding=HashTable.create 0;
    range_files=HashTable.create 40;
    file_deps=HashTable.create 40;
}
(* In public interface *)
let empty_deps clf = mk_deps (deps_empty ()) (HashTable.create 0) (HashTable.create 0) clf (RBSet.empty()) []
let module_name_of_dep = function
    | UseInterface m
    | PreferInterface m
    | UseImplementation m
    | FriendImplementation m -> m

(* The files of each module, one entry per tag, as found by [build_map].
   Keys are lowercase module names without tags. *)
type variant = {
  v_tag  : Target.tag;
  v_intf : option file_name;
  v_impl : option file_name;
}
let module_variants : ref (HashTable.t string (list variant)) = mk_ref (HashTable.create 0)
let variants_of (m:string) : ML (list variant) =
  match HashTable.try_find !module_variants m with
  | Some vs -> vs
  | None -> []

type file_kind = | KIntf | KImpl
let file_of_kind (k:file_kind) (v:variant) : option file_name =
  match k with
  | KIntf -> v.v_intf
  | KImpl -> v.v_impl
let string_of_kind (k:file_kind) : string =
  match k with
  | KIntf -> "interface"
  | KImpl -> "implementation"

(* The most specific file of kind [k] that applies in context [ctx], or the
   maximal applicable ones if none of them is more specific than the others. *)
let select_variant (vs:list variant) (k:file_kind) (ctx:Target.tag)
  : ML (either (list variant) (option variant)) =
  let app = vs |> List.filter (fun v -> Some? (file_of_kind k v) && Target.implies ctx v.v_tag) in
  match app |> List.filter (fun v -> List.for_all (fun w -> Target.implies v.v_tag w.v_tag) app) with
  | v :: _ -> Inr (Some v)
  | [] ->
    if Nil? app then Inr None
    else Inl (app |> List.filter (fun v ->
           not (List.existsb (fun w -> w.v_tag <> v.v_tag && Target.implies w.v_tag v.v_tag) app)))

let module_path_for_target target m =
  let vs = variants_of m in
  match select_variant vs KIntf target, select_variant vs KImpl target with
  | Inr (Some v), Inr _ -> v.v_intf
  | Inr None, Inr (Some v) -> v.v_impl
  | _ -> None

(* The name of module [m] as written in its files. *)
let display_name (m:string) : ML string =
  match variants_of m with
  | { v_intf = Some fn } :: _
  | { v_impl = Some fn } :: _ -> module_name_of_file fn
  | _ -> m

let fail_at (#a:Type) (rng:option Range.t) (msg:list Pprint.document) : ML a =
  match rng with
  | Some r -> raise_error r Errors.Fatal_ModuleOrFileNotFound msg
  | None -> raise_error0 Errors.Fatal_ModuleOrFileNotFound msg

let select_or_fail (rng:option Range.t) (m:string) (k:file_kind) (ctx:Target.tag)
  : ML (option variant) =
  match select_variant (variants_of m) k ctx with
  | Inr r -> r
  | Inl cands ->
    fail_at rng [
      text (Format.fmt3 "The %s of module %s is ambiguous in target %s." (string_of_kind k) (display_name m) (Target.show_tag ctx));
      text (Format.fmt1 "Candidates: %s." (String.concat ", " (List.map (fun v -> Option.must (file_of_kind k v)) cands)));
      text "Add a file whose tag combines theirs.";
    ]

(* A reference from context [ctx] to module [m] resolved to [sel].  Fail if a
   more specific file could replace [sel] in some context extending [ctx]:
   the reference would then be checked against a different file than the one
   used for extraction. *)
let check_stable (rng:option Range.t) (from:string) (m:string) (k:file_kind)
                 (ctx:Target.tag) (sel:option variant) : ML unit =
  let base (v:variant) = Filepath.basename (Option.must (file_of_kind k v)) in
  let where =
    match ctx with
    | None -> "a common file"
    | Some t -> "target " ^ t
  in
  variants_of m |> List.iter (fun g ->
    let more_specific =
      match sel with
      | Some v -> g.v_tag <> v.v_tag && Target.implies g.v_tag v.v_tag
      | None -> true
    in
    if Some? (file_of_kind k g) && more_specific && Target.compatible ctx g.v_tag then
      fail_at rng [
        (match sel with
         | Some v ->
           text (Format.fmt5 "%s (%s) uses the %s of module %s from %s, which is not fixed by its target."
                   (Filepath.basename from) where (string_of_kind k) (display_name m) (base v))
         | None ->
           text (Format.fmt4 "%s (%s) uses the %s of module %s, but none applies to it."
                   (Filepath.basename from) where (string_of_kind k) (display_name m)));
        text (Format.fmt2 "%s would apply in target %s." (base g) (Target.show_tag (Target.join ctx g.v_tag)));
        text (if k = KImpl
              then "Depend on an interface that is fixed by the target instead, or give the file a more specific tag."
              else "Give the file a more specific tag.");
      ])

(* The key of module [m] in context [ctx], adding the entry for this context
   to [fs_map] if needed.  Common files are found under [m]. *)
let key_in_context (fs_map:files_for_module_name) (rng:option Range.t) (m:string) (ctx:Target.tag)
  : ML (option string) =
  let i = select_or_fail rng m KIntf ctx in
  let f = select_or_fail rng m KImpl ctx in
  let tag_of (v:option variant) : Target.tag = match v with Some v -> v.v_tag | None -> None in
  match i, f with
  | None, None -> None
  | _ ->
    if None? (tag_of i) && None? (tag_of f) then Some m
    else begin
      let k = key_for_target m ctx in
      HashTable.add fs_map k (Option.bind i (fun v -> v.v_intf), Option.bind f (fun v -> v.v_impl));
      Some k
    end

let interface_of_internal (file_system_map:files_for_module_name) (key:module_name)
: ML (option file_name)
= match HashTable.try_find file_system_map key with
  | Some (Some iface, _) -> Some iface
  | _ -> None

let implementation_of_internal (file_system_map:files_for_module_name) (key:module_name)
: ML (option file_name)
= match HashTable.try_find file_system_map key with
  | Some (_, Some impl) -> Some impl
  | _ -> None

let has_interface (file_system_map:files_for_module_name) (key:module_name)
    : ML bool =
    Some? (interface_of_internal file_system_map key)

let has_implementation (file_system_map:files_for_module_name) (key:module_name)
    : ML bool =
    Some? (implementation_of_internal file_system_map key)


(* The flag is true if the file is in this build's output location. *)
let cache_file_location =
    let locate fn =
      let mname = fn |> module_name_of_file in
      (* The checked file of a target-specific file keeps its target, e.g.
         [A-ocaml.fst] -> [A-ocaml.fst.checked]. *)
      let stem = fn |> module_stem_of_file in
      (* The checked file is named after the module's full (possibly namespaced)
         name rather than the flat basename of [fn]. For a flat source file this
         is a no-op (e.g. [FStar.List.Tot.fst] -> [FStar.List.Tot.fst.checked]),
         but for a hierarchical source such as [A/B/C.fst] it yields
         [A.B.C.fst.checked] instead of [C.fst.checked], so that modules living
         in different namespaces do not collide in the cache directory. We keep
         [fn]'s own extension (e.g. .fst / .fsti) rather than assuming one.

         Only the *basename* is renamed: the checked file keeps living in the
         same directory as its source, so [src/lowparse/LowParse.CLens.fst]
         still yields [src/lowparse/LowParse.CLens.fst.checked] when no
         --cache_dir is given (see [Find.prepend_cache_dir], which is the
         identity in that case). When --cache_dir *is* given,
         [prepend_cache_dir] drops the directory anyway, which is exactly where
         the flattened hierarchical name matters. *)
      let cache_fn =
        let bn = Filepath.basename fn in
        let ext = match check_and_strip_suffix bn with
                  | Some stem -> String.byte_substring bn (String.byte_length stem) (String.byte_length bn)
                  | None ->
                    // Unreachable: [module_name_of_file fn] above would
                    // already have raised Fatal_NotValidFStarFile if [bn]
                    // had no valid F* extension.
                    failwith (Format.fmt1 "Impossible: cache_file_name: file without a valid F* extension: %s" fn) in
        let cache_bn = stem ^ ext ^ ".checked" in
        (* NB: guard on [bn = fn] instead of blindly joining, to avoid turning a
           bare [B.fst] into [./B.fst.checked], which would leak into make
           targets. *)
        if bn = fn then cache_bn else Filepath.join_paths (Filepath.dirname fn) cache_bn
      in
      match Find.find_file (cache_fn |> Filepath.basename) with
      | Some path ->
        let expected_cache_file = Find.prepend_cache_dir cache_fn in
        let local = path = expected_cache_file ||
                    (Filepath.file_exists expected_cache_file &&
                     (Some? (Find.get_cache_dir ()) ||
                      Filepath.paths_to_same_file path expected_cache_file)) in
        if Some? (Options.dep()) && not (Options.should_be_already_cached mname) && not local
        then (
          let open FStarC.Pprint in
          let open FStarC.Errors.Msg in
          log_issue0 FStarC.Errors.Warning_UnexpectedCheckedFile [
              text "Did not expect module" ^/^ doc_of_string mname ^/^ text "to be already checked.";
              prefix 2 1 (text "Found it in an unexpected location:")
                (doc_of_string path) ^/^
              prefix 2 1 (text "instead of")
                (doc_of_string expected_cache_file);
            ]
        );

        (* Keep the relative target name when both paths refer to the same
           file. GNU Make compares targets by name. See #1978. *)
        if local then expected_cache_file, true else path, false
      | None ->
        if !dbg_CheckedFiles then
          Format.print1 "find_file(%s) returned None\n" (cache_fn |> Filepath.basename);
        if mname |> Options.should_be_already_cached then
          raise_error0 FStarC.Errors.Error_AlreadyCachedAssertionFailure [
             text (Format.fmt1 "Expected %s to be already checked but could not find it." mname)
           ];
        Find.prepend_cache_dir cache_fn, true
    in
    let memo = HashTable.create 100 in
    let memo (f: string -> ML (string & bool)) x =
      match HashTable.try_find memo x with
      | Some res -> res
      | None ->
        let res = f x in
        HashTable.add memo x res;
        res
    in
    memo locate

let cache_file_name fn = fst (cache_file_location fn)


let file_of_dep_aux
                (use_checked_file:bool)
                (file_system_map:files_for_module_name)
                (all_cmd_line_files:list file_name)
                (d:dependence)
    : ML file_name =
    // NB: calling this function can be very expensive. It'd be better to
    // precompute an RBSet of the lowercased implementations and just query it
    // here.
    let cmd_line_has_impl key =
        all_cmd_line_files
        |> BU.for_some (fun fn ->
           is_implementation fn && key = module_key_of_file fn)
    in

    let maybe_use_cache_of f = if use_checked_file then cache_file_name f else f in

    match d with
    | UseInterface key ->
      //This key always resolves to an interface source file
      (match interface_of_internal file_system_map key with
       | None ->
         assert false; //should be unreachable; see the only use of UseInterface in discover_one
         raise_error0 Errors.Fatal_MissingInterface (Format.fmt1 "Expected an interface for module %s, but couldn't find one" key)
       | Some f ->
         f)

    | PreferInterface key //key for module 'a'
        when has_interface file_system_map key ->  //so long as 'a.fsti' exists
      if None? (Options.dep()) // unless we're not just doing a dependency scan using `--dep _`
      && not (fly_deps_enabled ())
         (* In fly_deps mode the "command line" files are really just the roots
            of an incremental scan, and an implementation among them typically
            comes from a `friend` declaration, which is legitimate. *)
      && cmd_line_has_impl key // and the cmd line contains 'a.fst'
      then if Options.expose_interfaces()
           then maybe_use_cache_of (Option.must (implementation_of_internal file_system_map key))
           else raise_error0 Errors.Fatal_MissingExposeInterfacesOption [
                    text <| Format.fmt4 "You may have a cyclic dependence on module %s: use --dep full to confirm. \
                                Alternatively, invoking fstar with %s on the command line breaks \
                                the abstraction imposed by its interface %s.\n
                                all_cmd_line_files=%s\n"
                                key
                                (Option.must (implementation_of_internal file_system_map key))
                                (Option.must (interface_of_internal file_system_map key))
                                (show all_cmd_line_files);
                    text "If you really want this behavior add the option '--expose_interfaces'.";
                  ]
      else maybe_use_cache_of (Option.must (interface_of_internal file_system_map key))   //we prefer to use 'a.fsti'

    | PreferInterface key
    | UseImplementation key
    | FriendImplementation key ->
        match implementation_of_internal file_system_map key with
        | None ->
          //if d is actually an edge in the dep_graph computed by discover
          //then d is only present if either an interface or an implementation exist
          //the previous case already established that the interface doesn't exist
          //     since if the implementation was on the command line, it must exist because of option validation
          raise_error0 Errors.Fatal_MissingImplementation
            (Format.fmt1 "Expected an implementation of module %s, but couldn't find one" key)
        | Some f -> maybe_use_cache_of f

let file_of_dep = file_of_dep_aux false

let files_of_dependences 
      (fn:file_name)
      (file_system_map:files_for_module_name)
      (all_cmd_line_files:list file_name)
      (deps:list dependence)
: ML (list file_name)
= List.map (file_of_dep file_system_map all_cmd_line_files) deps
      |> List.filter (fun k -> k <> fn) (* skip current module, cf #451 *)
      |> remove_dups_fast

let dependences_of (file_system_map:files_for_module_name)
                   (deps:dependence_graph)
                   (all_cmd_line_files:list file_name)
                   (fn:file_name)
    : ML (list file_name) =
    match deps_try_find deps fn with
    | None -> empty_dependences
    | Some ({edges=deps}) -> files_of_dependences fn file_system_map all_cmd_line_files deps

let print_graph (outc : out_channel) (fn : string) (graph:dependence_graph)
  (file_system_map:files_for_module_name)
  (cmd_lined_files:list file_name)
 : ML unit
 =
  if not (Options.silent ()) then begin
    F.print1 "A DOT-format graph has been dumped in the current directory as `%s`\n" fn;
    F.print1 "With GraphViz installed, try: fdp -Tpng -odep.png %s\n" fn;
    F.print1 "Hint: cat %s | grep -v _ | grep -v prims\n" fn
  end;
  let sb = FStarC.StringBuffer.create 10000 in
  let pr str = ignore <| FStarC.StringBuffer.add str sb in
  pr "digraph {\n";
  List.unique (deps_keys graph) |> List.iter (fun k ->
    let deps = (Option.must (deps_try_find graph k)).edges in
    List.iter (fun dep ->
      let l = Filepath.basename k in
      let r = Filepath.basename <| file_of_dep file_system_map cmd_lined_files dep in
      if not <| Options.should_be_already_cached (module_name_of_dep dep) then
        pr (Format.fmt2 "  \"%s\" -> \"%s\"\n" l r)
    ) deps
  );
  pr "}\n";
  fprint outc "%s" [FStarC.StringBuffer.contents sb]

let safe_readdir_for_include (d:string) : ML (list string) =
  try Filepath.readdir d
  with
  | _ -> []

(* Turn a source file [filename] (a basename) into its (long name, path)
   candidate, or [] if it is not a recognized F* source file. [ns_prefix] holds
   the namespace components coming from the directories above it (empty for a
   flat file), and [path] is the path used to locate the file. *)
let module_candidate_of_file (ns_prefix:list string) (path:string) (filename:string)
  : ML (list (string & string)) =
  match check_and_strip_suffix filename with
  | None -> []
  | Some modname ->
    let m, t = split_target modname in
    [(String.concat "." (ns_prefix @ [key_for_target m t]), path)]

(* A directory can only contribute module names if its name can appear as a
   namespace component, i.e. if it is a valid F* identifier: it must start with
   a letter and contain only letters, digits, '_' and '\''. This prunes, e.g.,
   hidden directories, '_build', 'fstar-lib' or 'a.b', which can never be part
   of a module name, and (importantly) avoids descending into large build trees
   that hold no reachable modules. Note that include roots themselves are always
   traversed on their own (see [build_inclusion_candidates_list]), so no include
   directory is lost by this. *)
let can_be_namespace_component (s:string) : ML bool =
  String.length s > 0
  && Util.is_letter (String.get s 0)
  && (List.for_all (fun c -> Util.is_letter_or_digit c || c = '_' || c = '\'')
                   (String.list_of_string s))

(* Enumerate the (long name, file path) candidates found under a single include
  directory [root], descending into subdirectories and turning each directory
  name into a namespace component: a file at [X/Y/Z.fst] (relative to [root]) is
  mapped to the long name [X.Y.Z]. Directories whose name cannot be a namespace
  component (e.g. [.git]) are skipped. We also never descend into a
  subdirectory that is itself an include root, so that each include root owns
  its own traversal. [cwd] is the normalized current directory: files under it
  are reported by their bare path relative to [cwd]. *)
let hierarchical_modules_for_dir (cwd:string) (include_roots:list string)
                                 (root:string)
  : ML (list (string & string)) =
  (* [ns_prefix] is the list of namespace components corresponding to the
     subdirectories walked so far (in order); [rel] is the path, relative to
     [root], of the directory currently being scanned ("" for [root] itself). *)
  let rec walk (ns_prefix:list string) (rel:string)
    : ML (list (string & string)) =
    let dir = if rel = "" then root else Filepath.join_paths root rel in
    safe_readdir_for_include dir |> List.concatMap (fun entry ->
      let entry = Filepath.basename entry in
      let rel' = if rel = "" then entry else Filepath.join_paths rel entry in
      let entry_path = Filepath.join_paths root rel' in
      (* Check the name before touching the filesystem: an entry that can be
         neither a namespace component nor an F* source file needs no [stat]. *)
      if not (can_be_namespace_component entry)
         && None? (check_and_strip_suffix entry)
      then []
      else if Filepath.is_directory entry_path then
        (* Never descend into directories that cannot be namespace components
           (e.g. hidden directories, or build directories such as '_build'). *)
        if not (can_be_namespace_component entry)
        then []
        (* If this directory is itself an include root, let that root's own
           traversal cover it. *)
        else if List.contains entry_path include_roots
        then []
        else walk (ns_prefix @ [entry]) rel'
      else module_candidate_of_file ns_prefix (if root = cwd then rel' else entry_path) entry)
  in
  walk [] ""

(* Build a map from module long name (and interface/implementation role) to the
  file providing it within a single include directory, and check that this map
  is unique: fail hard if any module long name is provided by more than one
  file of the same role. This catches, e.g., a flat [X.Y.Z.fst] and a nested
  [X/Y/Z.fst] both defining module [X.Y.Z], rather than silently picking one.
  Duplicates *across* different include directories remain allowed; later
  directories override earlier ones (see [build_map]). *)
let check_unique_module_names_for_dir (dir:string)
                                      (candidates : list (string & string))
  : ML unit =
  let seen : HashTable.t string string = HashTable.create 100 in
  candidates |> List.iter (fun (longname, path) ->
    let key = String.lowercase longname ^ (if is_interface path then ":i" else ":") in
    match HashTable.try_find seen key with
    | Some prev ->
      raise_error0 Errors.Fatal_DuplicateModuleOrInterface [
        text (Format.fmt4 "Module %s is provided by more than one file in include directory %s: %s and %s." longname dir prev path);
        text "A module must have a unique source file. For example, do not provide both a flat 'X.Y.Z.fst' and a nested 'X/Y/Z.fst' for the same module."
      ]
    | None -> HashTable.add seen key path)

(** Enumerate F* files in all include directories, returning pairs of long names
  and full paths. Explicit and manifest-declared roots are scanned recursively,
  mapping [X/Y/Z.fst] to [X.Y.Z]. Implicit roots and roots containing their
  own [fstar.include] are scanned flat.

    We fail hard if any module long name is provided by more than one file of
    the same role within a single include directory (e.g. both a flat
    [X.Y.Z.fst] and a nested [X/Y/Z.fst]). *)
let scan_include_paths (include_paths : list Find.module_include_path) (cwd : string)
  : ML (list (string & string)) =
  let include_directories = List.map (fun (path:Find.module_include_path) -> path.dir) include_paths in
  include_paths |> List.concatMap (fun (path:Find.module_include_path) ->
    let candidates =
      match path.kind with
      | Find.Recursive -> hierarchical_modules_for_dir cwd include_directories path.dir
      | Find.Flat ->
        safe_readdir_for_include path.dir |> List.concatMap (fun entry ->
          let entry = Filepath.basename entry in
          (* Only an F* source name can be a candidate: check the name before
             building a path and calling [stat] (a flat root such as the cache
             directory may hold many other files). *)
          if None? (check_and_strip_suffix entry) then [] else
          let file_path = if path.dir = cwd then entry else Filepath.join_paths path.dir entry in
          if Filepath.is_directory file_path then []
          else module_candidate_of_file [] file_path entry)
    in
    check_unique_module_names_for_dir path.dir candidates;
    candidates)

(* While enabled (see [with_include_scan_snapshot]), the result of the last
   scan, with the include paths and current directory it was made for. *)
let include_scan_snapshot_enabled : ref bool = mk_ref false
let include_scan_snapshot
  : ref (option ((list Find.module_include_path & string) & list (string & string)))
  = mk_ref None

(* In public interface *)
let with_include_scan_snapshot (f : unit -> ML 'a) : ML 'a =
  let enabled = !include_scan_snapshot_enabled in
  include_scan_snapshot_enabled := true;
  FStarC.Util.finally (fun _ ->
    include_scan_snapshot_enabled := enabled;
    if not enabled then include_scan_snapshot := None) f

(* In public interface *)
let build_inclusion_candidates_list (): ML (list (string & string)) =
  (* Note that [BatList.unique] keeps the last occurrence, that way one can
   * always override the precedence order. *)
  let include_paths = List.unique (Find.module_include_paths_normalized ()) in
  let cwd = Filepath.normalize_file_path (getcwd ()) in
  if not !include_scan_snapshot_enabled
  then scan_include_paths include_paths cwd
  else
    let key = (include_paths, cwd) in
    match !include_scan_snapshot with
    | Some (key', candidates) when key' = key -> candidates
    | _ ->
      let candidates = scan_include_paths include_paths cwd in
      include_scan_snapshot := Some (key, candidates);
      candidates

(** List the contents of all include directories, then build a map from long
    names (e.g. a.b) to pairs of filenames (/path/to/A.B.fst). Long names are
    all normalized to lowercase. The first component of the pair is the
    interface (if any). The second component of the pair is the implementation
    (if any). *)
let build_map (deps:deps) (filenames: list string): ML unit =
  let fs_map, valid_ns_map = deps.file_system_map, deps.valid_namespaces in
  let add_fs_entry key full_path =
    match HashTable.try_find fs_map key with
    | Some (intf, impl) ->
        let iface = is_interface full_path in
        let previous = if iface then intf else impl in
        (match previous with
         | Some prev when prev <> full_path &&
                          Filepath.normalize_file_path prev <> Filepath.normalize_file_path full_path ->
           HashTable.add deps.source_overrides full_path ()
         | _ -> ());
        if iface then
          HashTable.add fs_map key (Some full_path, impl)
        else
          HashTable.add fs_map key (intf, Some full_path)
    | None ->
        if is_interface full_path then
          HashTable.add fs_map key (Some full_path, None)
        else
          HashTable.add fs_map key (None, Some full_path)
  in
  let rec add_ns_entry leaf key : ML unit =
    match namespace_of_module key with
    | None -> ()
    | Some ns ->
      let ns = Ident.string_of_lid ns in
      let keys = Option.dflt [] (HashTable.try_find valid_ns_map ns) in
      HashTable.add valid_ns_map ns (leaf :: keys);
      add_ns_entry leaf ns
  in
  let add_entry key full_path =
    add_fs_entry key full_path
  in
  (* Add files from all include directories *)
  List.iter (fun (longname, full_path) ->
    add_entry (String.lowercase longname) full_path
  ) (build_inclusion_candidates_list ());
  (* All the files we've been given on the command-line must be valid FStar files. *)
  List.iter (fun f ->
    add_entry (module_key_of_file f) f
  ) filenames;
  (* Index the files of each module by tag, then complete the entry of each
     tag [t] of a module [m] (under [m-t]) with the files selected in context
     [t]: e.g. [a-ocaml] gets [A.fsti] and [A-ocaml.fst].  Contexts that are
     not the tag of any file get their entries in [key_in_context]. *)
  let idx : HashTable.t string (list variant) = HashTable.create 100 in
  HashTable.iter fs_map (fun key (intf, impl) ->
    let m, t = split_target key in
    let cur = match HashTable.try_find idx m with Some l -> l | None -> [] in
    HashTable.add idx m ({ v_tag = t; v_intf = intf; v_impl = impl } :: cur));
  (* Sort by tag, so that error messages do not depend on hashing order. *)
  HashTable.keys idx |> List.sortWith String.compare |> List.iter (fun m ->
    add_ns_entry m m;
    let tag_str (v:variant) = match v.v_tag with Some t -> t | None -> "" in
    HashTable.add idx m (List.sortWith (fun v1 v2 -> String.compare (tag_str v1) (tag_str v2))
                           (Option.must (HashTable.try_find idx m))));
  module_variants := idx;
  HashTable.keys fs_map |> List.iter (fun key ->
    match split_target key with
    | _, None -> ()
    | m, t ->
      let pick k =
        match select_variant (variants_of m) k t with
        | Inr (Some v) -> file_of_kind k v
        | _ -> None
      in
      HashTable.add fs_map key (pick KIntf, pick KImpl))

let declared_name pd filename =
  match pd.elts with
  | P_begin_module m :: _ -> Ident.string_of_lid m
  | _ -> module_name_of_file filename

let module_name_in_graph graph fn =
  match HashTable.try_find graph.parse_results fn with
  | Some pd -> declared_name pd fn
  | None -> module_name_of_file fn

let namespace_file deps tgt name =
  match HashTable.try_find deps.valid_namespaces (String.lowercase name) with
  | None -> None
  | Some keys ->
    BU.find_map keys (fun k ->
      match module_path_for_target tgt k with
      | Some fn when BU.starts_with (module_name_in_graph deps fn) (name ^ ".") -> Some fn
      | _ -> None)

let interface_of deps key = 
  if HashTable.size deps.file_system_map = 0
  then build_map deps deps.cmd_line_files;
  interface_of_internal deps.file_system_map key
let implementation_of deps key =
  if HashTable.size deps.file_system_map = 0
  then build_map deps deps.cmd_line_files;
  implementation_of_internal deps.file_system_map key

let string_of_lid (l: lident) (last: bool) =
  let suffix = if last then [ (string_of_id (ident_of_lid l)) ] else [ ] in
  let names = List.map (fun x -> (string_of_id x)) (ns_of_lid l) @ suffix in
  String.concat "." names

(** All the components of a [lident] joined by "." (the last component of the
 * lident is included iff [last = true]).  *)
let lowercase_join_longident (l: lident) (last: bool) =
  String.lowercase (string_of_lid l last)

let namespace_of_lid l =
  String.concat "_" (List.map string_of_id (ns_of_lid l))

let check_module_declaration_against_filename (lid: lident) (filename: string): ML unit =
  let k' = string_of_lid lid true in
  if fst (split_target (Option.must (check_and_strip_suffix (Filepath.basename filename)))) <> k' then
    log_issue lid Errors.Error_ModuleFileNameMismatch [
        Errors.Msg.text (Format.fmt2 "The module declaration \"module %s\" \
          found in file %s does not match its filename." (string_of_lid lid true) filename);
        Errors.Msg.text "Dependencies will be incorrect and the module will not be verified.";
      ]

exception Exit

let dep_subsumed_by d d' =
      match d, d' with
      | PreferInterface l', FriendImplementation l -> l=l'
      | _ -> d = d'

let warned_about : ref (list intf_and_impl) = mk_ref Nil

type namespace_shadows = HashTable.t string (list string)

let ns_index_memo : ref (option (files_for_module_name & namespace_shadows)) =
  mk_ref None

let namespace_index (m:files_for_module_name) : ML namespace_shadows =
  match !ns_index_memo with
  | Some (m', idx) when BU.physical_equality m m' -> idx
  | _ ->
    let idx = HashTable.create 100 in
    HashTable.iter m (fun _ fn ->
      match fn with
      | None, None -> ()
      | Some f, _ | _, Some f ->
        let k = lowercase_module_name f in
        let rec prefixes acc segs : ML unit =
          match segs with
          | [] | [_] -> ()
          | seg :: rest ->
            let prefix = acc ^ seg ^ "." in
            let suffix = String.byte_substring k (String.byte_length prefix) (String.byte_length k) in
            let cur = Option.dflt [] (HashTable.try_find idx prefix) in
            let shadows =
              if Nil? (variants_of (String.lowercase suffix)) then cur
              else suffix :: cur
            in
            HashTable.add idx prefix shadows;
            prefixes prefix rest
        in
        prefixes "" (String.split ['.'] k));
    ns_index_memo := Some (m, idx);
    idx

let check_namespace graph tgt name implicit_open =
  let original_map = graph.file_system_map in
  let sprefix = name ^ "." in
  match HashTable.try_find (namespace_index original_map) (String.lowercase sprefix) with
  | None -> false
  | Some shadows ->
    if implicit_open then
      List.rev shadows |> List.iter (fun short ->
        let full = String.lowercase sprefix ^ short in
        match module_path_for_target tgt full, module_path_for_target tgt short with
        | Some f, Some s when module_name_in_graph graph f = sprefix ^ module_name_in_graph graph s ->
          let short_name = module_name_in_graph graph s in
          let key = Option.must (key_in_context original_map None short tgt) in
          let target = Option.must (HashTable.try_find original_map key) in
          if not (List.mem target !warned_about) then (
            warned_about := target :: !warned_about;
            let open FStarC.Pprint in
            let file = fquotes (doc_of_string (intf_and_impl_to_string target)) in
            log_issue0 Errors.Warning_UnexpectedFile [
              flow (break_ 1) [
                text "Implicitly opening namespace";
                fquotes (doc_of_string sprefix);
                text "shadows module";
                fquotes (doc_of_string short_name);
                text "in file";
                file ^^ dot;
              ];
              text "Rename" ^/^ file ^/^ text "to avoid conflicts.";
            ])
        | _ -> ());
    true

let prelude_lid = Ident.lid_of_str "FStar.Prelude"
let prelude : list (open_kind & lid) = [
   (Open_namespace, Const.fstar_ns_lid);
   (Open_module,    prelude_lid);
]

let prelude_opens = List.map (fun entry -> P_implicit_open_module_or_namespace entry) prelude

//For --ide mode, we stop dependence analysis at interface boundaries
//and do not check for dependence cycles across interface boundaries
let peek_past_interfaces () =
  if Options.Ext.enabled "dep_minimal"|| fly_deps_enabled()
  then false
  else not (Options.ide ())

let exports_of_decls (ds:list decl) : ML (option export_summary) =
  let complete = mk_ref true in
  let binding (p:pattern) : ML (option string) =
    let p = match p.pat with PatAscribed (p, _) -> p | _ -> p in
    let p = match p.pat with PatApp (p, _) -> p | _ -> p in
    match p.pat with
    | PatVar (id, _, _) -> Some (string_of_id id)
    | PatOp id -> Some (AST.compile_op (string_of_id id) (range_of_id id))
    | _ -> None
  in
  let add_decl acc (d:decl) =
    match acc with
    | None -> None
    | Some acc ->
      if List.mem Private d.quals then None
      else if Cons? d.attrs then (complete := false; Some acc)
      else match d.d with
      | Open _ | Pragma _ | TopLevelModule _ -> Some acc
      | Include (m, FStarC.Syntax.Syntax.Unrestricted) -> Some (Inr m :: acc)
      | Val (id, _) -> Some (Inl (string_of_id id) :: acc)
      | TopLevelLet (_, defs) ->
        let names = List.filter_map (fun (p, _) -> binding p) defs in
        if List.length names <> List.length defs then None
        else Some (List.fold_left (fun acc n -> Inl n :: acc) acc names)
      | Tycon (false, false, ts) when List.for_all (function
          | TyconAbbrev _ | TyconAbstract _ -> true
          | _ -> false) ts ->
        Some (List.fold_left (fun acc t -> Inl (AST.id_of_tycon t) :: acc) acc ts)
      | _ -> None
  in
  let entries = List.fold_left add_decl (Some []) ds in
  (* An attribute such as expect_failure can suppress a declaration.
     Without includes, the remaining declarations still prove membership.
     With includes, we cannot determine which binding wins. *)
  if not !complete && List.existsb (fun d -> Include? d.d) ds then None
  else Option.map (fun entries -> !complete, entries) entries

let collect_module_or_decls (filename:string) (m:either modul (list decl)) : ML parsing_data =
  //parse the file and traverse the AST to collect parsing data
  let num_of_toplevelmods = mk_ref 0 in
  let pd : ref parsing_data = mk_ref empty_parsing_data in

  let implicit_use name =
    if not (List.mem name (!pd).implicit_modules) then
      pd := { !pd with implicit_modules = name :: (!pd).implicit_modules }
  in
  let tuple_module dep arity =
    if not dep then Const.pervasives_native_lid
    else if arity = 2 then Const.prims_lid
    else Const.pervasives_lid
  in
  let attr_open = mk_ref None in
  let add_to_parsing_data elt =
    (match !attr_open, elt with
     | Some ns, P_lid lid when nsstr lid <> "" ->
       let hint = Ident.string_of_lid ns ^ "." ^ nsstr lid in
       pd := { !pd with open_hints = hint :: (!pd).open_hints }
     | _ -> ());
    (* An open or alias can change the meaning of the next use of M.x. *)
    let scoped = match elt with
      | P_lid lid -> nsstr lid <> ""
      | P_open _ | P_include _ | P_alias _ | P_dep (false, _) -> true
      | _ -> false
    in
    let rec seen elts : ML bool =
      match elts with
      | [] -> false
      | e :: _ when parsing_data_elt_eq e elt -> true
      | P_open _ :: _
      | P_end_open :: _
      | P_optional_import _ :: _
      | P_alias _ :: _ when scoped -> false
      | _ :: rest -> seen rest
    in
    if (match elt with
        | P_lid lid when Nil? (ns_of_lid lid) -> false
        | P_open (true, _) | P_end_open | P_optional_import _ -> true
        | _ -> not (seen (!pd).elts))
    then pd := { !pd with elts = elt::(!pd).elts }
  in

  let with_open lid (scan:unit -> ML unit) =
    add_to_parsing_data (P_open (true, lid));
    scan ();
    add_to_parsing_data P_end_open
  in
  let rec go (x: either modul (list decl)) : ML unit = match x with
    | Inl (Module {no_prelude; mname; decls})
    | Inl (Interface {no_prelude; mname; decls}) ->
        pd := { !pd with no_prelude; exports = exports_of_decls decls };
        // check_module_declaration_against_filename mname filename;
        add_to_parsing_data (P_begin_module mname);
        collect_decls decls
    | Inr decls ->
        pd := { !pd with no_prelude = true };
        collect_decls decls

  and collect_decls (decls: list decl) : ML unit =
    List.iter (fun x ->
      attr_open := (match x.d with Open (ns, _) -> Some ns | _ -> None);
      List.iter collect_term x.attrs;
      attr_open := None;
      (match x.d with
       | Open (_, FStarC.Syntax.Syntax.AllowList _)
       | Include (_, FStarC.Syntax.Syntax.AllowList _)
       | Friend _ -> pd := { !pd with check_imports = true }
       | _ -> ());
      (match x.d with
       | Open (lid, _) when Cons? x.attrs -> add_to_parsing_data (P_optional_import (None, lid))
       | ModuleAbbrev (id, lid) when Cons? x.attrs -> add_to_parsing_data (P_optional_import (Some id, lid))
       | _ -> collect_decl x.d);
      if List.contains Inline_for_extraction x.quals then
        add_to_parsing_data P_inline_for_extraction) decls

  and collect_decl (d: decl') : ML unit =
    match d with
    | Include (lid, _) -> add_to_parsing_data (P_include lid)
    | Open (lid, _) ->
        add_to_parsing_data (P_open (false, lid))
    | Friend lid ->
        add_to_parsing_data (P_dep (true, Ident.set_lid_range (lowercase_join_longident lid true |> Ident.lid_of_str) (range_of_lid lid)))
    | ModuleAbbrev (ident, lid) ->
        add_to_parsing_data (P_alias (ident, lid))
    | TopLevelLet (_, patterms) ->
        List.iter (fun (pat, t) -> collect_pattern pat; collect_term t) patterms
    | Splice (_, _, t)
    | Assume (_, t)
    | Val (_, t) ->
        collect_term t
    | SubEffect l ->
        add_to_parsing_data (P_lid l.msource);
        add_to_parsing_data (P_lid l.mdest);
        Option.iter collect_term l.lift_op
    | Tycon (_, tc, ts) ->
        begin
        if tc then
            add_to_parsing_data (P_lid Const.tcclass_lid);
        List.iter collect_tycon ts
        end
    | Exception (_, t) ->
        Option.iter collect_term t
    | NewEffect ed ->
          collect_effect_decl ed

    | DeclToBeDesugared tbs ->
        pd := { !pd with requires_full_scope = true };
        tbs.dep_scan
        { scan_term = collect_term;
          scan_binder = collect_binder;
          scan_pattern = collect_pattern;
          add_lident = (fun lid -> add_to_parsing_data (P_lid lid));
          add_open = (fun lid -> with_open lid (fun () -> ()));
          with_open = with_open
        }
        tbs.blob

    | Pragma (Check t)
    | Pragma (Eval t) -> collect_term t
    | UseLangDecls _
    | DeclSyntaxExtension _ ->
        pd := { !pd with requires_full_scope = true }
    | Pragma _
    | Unparseable ->
        ()
    | TopLevelModule lid ->
        incr num_of_toplevelmods;
        if (!num_of_toplevelmods > 1) then
          raise_error lid Errors.Fatal_OneModulePerFile
            (Format.fmt1 "Automatic dependency analysis demands one module per file (module %s not supported)" (string_of_lid lid true)) 
  and collect_tycon (tc: tycon) : ML unit = match tc with
    | TyconAbstract (_, binders, k) ->
        collect_binders binders;
        Option.iter collect_term k
    | TyconAbbrev (_, binders, k, t) ->
        collect_binders binders;
        Option.iter collect_term k;
        collect_term t
    | TyconRecord (_, binders, k, attrs, identterms) ->
        collect_binders binders;
        Option.iter collect_term k;
        List.iter collect_term attrs;
        collect_tycon_record identterms
    | TyconVariant (_, binders, k, identterms) ->
        collect_binders binders;
        Option.iter collect_term k;
        List.iter (fun (_, payload, attrs) ->
          List.iter collect_term attrs;
          match payload with
          | None -> ()
          | Some (VpOfNotation t) | Some (VpArbitrary t) -> collect_term t
          | Some (VpRecord (record, t)) ->
            collect_tycon_record record;
            Option.iter collect_term t) identterms

  and collect_tycon_record (r: list (ident & aqual & attributes_ & term)) : ML unit =
    List.iter (fun (_, aq, attrs, t) ->
            collect_aqual aq;
            attrs |> List.iter collect_term;
            collect_term t) r

  and collect_effect_decl (ed: effect_decl) : ML unit = match ed with
    | DeclareEffect (_, binders) ->
        collect_binders binders
    | DefineEffect (_, binders, decls) ->
        collect_binders binders;
        collect_decls decls

  and collect_binders (binders: list binder) : ML unit =
    List.iter collect_binder binders

  and collect_binder (b: binder) : ML unit =
    collect_aqual b.aqual;
    b.battributes |> List.iter collect_term;
    match b with
    | { b = Annotated (_, t) }
    | { b = NoName t } -> collect_term t
    | _ -> ()

  and collect_aqual (aq: aqual) : ML unit = match aq with
    | Some (Meta t) -> collect_term t
    | Some TypeClassArg -> add_to_parsing_data (P_lid Const.tcresolve_lid)
    | _ -> ()

  and collect_term (t: term) : ML unit =
    collect_term' t.tm

  and collect_constant (c: sconst) : ML unit = match c with
    | Const_machine_int (_, _, signedness, width) ->
        let name = if width = Sizet then "FStar.SizeT" else
          let u = match signedness with | Unsigned -> "U" | Signed -> "" in
          let w = match width with | Int8 -> "8" | Int16 -> "16" | Int32 -> "32" | Int64 -> "64" in
          Format.fmt2 "FStar.%sInt%s" u w in
        add_to_parsing_data (P_implicit_open_module_or_namespace (Open_module, Ident.lid_of_str name))
    | Const_char _ ->
        add_to_parsing_data (P_dep (false, ("fstar.char" |> Ident.lid_of_str)))
    | Const_range_of
    | Const_set_range_of ->
        add_to_parsing_data (P_dep (false, ("fstar.range" |> Ident.lid_of_str)))
    | Const_real _ ->
        (* FStar.Real has a real literal it, don't add a circular dep. *)
        let mm = maybe_module_name_of_file filename in
        if mm <> Some "FStar.Real" then
          add_to_parsing_data (P_dep (false, ("fstar.real" |> Ident.lid_of_str)))
    | _ ->
        ()

  and collect_term' (t: term') : ML unit = match t with
    | Wild ->
        ()
    | Const c ->
        collect_constant c
    | Op (op, ts) ->
        if Ident.string_of_id op = "@" then implicit_use (nsstr Const.list_tot_append_lid);
        List.iter collect_term ts
    | AST.Uvar _ ->
        ()
    | Var lid
    | AST.Projector (lid, _)
    | AST.Discrim lid
    | Name lid ->
        add_to_parsing_data (P_lid lid)
    | Construct (lid, termimps) ->
        if List.length termimps = 1 && List.mem (Ident.string_of_lid lid) ["SMTPat"; "SMTPatT"; "SMTPatOr"] then
          add_to_parsing_data (P_dep (false, Const.pervasives_lid));
        add_to_parsing_data (P_lid lid);
        List.iter (fun (t, _) -> collect_term t) termimps
    | Function (branches, _) ->
      collect_branches branches
    | Abs (pats, t) ->
        collect_patterns pats;
        collect_term t
    | App (t1, t2, _) ->
        collect_term t1;
        collect_term t2
    | Let (_, patterms, t) ->
        List.iter (fun (attrs_opt, (pat, t)) ->
            ignore (Option.map (List.iter collect_term) attrs_opt);
            collect_pattern pat;
            collect_term t)
            patterms;
        collect_term t
    | LetOperator (lets, body) ->
        List.iter (fun (ident, pat, def) ->
            collect_pattern pat;
            collect_term def
        ) lets;
        collect_term body
    | LetOpen (lid, t) ->
        with_open lid (fun () -> collect_term t)
    | LetOpenRecord (r, rty, e) ->
        let rec record_head (t:term) : ML unit =
          match t.tm with
          | App (head, _, _) -> record_head head
          | Var lid -> collect_fieldname lid
          | _ -> ()
        in
        record_head rty;
        collect_term r;
        collect_term rty;
        collect_term e
    | Bind(_, t1, t2)
    | Seq (t1, t2) ->
        collect_term t1;
        collect_term t2
    | If (t1, _, ret_opt, t2, t3) ->
        collect_term t1;
        (match ret_opt with
          | None -> ()
          | Some (_, ret, _) ->
            collect_term ret);
        collect_term t2;
        collect_term t3
    | Match (t, _, ret_opt, bs) ->
        collect_term t;
        (match ret_opt with
          | None -> ()
          | Some (_, ret, _) ->
            collect_term ret);
        collect_branches bs
    | TryWith (t, bs) ->
        collect_term t;
        collect_branches bs
    | Ascribed (t1, t2, None, _) ->
        collect_term t1;
        collect_term t2
    | Ascribed (t1, t2, Some tac, _) ->
        collect_term t1;
        collect_term t2;
        collect_term tac
    | Record (t, idterms) ->
        Option.iter collect_term t;
        List.iter
          (fun (fn, t) ->
            collect_fieldname fn;
            collect_term t)
          idterms
    | Project (t, f) ->
        collect_term t;
        collect_fieldname f
    | Product (binders, t) ->
      collect_binders binders;
      collect_term t
    | Sum (binders, t) ->
        let dep = List.existsb Inl? binders in
        add_to_parsing_data (P_dep (false, tuple_module dep (1 + List.length binders)));
        List.iter (function
          | Inl b -> collect_binder b
          | Inr t -> collect_term t)
          binders;
        collect_term t
    | QForall (binders, (_, ts), t)
    | QExists (binders, (_, ts), t)
    | QuantOp (_, binders, (_, ts), t) ->
        collect_binders binders;
        List.iter (List.iter collect_term) ts;
        collect_term t
    | Refine (binder, t) ->
        collect_binder binder;
        collect_term t
    | NamedTyp (_, t) ->
        collect_term t
    | Paren t ->
        collect_term t
    | Requires t
    | Ensures t
    | Labeled (t, _, _) ->
        collect_term t
    | LexList l -> List.iter collect_term l
    | WFOrder (t1, t2) ->
      add_to_parsing_data (P_dep (false, (Ident.lid_of_str "FStar.WellFounded")));
      begin
        collect_term t1; collect_term t2
      end
    | Decreases t -> collect_term t
    | Quote (t, _) ->
        implicit_use "FStar.Stubs.Reflection.V2.Builtins";
        implicit_use (nsstr Const.term_lid);
        collect_term t
    | Antiquote t
    | VQuote t ->
        collect_term t
    | CalcProof (rel, init, steps) ->
        add_to_parsing_data (P_dep (false, (Ident.lid_of_str "FStar.Calc")));
        begin
        collect_term rel;
        collect_term init;
        List.iter (function CalcStep (rel, just, next) ->
            collect_term rel;
            collect_term just;
            collect_term next) steps
        end

    | IntroForall (bs, p, e) ->
      add_to_parsing_data (P_dep (false, (Ident.lid_of_str "FStar.Classical.Sugar")));
      collect_binders bs;
      collect_term p;
      collect_term e

    | IntroExists(bs, t, vs, e) ->
      add_to_parsing_data (P_dep (false, (Ident.lid_of_str "FStar.Classical.Sugar")));
      collect_binders bs;
      collect_term t;
      List.iter collect_term vs;
      collect_term e

    | IntroImplies(p, q, e) ->
      add_to_parsing_data (P_dep (false, (Ident.lid_of_str "FStar.Classical.Sugar")));
      collect_term p;
      collect_term q;
      collect_term e

    | IntroOr(b, p, q, r) ->
      add_to_parsing_data (P_dep (false, (Ident.lid_of_str "FStar.Classical.Sugar")));
      collect_term p;
      collect_term q;
      collect_term r

    | IntroAnd(p, q, r, e) ->
      add_to_parsing_data (P_dep (false, (Ident.lid_of_str "FStar.Classical.Sugar")));
      collect_term p;
      collect_term q;
      collect_term r;
      collect_term e

    | ElimForall(bs, p, vs) ->
        add_to_parsing_data (P_dep (false, (Ident.lid_of_str "FStar.Classical.Sugar")));
        collect_binders bs;
        collect_term p;
        List.iter collect_term vs

    | ElimExists(bs, p, e) ->
        add_to_parsing_data (P_dep (false, (Ident.lid_of_str "FStar.Classical.Sugar")));
        collect_binders bs;
        collect_term p;
        collect_term e

    | ElimImplies(p, q, e) ->
      add_to_parsing_data (P_dep (false, (Ident.lid_of_str "FStar.Classical.Sugar")));
      collect_term p;
      collect_term q;
      collect_term e

    | ElimAnd(p, q, e) ->
      add_to_parsing_data (P_dep (false, (Ident.lid_of_str "FStar.Classical.Sugar")));
      collect_term p;
      collect_term q;
      collect_term e

    | ElimOr(p, q, e, e') ->
      add_to_parsing_data (P_dep (false, (Ident.lid_of_str "FStar.Classical.Sugar")));
      collect_term p;
      collect_term q;
      collect_term e;
      collect_term e'

    | ListLiteral ts ->
      add_to_parsing_data (P_dep (false, Const.prims_lid));
      List.iter collect_term ts

    | SeqLiteral ts ->
      add_to_parsing_data (P_dep (false, (Ident.lid_of_str "FStar.Seq.Base")));
      List.iter collect_term ts
    
  and collect_patterns (ps: list pattern) : ML unit =
    List.iter collect_pattern ps

  and collect_pattern (p: pattern) : ML unit =
    collect_pattern' p.pat

  and collect_pattern' (p: pattern') : ML unit = match p with
    | PatVar (_, aqual, attrs)
    | PatWild (aqual, attrs) ->
        collect_aqual aqual;
        attrs |> List.iter collect_term

    | PatConst c -> collect_constant c
    | PatRest
    | PatOp _ ->
        ()
    | PatVQuote t ->
        collect_term t
    | PatApp (p, ps) ->
        collect_pattern p;
        collect_patterns ps
    | PatName lid ->
        add_to_parsing_data (P_lid lid)
    | PatTuple (ps, dep) ->
        add_to_parsing_data (P_dep (false, tuple_module dep (List.length ps)));
        collect_patterns ps
    | PatList ps
    | PatOr ps ->
        collect_patterns ps
    | PatRecord lidpats ->
        List.iter (fun (fn, p) -> collect_fieldname fn; collect_pattern p) lidpats
    | PatAscribed (p, (t, None)) ->
        collect_pattern p;
        collect_term t
    | PatAscribed (p, (t, Some tac)) ->
        collect_pattern p;
        collect_term t;
        collect_term tac


  and collect_branches (bs: list branch) : ML unit =
    List.iter collect_branch bs

  and collect_branch (b: branch) : ML unit =
    let (pat, t1, t2) = b in
    collect_pattern pat;
    Option.iter collect_term t1;
    collect_term t2

  and collect_fieldname (fn: lident) : ML unit =
      if nsstr fn <> ""
      then add_to_parsing_data (P_dep (false, lid_of_ids (ns_of_lid fn)))
  in
  go m;
  { !pd with elts = List.rev (!pd).elts }

let maybe_use_interface file_system_map file_name =
   let module_name = module_key_of_file file_name in
    if is_implementation file_name
    && has_interface file_system_map module_name
    then [UseInterface module_name]
    else []

let read_parsing_data (graph:deps) (get_cached:string -> ML (option parsing_data)) filename =
  match HashTable.try_find graph.parse_results filename with
  | Some pd -> pd
  | None ->
    let cached =
      if Some? (FStarC.Parser.Frontend.read_vfs_entry filename) then None
      else get_cached filename
    in
    let pd =
      match cached with
      | Some { elts = P_begin_module m :: _ }
        when Range.file_of_range (range_of_lid m) = Find.source_file_name filename -> Option.must cached
      | _ ->
        let ast, _ = Driver.parse_file filename in
        collect_module_or_decls filename (Inl ast)
    in
    HashTable.add graph.parse_results filename pd;
    pd

let namespace_source graph tgt name =
  match namespace_file graph tgt name with
  | Some file -> Some file
  | None ->
    let keys = Option.dflt [] (HashTable.try_find graph.valid_namespaces (String.lowercase name)) in
    BU.find_map keys (fun k ->
      match module_path_for_target tgt k with
      | Some fn when not (HashTable.mem graph.parse_results fn) ->
        let pd = read_parsing_data graph (fun _ -> None) fn in
        if BU.starts_with (declared_name pd fn) (name ^ ".") then Some fn else None
      | _ -> None)

let is_valid_namespace deps ns =
  let tgt = target_of_file (Range.file_of_range (range_of_lid ns)) in
  Some? (namespace_source deps tgt (Ident.string_of_lid ns))

let file_for_range graph r =
  HashTable.try_find graph.range_files (Range.file_of_range r)

let forwarded_module graph lid id =
  let r = range_of_lid lid in
  match Option.bind (file_for_range graph r) (HashTable.try_find graph.forwarding) with
  | None -> None
  | Some f ->
    let name = Ident.string_of_lid lid ^ "." ^ string_of_id id in
    Option.map (fun owner -> set_lid_range (lid_of_str owner) r)
      (HashTable.try_find f.routes name)

let is_direct_friend graph importer name =
  match Option.bind (file_for_range graph (range_of_lid importer)) (HashTable.try_find graph.forwarding) with
  | Some f -> List.mem (String.lowercase name) f.friends
  | None -> false

let forwarded_namespace graph ns loaded =
  let prefix = Ident.string_of_lid ns ^ "." in
  let seen = HashTable.create 8 in
  let rec reachable fn : ML bool =
    if Some? (HashTable.try_find seen fn) then false
    else begin
      HashTable.add seen fn ();
      BU.starts_with (module_name_in_graph graph fn) prefix ||
      List.existsML reachable (dependences_of graph.file_system_map graph.full_graph graph.cmd_line_files fn)
    end
  in
  let visible lid =
    match file_for_range graph (range_of_lid lid) with
    | None -> false
    | Some fn ->
      let hint =
        match HashTable.try_find graph.forwarding fn with
        | None -> false
        | Some f -> List.existsML (fun s -> BU.starts_with (module_name_in_graph graph s) prefix) f.sources
      in
      hint || reachable fn
  in
  visible ns || List.existsML visible loaded

let source_deps graph filename =
  match HashTable.try_find graph.forwarding filename with
  | None -> []
  | Some f -> f.sources

type member_uses = {
  names: HashTable.t string (option (list string));
  namespaces: list string;
  hints: list file_name;
  spelling_inputs: list file_name;
  fallbacks: list string;
  keep: bool;
}

let no_uses () = { names = HashTable.create 0; namespaces = []; hints = []; spelling_inputs = []; fallbacks = []; keep = false }

(*
  * Construct dependences from the parsing data
  * This is common function for when the parsing data is read from the checked files
  *   or constructed after AST traversal of the module
  *)
let deps_from_parsing_data (read:file_name -> ML parsing_data) (pd:parsing_data) (graph:deps) (filename:string)
  : ML (list dependence & bool & list dependence & member_uses)
= 
  let original_map = graph.file_system_map in
  let deps     : ref (list dependence) = mk_ref [] in
  (* None means at least one use needs the whole module, e.g. an open. *)
  let members = HashTable.create 8 in
  let namespaces = mk_ref [] in
  let hints = mk_ref [] in
  let spelling_inputs = mk_ref [] in
  let keep = mk_ref pd.check_imports in
  let has_inline_for_extraction = mk_ref false in

  let mname = module_key_of_file filename in
  let tgt = target_of_file filename in
  let own_module = lowercase_module_name filename in
  let file = Find.source_file_name filename in
  HashTable.add graph.range_files file filename;
  let file_range =
    let r = Range.set_file_of_range Range.dummyRange file in
    Range.set_use_range r (Range.def_range r)
  in
  (* An implementation is checked against the interface selected for its own
     tag, which must then be the one every context using it selects. *)
  if is_implementation filename then
    check_stable (Some file_range) filename own_module KIntf tgt
      (select_or_fail (Some file_range) own_module KIntf tgt);
  let mo_roots =
    if is_interface filename
    && has_implementation original_map mname
    && peek_past_interfaces()
    then [ UseImplementation mname ]
    else []
  in

  let scope : ref (list (Resolve.binding module_name & bool)) = mk_ref [] in
  let local_scopes = mk_ref [] in
  let push optional binding = scope := (binding, optional) :: !scope in

  let set_interface_inlining () =
    if is_interface filename
    then has_inline_for_extraction := true
  in

  (* A qualified reference to the module being scanned (e.g. [Prims._assert] in
     Prims.fst) is not a dependence. The key may carry a tag. An implementation
     depends on its own interface through [maybe_use_interface]. *)
  let is_self_reference d =
    match d with
    | PreferInterface key -> fst (split_target key) = own_module
    | _ -> false
  in

  let add_dep d member =
    if not (is_self_reference d) then (
      let key = module_name_of_dep d in
      (match member, HashTable.try_find members key with
       | None, _ -> HashTable.add members key None
       | Some _, Some None -> ()
       | Some id, None -> HashTable.add members key (Some [id])
       | Some id, Some (Some ids) -> HashTable.add members key (Some (id :: ids)));
      if not (List.existsML (dep_subsumed_by d) !deps)
      then deps := d :: !deps
    )
  in

  let dep_edge module_name is_friend =
    if is_friend then FriendImplementation module_name
    else PreferInterface module_name
  in

  (* Resolve [full] from this file's context,
     checking that the files it depends on are fixed by its tag: always the
     interface, and the implementation if it is befriended or stands in for
     a missing interface. *)
  let resolve_dep lid full is_friend exact : ML (option module_name) =
    let r = range_of_lid lid in
    let has_range = Range.file_of_range r <> Range.file_of_range Range.dummyRange in
    let rng = Some (if has_range then r else file_range) in
    (* In fly-deps mode an interface also carries the friends of its
       implementation; blame the file the dependence comes from, and resolve
       it in that file's context (e.g. [A.fsti] carries the friends of
       [A-model.fst]). *)
    let from = if has_range then Range.file_of_range r else filename in
    let tgt = if from = filename then tgt else target_of_file from in
    let name = Ident.string_of_lid full in
    let m = String.lowercase name in
    (* File names fix the module name only up to case. A change to a
       rejected header can make it shadow the current binding. *)
    let matches key =
      let fn = file_of_dep original_map [] (PreferInterface key) in
      if fn = filename then module_name_in_graph graph fn = name else
      match (read fn).elts with
      | P_begin_module declared :: _ when not (lid_equals declared full) ->
        spelling_inputs := fn :: !spelling_inputs;
        false
      | _ -> true
    in
    if Nil? (variants_of m) then None else
    match key_in_context original_map rng m tgt with
    | None -> None
    | Some key when exact && not (matches key) -> None
    | Some key ->
      if m <> own_module then begin
        let i = select_or_fail rng m KIntf tgt in
        check_stable rng from m KIntf tgt i;
        if is_friend || None? i then
          check_stable rng from m KImpl tgt (select_or_fail rng m KImpl tgt)
      end;
      Some key
  in

  let filename_of_entry entry =
    match entry with
    | Some f, _ | _, Some f -> Some f
    | _ -> None
  in
  let add_hint file =
    match file with
    | None -> ()
    | Some fn -> hints := fn :: !hints
  in
  let check_spelling lid key =
    let entry = HashTable.try_find original_map key in
    match Option.bind entry filename_of_entry with
    | Some f when module_name_of_file f = Ident.string_of_lid lid -> ()
    | _ -> keep := true
  in
  let resolve_in_scope lid honor_ns =
    let lookup full =
      let exact = not honor_ns || not (lid_equals lid full) in
      resolve_dep lid full false exact
    in
    (* An attributed import can be rolled back. Record its dependency
       and continue to the first unconditional binding in one pass. *)
    let accept (_, optional) key =
      if optional then add_dep (PreferInterface key) None;
      not optional
    in
    Resolve.resolve_module fst lookup accept honor_ns lid !scope
  in

  let scope_hint lid =
    if Cons? !namespaces then begin
      let lookup full =
        if lid_equals lid full then None
        else module_path_for_target tgt (lowercase_join_longident full true)
      in
      let project = function
        | Resolve.Namespace ns, _ -> Resolve.Namespace ns
        | _ -> Resolve.Other in
      add_hint (Resolve.resolve_module project lookup (fun _ _ -> true) true lid !scope)
    end
  in

  let record_open_module lid is_include =
    match resolve_in_scope lid false with
    | None -> false
    | Some key ->
      if is_include && fst (split_target key) = own_module then keep := true;
      add_dep (PreferInterface key) None;
      true
  in

  let record_open_namespace lid (implicit_open:bool) optional =
    let name = Ident.string_of_lid lid in
    let r = check_namespace graph tgt name implicit_open in
    push optional (Resolve.Namespace lid);
    if not implicit_open then begin
      if Range.file_of_range (range_of_lid lid) = file then
        namespaces := name :: !namespaces;
      if not r then begin
        keep := true;
        log_issue lid Errors.Warning_ModuleOrFileNotFoundWarning
          (Format.fmt1 "No modules in namespace %s and no file with that name either" (string_of_lid lid true))
      end
    end
  in

  let record_open let_open lid optional =
    if let_open then begin
      local_scopes := !scope :: !local_scopes;
      scope_hint lid
    end;
    if not (record_open_module lid false) then begin
      let may_be_alias = Nil? (ns_of_lid lid) && List.existsb (function
        | Resolve.Abbreviation (id, _), true -> string_of_id id = Ident.string_of_lid lid
        | _ -> false) !scope in
      if not may_be_alias || Some? (HashTable.try_find graph.valid_namespaces (lowercase_join_longident lid true)) then
        record_open_namespace lid false (optional || may_be_alias)
    end
  in

  let end_open () =
    match !local_scopes with
    | outer :: rest ->
      scope := outer;
      local_scopes := rest
    | [] -> failwith "Unbalanced local open"
  in

  let record_implicit_open_module_or_namespace (lid, kind) =
    match kind with
    | Open_namespace when lid_equals lid Const.fstar_ns_lid ->
      push false (Resolve.Namespace lid)
    | Open_namespace -> record_open_namespace lid true false
    | Open_module -> ignore (record_open_module lid false)
  in

  let record_module_alias ident lid optional =
    let full = lowercase_join_longident lid true in
    // Only fully qualified module aliases are allowed.
    match resolve_dep lid lid false true with
    | Some alias ->
      check_spelling lid alias;
      push optional (Resolve.Abbreviation (ident, alias));
      add_dep (dep_edge alias false) None;
      true
    | None ->
      keep := true;
      if None? (module_path_for_target tgt full) then
        log_issue lid Errors.Warning_ModuleOrFileNotFoundWarning
          (Format.fmt1 "module not found in search path: %s" full);
      false
  in

  let add_dep_on_module lid is_friend member =
    if !dbg then Format.print1 "Adding dep on module %s ..\n" (show lid);
    let resolved =
      if is_friend then resolve_dep lid lid true false else resolve_in_scope lid true
    in
    match resolved with
    | Some module_name ->
      if is_friend
      && fly_deps_enabled()
      then (
        let already_depends_on_iface =
          !deps
          |> List.existsb (function
              | PreferInterface mname' -> mname' = mname
              | _ -> false)
        in
        if already_depends_on_iface then
           raise_error (range_of_lid lid) Errors.Fatal_CyclicDependence [
            text "Friend dependences must be declared as the first dependence on a module.";
            text (Format.fmt1 "A non-friend dependence was already found on module %s." module_name)
          ]

      );
      add_dep (dep_edge module_name is_friend) member
    | None ->
      if Some? member then keep := true;
      if !dbg then
        log_issue lid Errors.Warning_UnboundModuleReference
          (Format.fmt1 "Unbound module reference %s" (show lid))
  in

  let record_lid lid =
    (* Thanks to the new `?.` and `.(` syntaxes, `lid` is no longer a
      module name itself, so only its namespace part is to be
      recorded as a module dependency.  *)
    match ns_of_lid lid with
    | [] -> ()
    | ns ->
      let module_name = Ident.lid_of_ids ns in
      scope_hint module_name;
      let member =
        if pd.requires_full_scope || Range.file_of_range (range_of_lid lid) <> file
        then None
        else Some (string_of_id (ident_of_lid lid))
      in
      add_dep_on_module module_name false member
  in

  let begin_module lid =
    if Cons? (ns_of_lid lid) then (
      if !dbg then Format.print1 "Begin module %s ..\n" (show lid);
      record_open_namespace (Ident.lid_of_ids (ns_of_lid lid)) true false
    )
  in

  (* A module header opens its own namespace. A fragment gets the
     active implicit opens in scope order from the desugarer. *)
  let elts = if pd.no_prelude then pd.elts else prelude_opens @ pd.elts in
  begin
    elts |> List.iter (fun elt ->
      match elt with
      | P_begin_module lid -> begin_module lid
      | P_open (b, lid) -> record_open b lid false
      | P_end_open -> end_open ()
      | P_optional_import (None, lid) -> record_open false lid true
      | P_optional_import (Some id, lid) -> ignore (record_module_alias id lid true)
      | P_include lid ->
        if not (record_open_module lid true) then keep := true
      | P_implicit_open_module_or_namespace (k, lid) -> 
        if !dbg then Format.print1 "Implicitly opening %s ..\n" (show lid);
        record_implicit_open_module_or_namespace (lid, k)
      (* Syntax can resolve a prelude name through an open namespace.
         Only the shadowing module needs a separate edge. *)
      | P_dep (false, lid) when not pd.no_prelude &&
          (lid_equals lid Const.prims_lid || lid_equals lid Const.pervasives_lid ||
           lid_equals lid Const.pervasives_native_lid) ->
        (match resolve_in_scope lid true with
         | Some key when fst (split_target key) <> lowercase_join_longident lid true ->
           add_dep (PreferInterface key) None
         | _ -> ())
      | P_dep (b, lid) -> add_dep_on_module lid b None
      | P_alias (id, lid) -> ignore (record_module_alias id lid false)
      | P_lid lid -> record_lid lid
      | P_inline_for_extraction -> set_interface_inlining ())
  end;
  List.iter (fun name ->
    add_hint (module_path_for_target tgt (String.lowercase name))) pd.open_hints;
  !deps, !has_inline_for_extraction, mo_roots,
  { names = members; namespaces = !namespaces; hints = !hints; spelling_inputs = !spelling_inputs;
    fallbacks = pd.implicit_modules; keep = !keep }

let refine_deps (graph:deps) filename (edges:dependences) (members:member_uses) : ML (dependences & bool) =
  let keep = mk_ref members.keep in
  let routes = HashTable.create 0 in
  let sources = mk_ref members.spelling_inputs in
  let fs = graph.file_system_map in
  let source key = file_of_dep fs graph.cmd_line_files (PreferInterface key) in
  let summaries = HashTable.create 8 in
  let direct_friends = HashTable.create 0 in
  (* A checked file has the same inputs when reached through another
     root. Only its own friends affect its choice of re-exports. The
     implementation's friends preload dependencies for its interface. *)
  edges |> List.iter (function
    | FriendImplementation k when not (is_interface filename) ->
      HashTable.add direct_friends (file_of_dep fs [] (PreferInterface k)) ()
    | _ -> ());
  (* Reuse the target selected at each include. Resolving the same
     module again at the use site can select a different variant. *)
  let summary key =
    match HashTable.try_find summaries key with
    | Some s -> s
    | None ->
      let fn = source key in
      let info =
        let exposed = HashTable.mem direct_friends fn in
        if is_implementation fn && has_interface fs key then None
        else
        match HashTable.try_find graph.parse_results fn, deps_try_find graph.full_graph fn with
        | Some { elts = P_begin_module m :: _; exports = Some (complete, entries) }, Some node
          when not node.keep_module && Ident.string_of_lid m = module_name_of_file fn ->
          (* A loaded implementation can change the set of names. A name
             declared in the interface still resolves through this module. *)
          if exposed then Some (fn, false, List.filter_map (function
            | Inl name -> Some (Inl name)
            | _ -> None) entries)
          else
          let included = HashTable.create 8 in
          node.edges |> List.iter (function
            | PreferInterface k -> HashTable.add included (module_name_of_file (source k)) k
            | _ -> ());
          let resolved = entries |> List.filter_map (function
            | Inl n -> Some (Inl n)
            | Inr lid -> Option.map Inr (HashTable.try_find included (Ident.string_of_lid lid)))
          in
          if List.length resolved = List.length entries then Some (fn, complete, resolved)
          else None
        | _ -> None
      in
      HashTable.add summaries key info;
      info
  in
  let refine key names =
    let open FStarC.Syntax.NameResolution in
    let names = remove_dups_fast names in
    let wanted = HashTable.create (List.length names) in
    let found = HashTable.create (List.length names) in
    List.iter (fun n -> HashTable.add wanted n ()) names;
    let consulted = mk_ref [] in
    (* Summaries only contain unrestricted includes. Search all requested
       names in one pass. Before following an include or falling through
       to another module, record the source that could shadow that choice. *)
    let candidates k =
      match summary k with
      | None -> [Local_result Cont_fail]
      | Some (fn, complete, entries) ->
        let rec scan acc mark entries : ML (list (step string (either (string & string) string))) =
          let record acc = if mark then Local_result (Cont_ok (Inr fn)) :: acc else acc in
          match entries with
          | [] ->
            let rest = if complete then record acc else Local_result Cont_fail :: acc in
            List.rev rest
          | Inl n :: rest ->
            let acc = if HashTable.mem wanted n
                      then Local_result (Cont_ok (Inl (n, k))) :: acc
                      else acc in
            scan acc mark rest
          | Inr dep :: rest -> scan (Visit dep :: record acc) false rest
        in
        scan [] true entries
    in
    let accept = function
      | Inr fn -> consulted := fn :: !consulted; false
      | Inl (name, owner) ->
        if not (HashTable.mem wanted name) then false
        else if owner = key then true
        else begin
          HashTable.remove wanted name;
          HashTable.add found name owner;
          HashTable.size wanted = 0
        end
    in
    walk_includes (fun k -> k) candidates accept key;
    if HashTable.size wanted <> 0 then [PreferInterface key]
    else begin
      let found = List.map (fun n -> n, Option.must (HashTable.try_find found n)) names in
      let via = module_name_of_file (source key) in
      sources := !consulted @ !sources;
      List.iter (fun (name, owner) ->
        HashTable.add routes (via ^ "." ^ name) (module_name_of_file (source owner))) found;
      found |> List.map snd |> remove_dups_fast |> List.rev
            |> List.filter_map (fun owner ->
              if HashTable.mem direct_friends (source owner) then None
              else Some (PreferInterface owner))
    end
  in
  let has_includes key =
    match HashTable.try_find graph.parse_results (source key) with
    | Some { exports = Some (_, entries) } -> List.existsb Inr? entries
    | _ -> false
  in
  let result = edges |> List.collect (function
    | PreferInterface key ->
      (match HashTable.try_find members.names key with
       | Some (Some names) when has_includes key -> refine key names
       | _ -> [PreferInterface key])
    | d -> [d])
  in
  let witness dg ds matches =
    let seen = HashTable.create 8 in
    let rec path edge : ML (option (dependence & list file_name)) =
      let f = file_of_dep fs graph.cmd_line_files edge in
      if Some? (HashTable.try_find seen f) then None
      else if matches (module_name_of_file f) then Some (edge, [f])
      else begin
        HashTable.add seen f ();
        match deps_try_find dg f with
        | None -> None
        | Some node ->
          Option.map (fun (d, p) -> d, f :: p) (BU.find_map node.edges path)
      end
    in
    BU.find_map ds path
  in
  (* Some syntax generates names after dependency analysis, such as the
     fallback for @. Keep those names available if an import supplied them. *)
  let result = List.fold_left (fun ds name ->
    let matches n = n = name in
    if Some? (witness graph.dep_graph ds matches) then ds
    else match witness graph.full_graph edges matches with
         | None -> ds
         | Some (edge, path) ->
           sources := path @ !sources;
           edge :: ds) result members.fallbacks
  in
  if Some? (deps_try_find graph.full_graph filename) then
    remove_dups_fast members.namespaces |> List.iter (fun name ->
      let matches n = BU.starts_with n (name ^ ".") in
      if not (matches (module_name_of_file filename)) &&
         None? (witness graph.dep_graph result matches) then
        match witness graph.full_graph edges matches with
        | Some (_, path) -> sources := path @ !sources
        | None ->
          match List.tryFind (fun f -> matches (module_name_of_file f)) members.hints with
          | Some fn -> sources := fn :: !sources
          | None ->
            match namespace_source graph (target_of_file filename) name with
            | Some fn -> sources := fn :: !sources
            | None -> keep := true);
  HashTable.remove graph.file_deps filename;
  if HashTable.size routes = 0 && Nil? !sources && HashTable.size direct_friends = 0 then
    HashTable.remove graph.forwarding filename
  else HashTable.add graph.forwarding filename {
    routes;
    friends = List.map lowercase_module_name (HashTable.keys direct_friends);
    sources = List.sortWith (fun f g -> String.compare (module_stem_of_file f) (module_stem_of_file g))
                 (remove_dups_fast !sources)
  };
  (* As in List.unique, keep the last occurrence to preserve load order. *)
  let seen = HashTable.create 8 in
  let add acc d =
    let k = dep_to_string d in
    if HashTable.mem seen k then acc
    else (HashTable.add seen k (); d :: acc)
  in
  List.fold_left add [] (List.rev result), !keep

(* JP: it looks like the code was changed but the comments were never updated.
 * In particular, we no longer compute transitive dependencies, and we no longer
 * map lowercase module names to filenames. *)

// Used by F*.js
let collect_one_cache : ref (HashTable.t string (list dependence & list dependence & bool)) =
  mk_ref (HashTable.create 0)

let set_collect_one_cache (cache: HashTable.t string (list dependence & list dependence & bool)) : ML unit =
  collect_one_cache := cache

let dep_graph_copy dep_graph =
    let (Deps g) = dep_graph in
    Deps (HashTable.copy g)

let widen_deps friends dep_graph file_system_map widened =
    let widened = mk_ref widened in
    let (Deps dg) = dep_graph in
    let (Deps dg') = deps_empty() in
    let widen_one deps =
      deps |> List.map (fun d ->
        match d with
        | PreferInterface m
            when (List.contains m friends &&
                 has_implementation file_system_map m) ->
          widened := true;
          FriendImplementation m
        | _ -> d)
    in
    HashTable.fold
       dg
       (fun filename dep_node () ->
          HashTable.add
            dg'
            filename
            ({dep_node with edges=widen_one dep_node.edges; color=White}))
       ();
    !widened, Deps dg'

let topological_dependences_of'
        file_system_map
        dep_graph
        interfaces_needing_inlining
        root_files
        widened
    : ML (list file_name
    & bool) =
    let rec all_friend_deps_1
            dep_graph
            (cycle:list file_name)
            (acc: list module_name & list string)
            filename
    : ML _ =
    let (all_friends, all_files) = acc in
    let dep_node = Option.must (deps_try_find dep_graph filename) in
    match dep_node.color with
    | Gray ->
        failwith "Impossible: cycle detected after cycle detection has passed"
    | Black ->
        (* If the element has been visited already, then the map contains all its
            * dependencies. Otherwise, the map only contains its direct dependencies. *)
        all_friends, all_files
    | White ->
        if !dbg
        then Format.print2 "Visiting %s: direct deps are %s\n"
                filename (show dep_node.edges);
        (* Unvisited. Compute. *)
        deps_add_dep dep_graph filename ({dep_node with color=Gray});
        let all_friends, all_files =
            all_friend_deps
                dep_graph cycle (all_friends, all_files)
                (dependences_of file_system_map
                                dep_graph
                                root_files
                                filename)
        in
        (* Mutate the graph to mark the node as visited *)
        deps_add_dep dep_graph filename ({dep_node with color=Black});
        if !dbg
        then Format.print1 "Adding %s\n" filename;
        (* Also build the topological sort (Tarjan's algorithm). *)
        List.collect
          (function | FriendImplementation m -> [m]
                    | d -> [])
         dep_node.edges
        @all_friends,
        filename :: all_files
    and all_friend_deps dep_graph cycle all_friends filenames : ML _ =
        List.fold_left
                (fun all_friends k ->
                        all_friend_deps_1 dep_graph (k :: cycle) all_friends k)
                all_friends
                filenames
    in

    (* An important requirement is that in addition to files being
       emitted in topological order, we require implementation files
       to immmediately follow their interface files (if any) in the
       final order.

       This is because the interleaving semantics of
       interfaces+implementation relies on these files being adjacent
       in the dependence order.

       This is enforced in several steps.

       First, every implementation file contains its interface file as
       its *LAST* dependence. In a simple scenario, when scanning an
       the dependences of an implementation file, we will encounter
       its interface last, and so we would complete the dependence
       scan of all the dependences of the implementation;then the
       dependences of the interface file; then emit the interface file
       in the topological sort (above); followed immediately by the
       implementation.

       More complex situations arise due to friend modules where some
       modules in the dependence graph may rely only on the module's
       interface, whereas others may rely on its implementation.

       Further complications arise from cross-module inlining, where,
       the extraction of one module may depend on the implementation
       details of another module.

       To handle this, we compute the file list in several phases:

        1. If codegen is set, then we need to inline across
           interface boundaries for modules M that are in the
           interfaces_needing_inlining list. So, we transform the
           dependence graph updating every interface dependence on
           such a module M into a friend dependence on that module's
           implementation.

        2. Then, we traverse the graph in topological order
           encountering all friend modules reachable from the
           specified roots.

        3. Then, we alter the dependences to turn every occurrence of
           a interface dependence of a friend module into an
           implementation dependence. Note, this does not change the
           set of files reachable from the given roots.

        4. A second traversal now collects all the files in dependence
           order, ensuring that implementation and interface files are
           adjacent in the dependence order, since the interface is
           always the last dependence of an implementation.

       This ensures that for a given set of roots, every module that
       needs to be friended or inlined is marked as a friend for
       *every* module in the dependence graph, avoiding "double
       vision" problems of some modules seeing the interface only
       whereas others requiring both interface+implementation.

       So, when traversing the graph, we always encounter friend
       module implementaions first, then their interfaces, emitting
       them adjacent to the each other in the final order.
    *)
    (* A named interface can be visited too early even after widening
       the edges. Visit it through its implementation instead. *)
    let roots_without_paired_interfaces roots implementations =
      let paired = HashTable.create 8 in
      List.iter (fun k ->
        Option.iter (fun f -> HashTable.add paired f ()) (interface_of_internal file_system_map k)
      ) implementations;
      List.filter (fun f -> not (HashTable.mem paired f)) roots
    in
    let implementations = List.filter_map (fun f ->
      if is_implementation f then Some (module_key_of_file f) else None) root_files in
    let roots = roots_without_paired_interfaces root_files implementations in
    let friends, all_files_0 =
        all_friend_deps dep_graph [] ([], []) roots
    in
    if !dbg
    then Format.print3 "Phase1 complete:\n\t\
                       all_files = %s\n\t\
                       all_friends=%s\n\t\
                       interfaces_with_inlining=%s\n"
                   (String.concat ", " all_files_0)
                   (String.concat ", " (remove_dups_fast friends))
                   (String.concat ", " (interfaces_needing_inlining));
    if fly_deps_enabled() //no need to widen; we enforce that friends are first deps
    then all_files_0, false
    else begin
      match friends with
      | [] -> all_files_0, false
      | _ -> 
        let widened, dep_graph = widen_deps friends dep_graph file_system_map widened in
        let _, all_files =
          if !dbg
          then Format.print_string "==============Phase2==================\n";
          all_friend_deps dep_graph [] ([], []) (roots_without_paired_interfaces roots friends)
        in
        if !dbg
        then Format.print1 "Phase2 complete: all_files = %s\n" (String.concat ", " all_files);
        all_files,
        widened
    end

let phase1
        file_system_map
        dep_graph
        interfaces_needing_inlining
        for_extraction
=
    if !dbg
    then Format.print_string "==============Phase1==================\n";
    let widened = false in
    if for_extraction
    then widen_deps interfaces_needing_inlining dep_graph file_system_map widened
    else widened, dep_graph

let topological_dependences_of
        file_system_map
        dep_graph
        interfaces_needing_inlining
        root_files
        for_extraction
    : ML (list file_name
    & bool) =

    let widened, dep_graph = phase1 file_system_map dep_graph interfaces_needing_inlining for_extraction in
    topological_dependences_of' file_system_map dep_graph interfaces_needing_inlining root_files widened

let all_files_in_include_paths () =
  let paths = Find.full_include_path () in
  List.collect
    (fun path -> 
      let files = safe_readdir_for_include path in
      let files = List.filter (fun f -> List.existsb (fun ext -> Util.ends_with f ext) (all_file_suffixes ())) files in
      List.map (fun file -> Filepath.join_paths path file) files)
    paths

let build_dep_graph_for_files
      (files:list string)
      (all_cmd_line_files:list string)
      (graph:deps)
      (get_parsing_data_from_cache:string -> ML (option parsing_data))
: ML (list string) //interfaces needing inlining
= (* The dependency graph; keys are lowercased module names, values = list of
   * lowercased module names this file depends on. *)
  let file_system_map = graph.file_system_map in
  let dep_graph = graph.full_graph in
  let pending = mk_ref [] in
  let extra_roots = mk_ref [] in
  let read = read_parsing_data graph get_parsing_data_from_cache in
  let interfaces_needing_inlining = mk_ref [] in
  let add_interface_for_inlining l =
    let l = module_key_of_file l in
    interfaces_needing_inlining := l :: !interfaces_needing_inlining
  in
  (* discover: Do a graph traversal starting from file_name
   *           filling in dep_graph with the dependences *)
  let rec discover_one (file_name:file_name) : ML unit =
    match deps_try_find dep_graph file_name with
    | Some {color = Gray} when fly_deps_enabled () ->
      raise_error0 Errors.Fatal_CyclicDependence
        (Format.fmt1 "Recursive dependency on module %s." file_name)
    | Some _ -> ()
    | None ->
    begin
      let deps, mo_roots, needs_interface_inlining, members =
        match HashTable.try_find !collect_one_cache file_name with
        | Some cached ->
          debug_print (fun _ -> 
            Format.print1 "Using cached parsing data for %s\n" file_name
          );
          HashTable.add graph.parse_results file_name empty_parsing_data;
          let edges, roots, inlining = cached in
          edges, roots, inlining, no_uses ()
        | None ->
          let pd = read file_name in
          let deps, needs_interface_inlining, additional_roots, members =
            deps_from_parsing_data read pd graph file_name
          in
          deps, additional_roots, needs_interface_inlining, members
      in
      debug_print (fun _ -> 
        Format.print3 "collect_one (%s) : deps=%s; mo_roots=%s\n"
          file_name (show deps) (show mo_roots)
      );
      if needs_interface_inlining
      then add_interface_for_inlining file_name;
      let deps = deps @ maybe_use_interface file_system_map file_name in
      let dep_node : dep_node = {
        edges = List.unique deps;
        keep_module = members.keep;
        color = White;
      } in
      deps_add_dep dep_graph file_name { dep_node with color = Gray };
      (* The cycle detection below peeks past the interfaces this file uses,
         through the keys of its context: e.g. a file [B-model.fst] uses
         [A.fsti] under [a-model], whose implementation [A-model.fst] is not
         an [mo_root] of [A.fsti] (that is only its common implementation). *)
      let impls_in_context =
        if peek_past_interfaces () then
          deps |> List.collect (function
            | UseInterface k
            | PreferInterface k ->
              (match implementation_of_internal file_system_map k with
               | Some f when f <> file_name -> [f]
               | _ -> [])
            | _ -> [])
        else []
      in
      (* --dep lists every file of a module, whatever its tag: the files of
         the other targets (e.g. [A-ocaml.fst], [A-model.fst]) are reached
         by no reference from a common file, but have to be checked too
         (doc/ref/targets.md). *)
      let other_variants =
        if Some? (Options.dep ()) && peek_past_interfaces () then
          variants_of (lowercase_module_name file_name)
          |> List.collect (fun v ->
               (match v.v_intf with Some f -> [f] | None -> []) @
               (match v.v_impl with Some f -> [f] | None -> []))
          |> List.filter (fun f -> f <> file_name)
        else []
      in
      let files_of = List.map (file_of_dep file_system_map all_cmd_line_files) in
      List.iter discover_one (files_of deps);
      deps_add_dep dep_graph file_name dep_node;
      pending := (file_name, dep_node, members) :: !pending;
      (* Additional roots do not form dependency edges. Follow them after
         the current traversal so an implementation always sees the refined
         dependencies of its interface. *)
      extra_roots := files_of mo_roots @ impls_in_context @ other_variants @ !extra_roots
    end
  in
  let rec discover files : ML unit =
    List.iter discover_one files;
    match !extra_roots with
    | [] -> ()
    | more -> extra_roots := []; discover (List.rev more)
  in
  profile (fun () -> discover files) "FStarC.Parser.Dep.discover";
  List.iter (fun (fn, node, members) ->
    let edges, keep = refine_deps graph fn node.edges members in
    let keep_module = keep ||
      List.existsML (fun f ->
        match deps_try_find dep_graph f with
        | Some n -> n.keep_module
        | None -> false) (files_of_dependences fn file_system_map all_cmd_line_files node.edges)
    in
    if keep_module then deps_add_dep dep_graph fn { node with keep_module };
    deps_add_dep graph.dep_graph fn { node with edges; keep_module }) (List.rev !pending);
  !interfaces_needing_inlining


let root_friends : ref (list lident) = mk_ref []
let set_root_friends (ls:list lident) : ML unit = root_friends := ls

let collect_deps_of_decl (deps:deps) (filename:string) (ds:list decl)
  (scope_pds: list parsing_data_elt)
  (get_parsing_data_from_cache:string -> ML (option parsing_data))
: ML (list file_name)
= let roots =
    match ds with
    | {d=TopLevelModule l; attrs}::_ -> 
      if !dbg then 
        Format.print2 "Top-level module %s with attrs=%s\n"
            (show l)
            (show attrs);
      let no_prelude =
        Options.no_prelude () || (* only affects current module *)
        attrs |> List.existsb (function t ->
          match t.tm with
          | Const (FStarC.Const.Const_string ("no_prelude", _)) -> true
          | _ -> false)
      in
      Inl <| Parser.AST.Module { mname = l; decls = ds; no_prelude }
   | _ -> Inr ds
  in
  if HashTable.size deps.file_system_map = 0
  then build_map deps [filename];
  let pd = collect_module_or_decls filename roots in
  let pd =
    match HashTable.try_find deps.parse_results filename with
    | Some full -> { pd with requires_full_scope = pd.requires_full_scope || full.requires_full_scope;
                             implicit_modules = remove_dups_fast (pd.implicit_modules @ full.implicit_modules) }
    | None -> pd
  in
  debug_print (fun _ -> 
    Format.print2 "Got pds=%s and scope_pds=%s\n" (show pd.elts) (show scope_pds));
  (* Scanning the module header of an implementation makes its own interface a
     dependence: the interface's checked sigelts seed the to-do list against
     which the implementation is checked. The interface may itself depend on
     modules that the implementation befriends, and a friend dependence has to
     be the first dependence on a module; so the whole file is scanned for
     [friend] declarations here, even though only the header is being processed. *)
  let own_interface, own_friends =
    match ds with
    | {d=TopLevelModule _}::_ when is_implementation filename -> (
      match interface_of_internal deps.file_system_map (module_key_of_file filename) with
      | None -> None, []
      | Some iface ->
        let ast, _ = Driver.parse_file filename in
        let friends =
          decls_of_modul ast |> List.collect (fun d ->
            match d.d with
            | Friend lid -> [P_dep (true, Ident.set_lid_range (lowercase_join_longident lid true |> Ident.lid_of_str) (range_of_lid lid))]
            | _ -> [])
        in
        Some iface, friends
    )
    | _ ->
      (* The IDE submits one fragment at a time. A new header resets
         the scope. Later fragments retain its friend declarations. *)
      let previous =
        match roots, HashTable.try_find deps.forwarding filename with
        | Inr _, Some f when Nil? !root_friends ->
          List.map (fun name -> P_dep (true, Ident.lid_of_str name)) f.friends
        | _ -> []
      in
      None, previous
  in
  let pd = { pd with elts = List.map (fun l -> P_dep (true, l)) !root_friends
                             @ own_friends
                             @ List.rev scope_pds @ pd.elts } in
  let direct_deps, _has_inline_for_extraction, _additional_roots, members =
    deps_from_parsing_data (read_parsing_data deps get_parsing_data_from_cache) pd deps filename in
  debug_print (fun _ ->
     Format.print3 "direct deps of %s is %s, mo_roots=%s\n" 
      (show ds) (show direct_deps) (show _additional_roots)); 
  let roots edges =
    List.map (file_of_dep deps.file_system_map []) edges @ list_of_option own_interface
  in
  let files = roots direct_deps in
  let inline_ifaces = build_dep_graph_for_files files [] deps get_parsing_data_from_cache in
  let checked, _ = refine_deps deps filename direct_deps members in
  let graph, files =
    if Some? (Options.codegen ()) || Options.ide () then deps.full_graph, files
    else deps.dep_graph, roots checked
  in
  let filenames, _ = topological_dependences_of deps.file_system_map graph inline_ifaces files false in
  deps.all_files := RBSet.union (!deps.all_files) (RBSet.from_list filenames);
  filenames

(** Collect the dependencies for a list of given files.
    And record the entire dependence graph in the memoized state above **)
(*
 * get_parsing_data_from_cache is a callback passed by caller
 *   to read the parsing data from checked files
 *)

(** Find all F* files in a directory, respecting fstar.include for subdirectory traversal.
    Uses Find.expand_include_d to determine which subdirectories to visit. *)
let all_fstar_files_in_dir (dir:string) : ML (list file_name) =
  let dirs = Find.expand_include_d dir in
  List.collect (fun d ->
    let files = safe_readdir_for_include d in
    List.collect (fun f ->
      let full_path = Filepath.join_paths d f in
      if not (Filepath.is_directory full_path)
        && List.existsb (fun ext -> Util.ends_with f ext) (all_file_suffixes ())
      then [full_path]
      else []
    ) files
  ) dirs

(** Expand any directories in the command line file list to their contained F* files. *)
let expand_directories (files: list file_name) : ML (list file_name) =
  files |> List.collect (fun f ->
    if Filepath.is_directory f then
      all_fstar_files_in_dir f
    else
      [f]
  )

(* In public interface *)
let collect (all_cmd_line_files: list file_name)
            (get_parsing_data_from_cache:string -> ML (option parsing_data))
    : ML (list file_name
    & deps) //topologically sorted transitive dependences of all_cmd_line_files
    =
  Stats.record "Parser.Dep.collect" fun () ->
  (* Expand any directories to their contained F* files *)
  let all_cmd_line_files = expand_directories all_cmd_line_files in
  let all_cmd_line_files =
    match all_cmd_line_files with
    | [] -> all_files_in_include_paths ()
    | _ -> all_cmd_line_files
  in
  let all_cmd_line_files =
      all_cmd_line_files |> List.map (fun fn ->
        if Some? (FStarC.Parser.Frontend.read_vfs_entry fn) then
          // This allows the IDE to check files that are not saved yet.
          fn
        else match Find.find_file fn with
        | None ->
          raise_error0 Errors.Fatal_ModuleOrFileNotFound
            (Format.fmt1 "File %s could not be found" fn)
        | Some fn -> fn) in
  // The dependency graph; keys are lowercased module names, values = list of
  // lowercased module names this file depends on.
  let dep_graph : dependence_graph = deps_empty () in
  // A map from lowercase module names (e.g. [a.b.c]) to the corresponding
  // filenames (e.g. [/where/to/find/A.B.C.fst]). Consider this map
  // immutable from there on.
  let file_system_map = HashTable.create 41 in
  let valid_namespaces = HashTable.create 41 in
  let graph = mk_deps dep_graph file_system_map valid_namespaces all_cmd_line_files (RBSet.empty ()) [] in
  build_map graph all_cmd_line_files;
  let inlining_ifaces =
    build_dep_graph_for_files all_cmd_line_files all_cmd_line_files graph get_parsing_data_from_cache
  in

  let dep_graph = graph.full_graph in
  debug_print (fun () -> print_graph stdout "stdout" dep_graph file_system_map all_cmd_line_files);

  (* At this point, dep_graph has all the (immediate) dependency graph of all the files. *)
  let cycle_detected (dep_graph:dependence_graph) cycle filename =
      let cycle = List.rev cycle in
      F.print1 "The cycle contains a subset of the modules in:\n  %s \n" (String.concat "\n  `uses` " cycle);

      (* Write the graph to a file for the user to see. *)
      let fn = "dep.graph" in
      with_file_outchannel fn (fun outc -> print_graph outc fn dep_graph file_system_map all_cmd_line_files);

      Format.print_string "\n";
      raise_error0 Errors.Fatal_CyclicDependence [
        text (Format.fmt1 "Recursive dependency on module %s." filename);
        text "A full dependency graph was written to dep.graph.";
      ]
  in
  (* full_cycle_detection finds cycles across interface
     boundaries that can otherwise be exploited to
     build cross-module recursive loops, as in issue #1391
  *)
  let full_cycle_detection all_command_line_files file_system_map =
    let dep_graph = dep_graph_copy dep_graph in

    (*
     * The cycle detection code considers all_command_line_files
     *   as roots to perform full cycle detection. As a result,
     *   all command line files, and their transitive dependences
     *   are considered. However, this misses the cycles through .fst
     *   as in the issue #1391, IF only .fsti is given on the command
     *   line. This is even more a problem in invocations like:
     *   fstar A.fsti --dep full, which dumps the .depend, while not
     *   noticing the cycle.
     *
     * A fix for this issue is to record in mo_files the implementations
     *   of command line interfaces whose implementations are not on the
     *   command line, and consider them also for cycle detection.
     *
     * Right now this is done even in the case of fstar A.fsti
     *   we can consider using mo_files only in the case of
     *   --dep invocations.
     *)
    let mo_files : ref (list string)  = mk_ref [] in


    let rec aux (cycle:list file_name) (filename: string) : ML unit =
        let node =
            match deps_try_find dep_graph filename with
            | Some node -> node
            | None ->
              failwith (Format.fmt1 "Impossible: Failed to find dependencies of %s" filename)
        in
        let direct_deps = node.edges |> List.collect (fun x ->
            match x with
            | UseInterface f
            | PreferInterface f ->
              begin
              match implementation_of_internal file_system_map f with
              | None -> [x]
              | Some fn when fn=filename ->
                //don't add trivial self-loops
                [x]
              | _  ->
                if peek_past_interfaces()
                then 
                    //if a module A uses B
                    //then detect cycles through both B.fsti
                    //and B.fst
                  [x; UseImplementation f]
                else [x]
              end
            | _ -> [x]) in
        match node.color with
        | Gray ->
          cycle_detected dep_graph cycle filename
        | Black ->
            (* If the element has been visited already, then the map contains all its
             * dependencies. Otherwise, the map only contains its direct dependencies. *)
            ()
        | White ->
            (* Unvisited. Compute. *)
            deps_add_dep dep_graph filename ({node with edges=direct_deps; color=Gray});
            List.iter (fun k -> aux (k :: cycle) k)
                      (dependences_of file_system_map
                                      dep_graph
                                      all_command_line_files
                                      filename);
            (* Mutate the graph (to mark the node as visited) *)
            deps_add_dep dep_graph filename ({node with edges=direct_deps; color=Black});

            (*
             * If the file is an interface, and its implementation exists, and the implementation
             *   is not on the command line, add it to mo_files
             *)
            if is_interface filename
            && peek_past_interfaces()
            then Option.iter
                  (fun impl -> if not (List.contains impl all_command_line_files)
                               then mo_files := impl::!mo_files
                               else ())
                  (implementation_of_internal file_system_map (module_key_of_file filename))
            else ()
      in
      List.iter (aux []) all_command_line_files;
      (* Detect cycles via mo_files *)
      List.iter (aux []) !mo_files
  in
  full_cycle_detection all_cmd_line_files file_system_map;

  //only verify those files on the command line
  all_cmd_line_files |>
  List.iter (fun f ->
    let m = lowercase_module_name f in
    Options.add_verify_module m);

  let load_graph =
    if Some? (Options.codegen ()) || Options.ide () then graph.full_graph
    else graph.dep_graph
  in
  let all_files, _ =
    profile
      (fun () ->
         topological_dependences_of
           file_system_map
           load_graph
           inlining_ifaces
           all_cmd_line_files
           (Options.codegen()<>None))
      "FStarC.Parser.Dep.topological_dependences_of"
  in
  if !dbg
  then Format.print1 "Interfaces needing inlining: %s\n" (String.concat ", " inlining_ifaces);
  let d : deps = { graph with all_files = mk_ref (RBSet.from_list all_files);
                              interfaces_with_inlining = inlining_ifaces } in
  all_files, d

(* In public interface *)
(* Every module the graph knows about, lowercased, in dependency order: a
   module comes after everything its implementation and its interface depend
   on.  This is the same walk [print_full] uses to order the .ml files it
   hands to the OCaml compiler, so it is the order the build links in.

   Whole-program extraction needs it to lay its output out (see
   [FStarC.Custard.Split]).  Ordering by the *file* graph is not enough there,
   because a module with an interface is reached through the interface alone
   and its implementation's dependencies never enter the order --
   [FStarC.Errors] would sort before [FStarC.Options] even though
   [FStarC.Errors.fst] uses it.

   [normalize] lets the caller collapse several source modules onto one node,
   which whole-program extraction needs because it emits several F* modules
   into one target module.  Collapsing can of course introduce a cycle where
   the source had none; the walk then breaks it at whichever end it reached
   first, as it must. *)
let topological_order (deps:deps) (normalize : module_name -> ML module_name)
  : ML (list module_name) =
  let norm (m:module_name) : ML module_name = normalize m in
  (* One node per normalized name, carrying the union of the edges of every
     file that maps to it -- implementation and interface alike. *)
  let edges : HashTable.t string (list module_name) = HashTable.create 41 in
  let add (m:module_name) (ds:list module_name) : ML unit =
    let prev = Option.dflt [] (HashTable.try_find edges m) in
    HashTable.add edges m (ds @ prev) in
  let _ =
    deps_keys deps.full_graph |> List.iter (fun f ->
      match maybe_module_name_of_file f with
      | None -> ()
      | Some m ->
        let ds =
          match deps_try_find deps.full_graph f with
          | None -> []
          | Some ({edges=es}) -> es |> List.map (fun d -> norm (fst (split_target (module_name_of_dep d)))) in
        add (norm m) ds) in
  let order : ref (list module_name) = mk_ref [] in
  let visited = HashTable.create #string 41 in
  let rec visit (m:module_name) : ML unit =
    if Some? (HashTable.try_find visited m) then () else begin
      HashTable.add visited m true;
      Option.dflt [] (HashTable.try_find edges m) |> List.iter visit;
      order := m :: !order
    end in
  (* Command-line roots first, so that whatever they reach ranks before
     anything reached only from elsewhere.  Ties have to be broken somehow --
     two modules with no dependency between them can go in either order -- and
     "what the program being built needs, first" is the tie-break that matches
     the build: [fstar.exe]'s own modules come before the library modules it
     merely loads. *)
  deps.cmd_line_files |> List.iter (fun f ->
    match maybe_module_name_of_file f with
    | None -> ()
    | Some m -> visit (norm m));
  HashTable.keys edges |> List.iter visit;
  List.rev !order

(* Custard can ask about a plugin outside the initial graph. *)
let ensure_file deps filename =
  if None? (deps_try_find deps.full_graph filename) then
    ignore (build_dep_graph_for_files [filename] deps.cmd_line_files deps (fun _ -> None))

let parsing_data_of_modul deps filename modul_opt =
  (match modul_opt with
   | None -> ()
   | Some m ->
     HashTable.add deps.parse_results filename (collect_module_or_decls filename (Inl m));
     let Deps full = deps.full_graph in
     HashTable.remove full filename);
  ensure_file deps filename;
  let pd = Option.must (HashTable.try_find deps.parse_results filename) in
  pd, dependences_of deps.file_system_map deps.dep_graph deps.cmd_line_files filename

let deps_of deps f =
  match HashTable.try_find deps.file_deps f with
  | Some files -> files
  | None ->
    ensure_file deps f;
    let files = dependences_of deps.file_system_map deps.dep_graph deps.cmd_line_files f in
    HashTable.add deps.file_deps f files;
    files

let full_deps_of deps filename =
  ensure_file deps filename;
  dependences_of deps.file_system_map deps.full_graph deps.cmd_line_files filename

let deps_of_modul deps (m:module_name) : ML (list module_name) =
  let aux (fopt:option string) =
    fopt |> Option.map (fun f -> f |> deps_of deps |> List.map module_name_of_file)
         |> Option.dflt []
  in
  m |> String.lowercase
    |> HashTable.try_find deps.file_system_map
    |> Option.map (fun (intf_opt, impl_opt) ->
                      remove_dups_fast (aux intf_opt @ aux impl_opt))
    |> Option.dflt []

(* In public interface *)
let parsing_data_of deps fn =
  match HashTable.try_find deps.parse_results fn with
  | None -> 
    failwith (Format.fmt1 "Parsing data not found for %s" fn)
  | Some pd -> pd

let populate_parsing_data fn ast_modul deps =
  match HashTable.try_find deps.parse_results fn with
  | None -> 
    let pd = collect_module_or_decls fn (Inl ast_modul) in
    HashTable.add deps.parse_results fn pd
  | Some _ -> ()

let print_digest (dig:list (string & string)) : ML string = show dig
    // dig
    // |> List.map (fun (m, d) -> Format.fmt2 "%s:%s" m (BU.base64_encode d))
    // |> String.concat "\n"

(** Print the dependencies as returned by [collect] in a Makefile-compatible
    format.

    Deprecated: this will print the dependences among the source files
  *)
let print_make (outc : out_channel) deps : ML unit =
    let file_system_map = deps.file_system_map in
    let all_cmd_line_files = deps.cmd_line_files in
    let keys = deps_keys deps.dep_graph in
    keys |> List.iter
        (fun f ->
          let dep_node = deps_try_find deps.dep_graph f |> Option.must in
          let files = source_deps deps f @ List.map (file_of_dep file_system_map all_cmd_line_files) dep_node.edges in
          let escape s = replace_chars s ' ' "\\ " in
          BU.fprint outc "%s: %s\n\n" [escape f; String.concat " " (List.map escape (remove_dups_fast files))])

(* In public interface *)
let print_raw (outc : out_channel) (deps:deps) =
    let (Deps deps) = deps.dep_graph in
      HashTable.fold deps (fun k dep_node out ->
        Format.fmt2 "%s -> [\n\t%s\n] " k (List.map dep_to_string dep_node.edges |> String.concat ";\n\t") :: out) []
      |> String.concat ";;\n"
      |> (fun s -> BU.fprint outc "%s\n" [s])

let checked_inputs (deps:deps) (filename:file_name) =
  let edges fn = (Option.must (deps_try_find deps.dep_graph fn)).edges in
  let direct = edges filename in
  let files ds = List.map (file_of_dep deps.file_system_map deps.cmd_line_files) ds in
  match List.tryFind UseInterface? direct with
  | Some (UseInterface key) ->
    let iface = Option.must (interface_of deps key) in
    let extra = edges iface |> List.filter (fun d ->
      not (BU.for_some (dep_subsumed_by d) direct)) in
    iface :: (remove_dups_fast (files (direct @ extra)) |> List.filter (fun f -> f <> iface))
  | _ -> remove_dups_fast (files direct)

(* Reinstalling a library rewrites fstar.include even when its search path
   stays the same. Compare the contents on each Make run. The file function
   needs GNU Make 4.2 and can truncate paths with spaces on Windows. *)
let print_include_checks (pr:string -> ML unit) (files:list string) : ML string =
  if Nil? files then "1" else begin
    let use_sed =
      if List.existsb (fun f -> BU.contains f " ") files then "1"
      else "$(filter 4.0 4.0.% 4.1 4.1.%,$(MAKE_VERSION))"
    in
    let shell_read prefix =
      "$(or $(shell f='$(subst ','\"'\"',$(_fstar_path))'; if test -s \"$$f\"; then { " ^
      prefix ^ "sed 's/\r$$//; s/|/||/g; s/^/|/; s/$$/|/'; } < \"$$f\"; " ^
      "else echo '||'; fi),$(error Cannot read $(_fstar_path))) ||"
    in
    pr "_fstar_includes_ok := 1\n";
    pr ("ifneq (," ^ use_sed ^ ")\n");
    pr ("_fstar_read = " ^ shell_read "" ^ "\n");
    pr "else\n";
    pr "define _fstar_nl\n\n\nendef\n";
    pr "_fstar_cr := $(subst x,,x\rx)\n";
    pr "_fstar_read = |$(subst $(_fstar_nl),| |,$(subst |,||,";
    pr "$(subst $(_fstar_cr)$(_fstar_nl),$(_fstar_nl),$(file <$(_fstar_path))$(_fstar_nl))))|\n";
    pr "endif\n";
    (* Make strips one final newline. Frame each line and double literal
       bars so that blank lines remain distinct. [value] keeps comments
       and dollar signs in the file from becoming Make syntax. *)
    files |> List.iter (fun f ->
      let raw = BU.file_get_contents f in
      let normalized = String.concat "\n" (BU.split raw "\r\n") in
      (* Find also accepts a bare CR. Map it before Make or the shell
         can drop a different number of trailing CRs. *)
      let s, read =
        if BU.contains normalized "\r" then
          replace_chars raw '\r' "\n", shell_read "tr '\\r' '\\n' | "
        else normalized, "$(_fstar_read)"
      in
      let lines = if BU.ends_with s "\n" then s else s ^ "\n" in
      let expected = replace_chars (replace_chars lines '|' "||") '\n' "| |" in
      let path = replace_chars f '\\' "/" in
      let path = replace_chars (replace_chars path '$' "$$") '#' "\\#" in
      pr ("_fstar_path := " ^ path ^ "\n");
      pr ("define _fstar_expected\n|" ^ expected ^ "|\nendef\n");
      pr ("ifneq ($(value _fstar_expected)," ^ read ^ ")\n");
      pr "_fstar_includes_ok :=\nendif\n");
    "$(_fstar_includes_ok)"
  end

(** A checked target depends on the checked modules it loads and on the
    sources consulted to resolve re-exports. *)
let print_full (outc : out_channel) (deps:deps) : ML unit =
    let pre_tag = Options.Ext.get "dep_pretag" in
    let sb = FStarC.StringBuffer.create 10000 in
    let pr str = ignore <| FStarC.StringBuffer.add str sb in
    let norm_path s =
      let s = replace_chars (replace_chars s '\\' "/") ' ' "\\ " in
      replace_chars (replace_chars s '$' "$$") '#' "\\#"
    in
    let target_path f = replace_chars (norm_path f) '%' "\\%" in
    let print_entry (target : string) (all_deps : list string) : ML unit =
        (* Print a target with dependencies. *)
        pr target; pr ":";
        all_deps |> List.iter (fun f -> pr " \\\n\t" ; pr (norm_path f));
        pr "\n\n"
    in
    let print_all tag files =
        (* Print a variable defined as a list of files *)
        pr (pre_tag^tag);
        pr "=";
        files |> List.iter (fun f -> pr " \\\n\t"; pr (norm_path f));
        pr "\n\n"
    in
    let keys = deps_keys deps.dep_graph in
    let all_sources = mk_ref [] in
    let bindings = mk_ref [] in
    let installed = mk_ref [] in
    let locations = HashTable.create 40 in
    (* A replacement can still resolve to the original module's checked file. *)
    let overrides f = HashTable.mem deps.source_overrides f in
    let rec location file : ML (string & bool) =
      match HashTable.try_find locations file with
      | Some entry -> entry
      | None ->
        let path, local = cache_file_location file in
        let entry =
          if Options.should_be_already_cached (module_name_of_file file) then path, false
          else if local then path, true
          else if Some? (Find.get_cache_dir ()) &&
                  (List.mem file deps.cmd_line_files ||
                   overrides file || List.existsML overrides (source_deps deps file) ||
                   List.existsML (fun f -> snd (location f)) (checked_inputs deps file))
          then Find.prepend_cache_dir path, true
          else path, false
        in
        HashTable.add locations file entry;
        entry
    in
    let checked file = fst (location file) in
    let all_checked_files =
        keys |>
        List.fold_left
        (fun all_checked_files file_name ->
          let process_one_key () =
            if Options.should_be_already_cached (module_name_of_file file_name)
            then all_checked_files
            else
              let inputs = checked_inputs deps file_name in
              let files = List.map checked inputs in
              let target, local = location file_name in
              let sources = source_deps deps file_name in
              all_sources := file_name :: sources @ inputs @ !all_sources;
              if local then begin
                let prereqs = file_name :: sources @ files in
                print_entry (target_path target) prereqs;
                let digest = BU.digest_of_string (String.concat "\n" (target :: prereqs)) in
                bindings := (target, digest) :: !bindings
              end else installed := target :: !installed;
              (target, local) :: all_checked_files
          in
        profile process_one_key "FStarC.Parser.Dep.process_one_key")
        []
    in
    let all_fst_files =
      keys |> List.filter is_implementation
           |> Util.sort_with String.compare
    in
    let all_fsti_files =
      keys |> List.filter is_interface
           |> Util.sort_with String.compare
    in
    all_fsti_files
    |> List.iter
      (fun fsti ->
         let mn = module_key_of_file fsti in
         let range_of_file fsti =
           let r = Range.set_file_of_range Range.dummyRange (Find.source_file_name fsti) in
           Range.set_use_range r (Range.def_range r)
         in
         (* An interface may be implemented only by files of other tags. *)
         let has_target_implementation () =
           variants_of (lowercase_module_name fsti) |> List.existsb (fun v -> Some? v.v_impl)
         in
         if not (has_implementation deps.file_system_map mn)
            && not (has_target_implementation ()) then
           log_issue (range_of_file fsti) Warning_WarnOnUse
             (Format.fmt1 "Interface %s is admitted without an implementation" (module_name_of_file fsti)));
    print_all "ALL_FST_FILES" all_fst_files;
    print_all "ALL_FSTI_FILES" all_fsti_files;
    print_all "ALL_CHECKED_FILES" (List.map fst all_checked_files);

    (* Make chooses the backend after --dep. A variant selected by an
       extension of the root target is also selected by the root target
       joined with that variant's tag. Visit only tags present on disk. *)
    if Options.Ext.enabled "dep_extract" then begin
      let target = Options.codegen_target () in
      deps.cmd_line_files |> List.filter is_implementation |> List.iter (fun root ->
        let tgt = Target.join target (target_of_file root) in
        let seen = HashTable.create 16 in
        let rec visit f : ML unit =
          if not (HashTable.mem seen f) &&
             not (Options.should_be_already_cached (module_name_of_file f)) then begin
            HashTable.add seen f ();
            List.iter visit (full_deps_of deps f);
            if is_interface f then begin
              let vs = variants_of (lowercase_module_name f) in
              vs |> List.iter (fun v ->
                if None? tgt then Option.iter visit v.v_impl
                else if Some? v.v_impl && Target.compatible tgt v.v_tag then
                  match select_variant vs KImpl (Target.join tgt v.v_tag) with
                  | Inr (Some {v_impl = Some impl}) -> visit impl
                  | _ -> ())
            end
          end
        in
        visit root;
        HashTable.remove seen root;
        print_all ("EXTRACT_INPUTS_" ^ module_stem_of_file root)
                  (HashTable.keys seen |> List.map checked |> List.sortWith String.compare))
    end;

    let sources = remove_dups_fast !all_sources in
    (* A client's search path can change independently of an installed
       library. Rebuilding shared checked files here can invalidate the
       dependency hashes of other clients during a parallel build. *)
    let local_files = List.filter_map (fun (f, local) -> if local then Some f else None) all_checked_files in
    let targets =
      if List.length local_files = List.length all_checked_files
      then "$(subst %,\\%,$(" ^ pre_tag ^ "ALL_CHECKED_FILES))"
      else String.concat " " (List.map target_path local_files)
    in
    if Cons? sources then begin
      (* MAKEFILE_LIST leaves spaces unquoted. Identical suffixes can
         name copies of the same manifest. Give each copy the source
         prerequisites. Make only remakes the files it included. *)
      let hashes = String.concat " " (List.map snd !bindings) in
      let id = BU.digest_of_string (show (BU.get_cmd_args ()) ^ hashes) in
      pr ("_fstar_id := " ^ id ^ "\n");
      pr "_fstar_also :=\n";
      pr "_fstar_space := $(subst x,,x x)\n";
      pr "_fstar_escape = $(subst $(_fstar_space),\\ ,$1)\n";
      pr "_fstar_file = $(wildcard $(subst [,[[],$(call _fstar_escape,$1)))\n";
      pr "_fstar_match = $(and $(call _fstar_file,$1),$(shell f='$(subst ','\"'\"',$1)'; if test -f \"$$f\" && grep -Fq '_fstar_id := $(_fstar_id)' < \"$$f\"; then echo 1; fi))\n";
      pr "_fstar_pick = $(if $(call _fstar_match,$1),$(if $(call _fstar_match,$2),$(eval _fstar_also += $$(call _fstar_escape,$$2)))$1,$2)\n";
      pr "_fstar_tail = $(if $(word 2,$1),$(call _fstar_pick,$1,$(call _fstar_tail,$(wordlist 2,$(words $1),$1))),$1)\n";
      pr "_fstar_manifest := $(call _fstar_tail,$(MAKEFILE_LIST))\n";
      pr "_fstar_dep := $(call _fstar_escape,$(_fstar_manifest))\n";
      pr "_fstar_lp := (\n";
      pr "_fstar_rp := )\n";
      pr "_fstar_hash := \\#\n";
      let manifest = "$(subst %,\\%,$(_fstar_dep))" in
      let manifests_as_targets = "$(subst %,\\%,$(_fstar_dep) $(_fstar_also))" in
      let roots = List.unique (Find.module_include_paths_normalized ()) in
      let dirs = List.map (fun (d:Find.module_include_path) -> d.dir) roots in
      let manifests = List.map (fun dir -> Filepath.join_paths dir "fstar.include") dirs |> remove_dups_fast in
      let found, missing = List.partition Filepath.file_exists manifests in
      let make_arg f =
        let f = replace_chars f '\\' "/" in
        let f = replace_chars (replace_chars f '$' "$$") '#' "${_fstar_hash}" in
        replace_chars (replace_chars f '(' "${_fstar_lp}") ')' "${_fstar_rp}"
      in
      let glob f = replace_chars (replace_chars (make_arg f) ' ' "\\ ") '[' "[[]" in
      let wildcard f = "$(wildcard " ^ glob f ^ ")" in
      if Cons? local_files then begin
        (* Search paths can select older sources. Track the search config
           once, and the inputs of each local target independently. *)
        let configs = List.map (fun f -> f ^ "\n" ^ BU.file_get_contents f) found in
        let config = BU.digest_of_string (String.concat "\n\n" configs) in
        let changed = "$(_fstar_dep).inputs" in
        let changed_target = manifest ^ ".inputs" in
        pr "_fstar_read = $(if $(or $(word 2,$1),$(filter 4.0 4.0.% 4.1 4.1.%,$(MAKE_VERSION))),$(shell f='$(subst ','\"'\"',$1)'; if test -f \"$$f\"; then cat \"$$f\"; fi),$(file <$1))\n";
        pr "ifeq (,$(_fstar_also))\n";
        pr "_fstar_base := $(call _fstar_read,$(_fstar_manifest).inputs)\n";
        pr ("ifneq (" ^ config ^ ",$(firstword $(_fstar_base)))\n");
        pr (".PHONY: " ^ changed ^ "\n");
        pr ("_fstar_base := " ^ config ^ " " ^ hashes ^ "\n");
        pr (changed_target ^ ": private _fstar_snapshot := $(_fstar_base)\n");
        pr (changed_target ^ ":\n");
        pr "\t@$(if $(word 2,$@),printf '%s\\n' '$(_fstar_snapshot)' > '$(subst ','\"'\"',$@)',$(file >$@,$(_fstar_snapshot)))\nendif\n";
        pr (manifest ^ ": | " ^ changed ^ "\n");
        pr (targets ^ ": " ^ changed ^ "\n");
        (* If the path is ambiguous, use the local target stamps alone. *)
        pr "else\n_fstar_base :=\nendif\n";
        (* Keep a stamp once a target diverges, even if it returns to its
           first binding. Check each cache directory once on a clean build.
           Delay the path expansion until eval has parsed the rule. *)
        let cache_dirs = List.map Filepath.dirname local_files |> remove_dups_fast in
        let records = List.map (fun d -> glob (Filepath.join_paths d "*.checked.inputs")) cache_dirs in
        pr ("_fstar_records := $(wildcard " ^ String.concat " " records ^ ")\n");
        pr "_fstar_comma := ,\n";
        pr "_fstar_target = $(subst %,\\%,$(call _fstar_escape,$1))\n";
        pr "define _fstar_track\n";
        pr "$$(call _fstar_target,$$1): $$(call _fstar_escape,$$1).inputs\n";
        pr ("ifneq (" ^ config ^ "$2,$$(call _fstar_read,$$1.inputs))\n");
        pr ".PHONY: $$(call _fstar_escape,$$1).inputs\n";
        pr "$$(call _fstar_target,$$1).inputs:\n";
        pr "\t@mkdir -p -- \"$$$$(dirname -- '$$(subst ','\"'\"',$$@)')\"\n";
        pr ("\t@printf '%s\\n' '" ^ config ^ "$2' > '$$(subst ','\"'\"',$$@)'\n");
        pr "endif\n";
        pr "endef\n";
        pr "_fstar_watch = $(if $(or $(if $(findstring $2,$(_fstar_base)),,1),$(and $(_fstar_records),$(call _fstar_file,$1.inputs))),$(eval $(_fstar_track)))\n";
        !bindings |> List.iter (fun (file, digest) ->
          let arg = replace_chars (make_arg file) ',' "${_fstar_comma}" in
          pr ("$(call _fstar_watch," ^ arg ^ "," ^ digest ^ ")\n"))
      end;
      let inputs = found @ !installed @ sources in
      print_entry manifests_as_targets sources;
      List.iter (fun f -> print_entry (target_path f) []) sources;
      let suffixes = all_file_suffixes () in
      let patterns = String.concat " " (List.map (fun ext -> "%" ^ ext) suffixes) in
      (* A new module in an open namespace can shadow a different path.
         Compare directory listings so a name absent from this graph can
         trigger a fresh lookup. Flat include roots do not admit subdirs. *)
      let rec additions dir recursive : ML (list string) =
        let entries = safe_readdir_for_include dir |> List.map Filepath.basename in
        let is_dir name = Filepath.is_directory (Filepath.join_paths dir name) in
        let candidates = List.filter (fun f -> Some? (check_and_strip_suffix f)) entries in
        let safe f =
          let special = [' '; '\t'; '\r'; '\n'; '$'; '%'; ','; '('; ')'; '#'] in
          not (List.existsb (fun c -> List.mem c special) (String.list_of_string f))
        in
        let files, ignored = List.partition (fun f -> safe f && not (is_dir f)) candidates in
        let subdirs =
          if not recursive then [] else
          List.filter (fun name -> can_be_namespace_component name && is_dir name) entries
        in
        let prefix = let p = glob dir in if BU.ends_with p "/" then p else p ^ "/" in
        let matches pat tail = suffixes |> List.map (fun ext -> prefix ^ pat ^ ext ^ tail) in
        let expand pats = "$(wildcard " ^ String.concat " " pats ^ ")" in
        let exclude skip names = "$(filter-out $(subst %,\\%," ^ skip ^ ")," ^ names ^ ")" in
        let now = expand (matches "*" "") in
        let now =
          if Nil? ignored then now else
          let skip = expand (matches "*[[:space:]$$%,()#]*" "" @ matches "*" "/") in
          exclude ("$(patsubst %/,%," ^ skip ^ ")") now
        in
        let now = "$(filter " ^ patterns ^ ",$(notdir " ^ now ^ "))" in
        let now = if not recursive then now else
          let skip = expand [prefix ^ "[a-zA-Z]*[!a-zA-Z0-9_']*/"] in
          let children = exclude skip (expand [prefix ^ "[a-zA-Z]*/"]) in
          now ^ " $(notdir $(patsubst %/,%,$(filter %/," ^ children ^ ")))" in
        let known = String.concat " " (Util.sort_with String.compare (files @ subdirs)) in
        let check = "$(filter-out " ^ known ^ "," ^ now ^ ")" in
        (* Make splits "A.fst old.fst" at the space. The filter for that
           file would also hide a new A.fst. Check the first word separately. *)
        let hidden = ignored |> List.filter_map (fun f ->
          match String.split [' '; '\t'; '\r'; '\n'] f with
          | name :: _ :: _ when Some? (check_and_strip_suffix name) && safe name ->
            let path = Filepath.join_paths dir name in
            if Filepath.file_exists path then None else Some (wildcard path)
          | _ -> None) in
        check :: (hidden @ List.collect (fun name ->
          let path = Filepath.join_paths dir name in
          if List.mem path dirs then [] else additions path true) subdirs)
      in
      let checks = roots |> List.collect (fun (d:Find.module_include_path) ->
        additions d.dir (d.kind = Find.Recursive)) in
      let same = print_include_checks pr found in
      let present = String.concat "," (same :: List.map wildcard inputs) in
      let dirs = "$(wildcard " ^ String.concat " " (List.map (fun f -> glob f ^ "/.") inputs) ^ ")" in
      let added = "$(strip " ^ String.concat " \\\n\t" (dirs :: List.map wildcard missing @ checks) ^ ")" in
      pr ("ifeq (,$(and " ^ present ^ ",$(if " ^ added ^ ",,1)))\n");
      pr (".PHONY: _fstar_rescan_" ^ id ^ "\n");
      pr (manifests_as_targets ^ ": _fstar_rescan_" ^ id ^ "\n");
      pr "endif\n"
    end;

    FStarC.StringBuffer.output_channel outc sb

(** Print the dependencies in dune format: one rule per file, checking it.
    --output_ext names the target (it must end in "checked"); without it the
    target is the file's .checked in the current directory.  Extraction is
    not per-module, so it is not part of these rules: a project adds one
    rule running --codegen on its entry point.
  *)
let print_dune (outc : out_channel) (deps:deps) : ML unit =
    let sb = FStarC.StringBuffer.create 10000 in
    let pr str = ignore <| FStarC.StringBuffer.add str sb in
    
    let output_ext = Options.output_ext () in
    
    (match output_ext with
     | Some ext when not (BU.ends_with ext "checked") ->
       raise_error0 Errors.Fatal_OptionsNotCompatible [
         Errors.Msg.text (Format.fmt1 "--output_ext %s: with --dep dune, the extension must end in \"checked\"." ext);
         Errors.Msg.text "Extraction is not per-module; add a rule running --codegen on the program's entry point."
       ]
     | _ -> ());
    
    (* Replace the F* source suffix (.fst/.fsti) with a new extension *)
    let replace_suffix (f:string) (new_ext:string) : ML string =
        let base = Filepath.basename f in
        match check_and_strip_suffix base with
        | Some stem -> stem ^ "." ^ new_ext
        | None -> base ^ "." ^ new_ext
    in
    
    (* Collect flags to forward into generated rules.
       We take all argv flags except --dep/--already_cached/--output_ext and
       positional file/directory arguments. *)
    let forwarded_flags =
        let args = BU.get_cmd_args () in
        (* Drop the executable name *)
        let args = match args with | _::tl -> tl | [] -> [] in
        let rec collect acc = function
          | [] -> List.rev acc
          (* Skip --dep and its argument *)
          | "--dep"::_::rest -> collect acc rest
          (* Skip --already_cached and its argument *)
          | "--already_cached"::_::rest -> collect acc rest
          (* Skip --output_ext and its argument (both dash and underscore forms) *)
          | "--output_ext"::_::rest -> collect acc rest
          | "--output-ext"::_::rest -> collect acc rest
          (* Keep flags and their arguments *)
          | flag::rest when BU.starts_with flag "-" ->
            begin match rest with
            | arg::rest' when not (BU.starts_with arg "-") && arg <> "" ->
              collect ((" " ^ arg)::(" " ^ flag)::acc) rest'
            | _ ->
              collect ((" " ^ flag)::acc) rest
            end
          (* Skip positional arguments (file/directory paths) *)
          | _::rest -> collect acc rest
        in
        String.concat "" (collect [] args)
    in
    
    let keys = deps_keys deps.dep_graph in
    (* For dune: put checked files in current directory, not next to source *)
    let local_cache_file (f:string) : ML string =
        let base = Filepath.basename f in
        base ^ ".checked"
    in
    
    (* Format a dep: all files become local basename *)
    let format_dep (f:string) : ML string =
        Filepath.basename f
    in
    
    (* Print a rule for default mode: checking into the current directory *)
    let print_mixed_rule (target : string) (source : string) (all_deps : list string) : ML unit =
        pr "(rule\n";
        pr " (targets "; pr target; pr ")\n";
        pr " (deps"; 
        all_deps |> List.iter (fun f -> pr " "; pr (format_dep f));
        pr ")\n";
        pr " (action (run %{env:FSTAR_EXE=fstar.exe}";
        pr forwarded_flags;
        pr " --include . --already_cached \"*,\" -c ";
        pr (Filepath.basename source); pr ")))\n\n"
    in
    
    (* Print a rule for the build phase: source → checked *)
    let print_build_rule (source : string) (all_deps : list string) : ML unit =
        let ext = Option.must output_ext in
        let target = replace_suffix source ext in
        pr "(rule\n";
        pr " (targets "; pr target; pr ")\n";
        pr " (deps";
        all_deps |> List.iter (fun f -> pr " "; pr (format_dep f));
        pr ")\n";
        pr " (action (run %{env:FSTAR_EXE=fstar.exe}";
        pr forwarded_flags;
        pr " --include . --already_cached \"*,\" -c ";
        pr (Filepath.basename source); pr ")))\n\n"
    in
    
    (* Collect all target files *)
    let all_target_files =
        keys |>
        List.fold_left
        (fun all_target_files file_name ->
          let process_one_key () =
            let dep_node = deps_try_find deps.dep_graph file_name |> Option.must in
            let iface_fn, iface_deps =
                if is_interface file_name
                then None, None
                else match interface_of deps (module_key_of_file file_name) with
                     | None ->
                       None, None
                     | Some iface ->
                       Some iface,
                       Some ((Option.must (deps_try_find deps.dep_graph iface)).edges)
            in
            let iface_deps =
                Option.map (List.filter
                             (fun iface_dep ->
                                not (BU.for_some (dep_subsumed_by iface_dep) dep_node.edges)))
                           iface_deps
            in
            let files =
              List.map
                (file_of_dep_aux true deps.file_system_map deps.cmd_line_files)
                dep_node.edges
            in
            let files =
                match iface_deps with
                | None -> files
                | Some iface_deps ->
                  let iface_files =
                      List.map (file_of_dep_aux true deps.file_system_map deps.cmd_line_files) iface_deps
                  in
                  remove_dups_fast (files @ iface_files)
            in
            let files =
              if iface_fn |> Some? then
                let iface_fn = iface_fn |> Option.must in
                files |> List.filter (fun f -> f <> iface_fn)
                      |> (fun files -> (local_cache_file iface_fn)::files)
              else files in

            (* Filter out deps on already-cached modules; fstar resolves them
               at runtime via --already_cached, so dune need not track them. *)
            let files =
              files |> List.filter (fun f ->
                let base = Filepath.basename f in
                (* Strip .checked suffix to recover source name *)
                let src =
                  if BU.ends_with base ".checked" then String.substring base 0 (String.length base - 8)
                  else base
                in
                match check_and_strip_suffix src with
                | Some mname -> not (Options.should_be_already_cached (fst (split_target mname)))
                | None -> true (* keep non-module deps *)
              )
            in

            let target_file =
                match output_ext with
                | Some ext -> replace_suffix file_name ext
                | None -> local_cache_file file_name
            in

            let all_target_files =
                if not (Options.should_be_already_cached (module_name_of_file file_name))
                then begin
                  if Some? output_ext then
                    print_build_rule file_name (file_name :: files)
                  else
                    print_mixed_rule (local_cache_file file_name) file_name (file_name :: files);
                  target_file::all_target_files
                end
                else all_target_files
            in

            all_target_files
          in
          profile process_one_key "FStarC.Parser.Dep.print_dune.process_one_key")
          []
    in
    
    pr "; File lists (for reference)\n";
    pr "; ALL_TARGET_FILES:";
    all_target_files |> List.iter (fun f -> pr " "; pr f);
    pr "\n";

    FStarC.StringBuffer.output_channel outc sb

let do_print (outc : out_channel) (fn : string) deps : ML unit =
  let print_header (comment : string) (kind : string) =
    let ver = BU.trim_string !Options._version in
    BU.fprint outc (comment ^ " This %s was generated by F* %s\n") [kind; ver];
    BU.fprint outc (comment ^ " Executable: %s\n") [show BU.exec_name];
    BU.fprint outc (comment ^ " Hash: %s\n") [BU.trim_string !Options._commit];
    BU.fprint outc (comment ^ " Running in directory %s\n") [show (Filepath.normalize_file_path (BU.getcwd ()))];
    BU.fprint outc (comment ^ " Command line arguments: \"%s\"\n") [show (BU.get_cmd_args ())];
    BU.fprint outc "\n" []
  in
  let pref      () = print_header "#" ".depend" in
  let dune_pref () = print_header ";" "dune file" in
  match Options.dep() with
  | Some "make" ->
      pref ();
      print_make outc deps
  | Some "full" ->
      pref ();
      profile (fun () -> print_full outc deps) "FStarC.Parser.Deps.print_full_deps"
  | Some "dune" ->
      dune_pref ();
      profile (fun () -> print_dune outc { deps with dep_graph = deps.full_graph }) "FStarC.Parser.Deps.print_dune_deps"
  | Some "graph" ->
      print_graph outc fn deps.dep_graph deps.file_system_map deps.cmd_line_files
  | Some "raw" ->
      print_raw outc deps
  | Some _ ->
      raise_error0 Errors.Fatal_UnknownToolForDep "unknown tool for --dep\n"
  | None ->
      assert false

(* Just prints to stdout *)
let do_print_stdout deps =
  do_print BU.stdout "<stdout>" deps

(* Opens the file, prints to it, and closes it. If anything failed, the file
is deleted. *)
let do_print_file deps fn =
  with_file_outchannel fn (fun outc -> do_print outc fn deps)

(* In public interface *)
let print deps =
  match Options.output_deps_to () with
  | Some s -> do_print_file deps s
  (* Special case for --dep graph, by default we write to dep.graph instead of stdout. *)
  | None when Options.dep () = Some "graph" -> do_print_file deps "dep.graph"
  | None -> do_print_stdout deps

let ensure_map deps : ML unit =
  if HashTable.size deps.file_system_map = 0
  then build_map deps deps.cmd_line_files

let selects deps tgt module_name k : ML bool =
  ensure_map deps;
  match select_variant (variants_of (String.lowercase (Ident.string_of_lid module_name))) k tgt with
  | Inr (Some _) -> true
  | _ -> false

(* In public interface *)
let module_has_interface deps tgt module_name = selects deps tgt module_name KIntf

(* In public interface *)
let deps_has_implementation deps tgt module_name = selects deps tgt module_name KImpl

(* In public interface *)
let module_key_for_target deps tgt m =
  ensure_map deps;
  let m = String.lowercase m in
  match key_in_context deps.file_system_map None m tgt with
  | Some k -> k
  | None -> m

let all_files deps = RBSet.elems !deps.all_files
let command_line_files deps = deps.cmd_line_files
