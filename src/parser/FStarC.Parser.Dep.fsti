(*
   Copyright 2008-2014 Microsoft Research

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR C  ONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
*)
module FStarC.Parser.Dep

open FStarC
open FStarC.Effect
open FStarC.Ident
open FStarC.Util { out_channel }

val debug_fly_deps () : ML bool
val fly_deps_enabled () : ML bool
val with_fly_deps_disabled (f:unit -> ML 'a) : ML 'a

type open_kind = | Open_module | Open_namespace

type parsing_data_elt =
  | P_begin_module of lident  //begin_module
  | P_open of (*let open*)bool & lident  //record_open
  | P_end_open
  | P_include of lident
  | P_implicit_open_module_or_namespace of (open_kind & lid)  //record_open_module_or_namespace
  | P_dep of bool & lident  //add_dep_on_module, bool=true iff it's a friend dependency
  | P_alias of ident & lident  //record_module_alias
  | P_optional_import of option ident & lident  //an attributed open or abbreviation
  | P_lid of lident  //record_lid
  | P_inline_for_extraction

type module_name = string

val is_interface: string -> ML bool
val is_implementation: string -> ML bool

(*
 * AR: Parsing data for a file (also cached in the checked files)
 *     It is a summary of opens, includes, A.<id>, etc. in a module
 *     Earlier we used to store the dependences in the checked file,
 *       however that is an image of the file system, and so, when the checked
 *       files were used in a slightly different file system, there were strange errors
 *       see e.g. #1657 for a couple of cases
 *     Now we store the following summary and construct the dependences from the current
 *       file system
 *)
val parsing_data : Type0  //cached in the checked files

(* Compilation targets (doc/ref/targets.md): a file [A.B-s2.qemu-c.fst] (or
   [.fsti]) is a file of module [A.B] with tag [s2.qemu-c]; a file without a
   tag is a common file.  A file sees, for each module, the most specific file
   whose tag its own tag implies, and that file must not be replaceable by a
   more specific one in a more specific context.  Module names never include
   the tag; [target_of_file] returns the canonical tag. *)
val maybe_module_name_of_file : string -> ML (option string)
val target_of_file : string -> ML (option string)
val module_name_of_file : string -> ML string
val lowercase_module_name : string -> ML string
(* The key of the file's module in the dependence graph: its lowercase module
   name, followed by [-tag] for a file with a tag.  [interface_of] and
   [implementation_of] take such keys. *)
val module_key_of_file : string -> ML module_name
val str_of_parsing_data (p:parsing_data) : ML string
val friends (p:parsing_data) : ML (list lident)
val empty_parsing_data: parsing_data  //for legacy ide
instance val serializable_parsing_data : FStarC.Serialize.serializable parsing_data

val deps : Type0
val copy_deps (d:deps) : ML deps
val empty_deps (cmd_line_files:list string): ML deps
(* The interface (or implementation if there is no interface) selected for
   a lowercase module name in the current module map. Return None
   for missing or ambiguous modules so completion can skip them. *)
val module_path_for_target : target:option string -> m:module_name -> ML (option string)
val cache_file_name: (string -> ML string)
(* Run [f] with the include directories scanned at most once: within [f],
   [build_inclusion_candidates_list] (and so every module map built) reuses its
   last result while the include paths and current directory are unchanged. Use
   only around code during which the include directories are not expected to
   gain or lose source files. *)
val with_include_scan_snapshot (f:unit -> ML 'a) : ML 'a
val build_inclusion_candidates_list : unit -> ML (list (string & string))
val interface_of : deps -> module_name:string -> ML (option string)  //return value is the file name
val implementation_of : deps -> module_name:string -> ML (option string)  //return value is the file name
val prelude : list (open_kind & lid)
val is_valid_namespace (d:deps) (ns:lident) : ML bool
(* For a qualified use of m.id, the range of m identifies the importing file. *)
val forwarded_module (d:deps) (m:lident) (id:ident) : ML (option lident)
val is_direct_friend (d:deps) (importer:lident) (name:string) : ML bool
(* The only loaded module under ns may have been a re-export. *)
val forwarded_namespace (d:deps) (ns:lident) (loaded:list lident) : ML bool
(* Source files consulted to resolve includes. A change can alter name resolution
   even when the set of checked dependencies stays the same. *)
val source_deps (d:deps) (filename:string) : ML (list string)

// Scan decls for dependences, key feature for fly_deps
// Typically, ds is just a single decl
// scope_parsing_data is a representing of the current desugaring environment's
// gloabal scope, i.e., the modules and namespaces current open, module abbrevs etc., 
// as parsing data, so that ds can be scanned in the appropriate scope.
// The modules befriended by the root implementation file being checked.
// A `friend` declaration must be the *first* dependence on a module, but in
// fly_deps mode the root module's own interface is scanned (and loaded) before
// its implementation, so we have to know about the implementation's friends
// upfront and take them into account in every scan.
val set_root_friends : list lident -> ML unit

val collect_deps_of_decl 
    (deps:deps) (filename:string) (ds:list FStarC.Parser.AST.decl)
    (scope_parsing_data:list parsing_data_elt)
    (get_parsing_data_from_cache:string -> ML (option parsing_data))
: ML (list string) //filenames
val collect: list string -> (string -> ML (option parsing_data)) -> ML (list string & deps)
(** Every module the dependency graph knows about, lowercased, in dependency
    order -- the order the build links in.  [all_files] is a set, so its own
    order is alphabetical and says nothing. *)
val topological_order: deps -> (module_name -> ML module_name) -> ML (list module_name)
val parsing_data_of_modul: deps -> filename:string -> option AST.modul -> ML (parsing_data & list string)
val deps_of : deps -> string -> ML (list string)
(* Extraction also needs the imports that supply only initializers. *)
val full_deps_of : deps -> string -> ML (list string)
val deps_of_modul : deps -> module_name -> ML (list module_name)  // list of modules that this module depends on
val parsing_data_of: deps -> string -> ML parsing_data
val populate_parsing_data: filename:string -> FStarC.Parser.AST.modul -> dep_graph:deps -> ML unit
val print_digest: list (string & string) -> ML string
val print_raw: out_channel -> deps -> ML unit
val print : deps -> ML unit
(* The following take the context (a canonical tag) asking. *)
val module_has_interface: deps -> target:option string -> module_name:Ident.lident -> ML bool
val deps_has_implementation: deps -> target:option string -> module_name:Ident.lident -> ML bool
(* The key of module [m] in context [target]; fails if the selection is
   ambiguous. *)
val module_key_for_target: deps -> target:option string -> m:module_name -> ML module_name
val all_files: deps -> ML (list string)
val command_line_files: deps -> ML (list string)
