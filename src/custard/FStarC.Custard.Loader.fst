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
module FStarC.Custard.Loader

open FStarC
open FStarC.Effect
open FStarC.List
open FStarC.Errors.Msg
open FStarC.Syntax.Syntax
open FStarC.Class.Show

module Prof = FStarC.Custard.Prof
module Ch    = FStarC.CheckedFiles
module Dep   = FStarC.Parser.Dep
module DsEnv = FStarC.Syntax.DsEnv
module E     = FStarC.Errors
module Ident = FStarC.Ident
module BU    = FStarC.Util
module HashTable = FStarC.HashTable
module Tc    = FStarC.TypeChecker.Tc
module U     = FStarC.Syntax.Util
module TcEnv = FStarC.TypeChecker.Env

(* "Loaded" means *the implementation* is loaded.  Checking only that the name
   is known would be wrong in exactly the case that matters: by the time
   Custard runs, every module the entry point depends on has already been
   loaded through its *interface*, whose [val]s say nothing about how anything
   is computed.  Section 4.2. *)
(* Answering it is a scan of every module loaded so far, and the question is
   asked on the path from a name to its declaration -- [ensure_lid_available],
   which every lookup and every call site goes through.  That is a linear scan
   per name resolution over a list that ends up a thousand long, and it
   dominated the extraction of the compiler (section 12.14).

   So a positive answer is remembered.  Only a positive one: a module is never
   *un*loaded, so "yes" stays true, while "no" is exactly what the caller is
   about to change.  The key carries [want_impl] because a module loaded
   through its interface answers yes to one and no to the other. *)
let loaded_memo : HashTable.t string unit = HashTable.create 100

let loaded (env:TcEnv.env) (m:string) (want_impl:bool) : ML bool =
  let m = String.lowercase m in
  let key = (if want_impl then "!" else "?") ^ m in
  match HashTable.try_find loaded_memo key with
  | Some () -> true
  | None ->
    let b =
      TcEnv.modules env |> List.existsb (fun md ->
        String.lowercase (Ident.string_of_lid md.name) = m
        && not (want_impl && md.is_interface)) in
    if b then HashTable.add loaded_memo key ();
    b

(* Section 4.2: an abstract [val] in an interface tells an extractor nothing,
   so we go for the implementation whenever there is one.  Loading it pulls in
   the interface anyway (see FStarC.CheckedFiles.fst:341), which is what we
   want: what matters is only that lookup_definition sees the bodies.

   The interface is a *fallback*, not just a last resort: a module realized by
   hand in OCaml has a source implementation that nothing ever checks, so its
   cache holds only the interface, and the interface is all Custard needs --
   the definitions are supplied by the realization (section 8.2), and it is the
   [val]s that describe them. *)
let candidate_files (deps:Dep.deps) (m:string) : ML (list string) =
  (* The implementation for the target of the current backend, if any. *)
  let m = Dep.module_key_for_target deps (Options.codegen_target ()) m in
  match Dep.implementation_of deps m, Dep.interface_of deps m with
  | Some i, Some j -> [i; j]
  | Some i, None   -> [i]
  | None,   o      -> (match o with Some j -> [j] | None -> [])

(* A checked file's tc data is only validated against the *digests* of its
   dependences' checked files, and [FStarC.CheckedFiles.hash_dependences] reads
   those digests out of the cache rather than recomputing them (#1668).  The
   dependency scan leaves every checked file in the cache in the [Unknown]
   state, and only [load_module_from_cache] advances one to [Valid]; a
   dependence still [Unknown] when its dependent is loaded is a hard
   [failwith].  Batch mode never hits this because it walks the dependency
   graph in order.  Custard loads modules in *demand* order, which is not a
   topological order of anything, so it has to validate a module's dependences
   itself before asking for the module.  Loading from the cache does not touch
   the type-checking environment, so this stays compatible with section 4.2's
   laziness: it reads checked files, it does not push their declarations. *)
let cache_primed : HashTable.t string unit = HashTable.create 100
let loaded_files : HashTable.t string unit = HashTable.create 100

let record_source (deps:Dep.deps) (fn:string) : ML unit =
  HashTable.add loaded_files fn ();
  Dep.source_deps deps fn |> List.iter (fun f -> HashTable.add loaded_files f ())

(* [load_module_from_cache] reads the whole checked file every time, even one
   that is already [Valid], and an unmarshalled module goes straight to the
   major heap; so skip what is already validated -- its dependences are then
   [Valid] too -- and leave [fn] itself to the caller when it is about to load
   it anyway ([load_self = false]). *)
let rec prime_cache' (load_self:bool) (deps:Dep.deps) (env:TcEnv.env) (fn:string) : ML unit =
  match HashTable.try_find cache_primed fn with
  | Some _ -> ()
  | None when Ch.is_validated_in_cache fn -> HashTable.add cache_primed fn ()
  | None ->
    if load_self then HashTable.add cache_primed fn ();
    (* An implementation's checked file is validated against its interface's
       dependences as well as its own -- [hash_dependences] takes them to be a
       subset of the implementation's, which is true of a dependence *graph*.
       It is not true of the list [Dep.deps_of] hands back for a file the scan
       never reached, which is the module's own text and nothing more, so a
       module the interface mentions and the implementation does not is left
       [Unknown] and the load fails.  [FStarC.Tactics.Types] is the instance
       that found this: its interface says [module PO =
       FStarC.TypeChecker.Primops] and its implementation does not, and a
       plugin reaches it only through a generated registration.  Priming the
       interface first is also the order [load_module_from_cache] uses. *)
    (if Dep.is_implementation fn then
       match Dep.interface_of deps (Dep.module_key_of_file fn) with
       | Some i -> prime_cache deps env i
       | None -> ());
    Dep.deps_of deps fn |> List.iter (prime_cache deps env);
    if load_self then
      match Prof.timed "cachefile" (fun () -> Ch.load_module_from_cache env fn) with
      | Some _ -> record_source deps fn
      | None -> ()

and prime_cache deps env fn : ML unit = prime_cache' true deps env fn

(* Modules whose implementation is in the dependency graph but has no usable
   checked file, so the interface is the best we will ever get.  Without this,
   [module_is_loaded] would keep demanding an implementation that cannot be
   loaded and [ensure_loaded] would register the interface again on every
   request -- an Error 47 the second time around. *)
let iface_only : HashTable.t string unit = HashTable.create 10

(* Whether [m] has an implementation for the current target.  [module_is_loaded]
   asks this for every name extraction resolves, and the dependency graph and
   target are fixed for the run, so the answer is cached per module. *)
let has_impl_memo : HashTable.t string bool = HashTable.create 100

let has_impl (deps:Dep.deps) (m':string) : ML bool =
  match HashTable.try_find has_impl_memo m' with
  | Some b -> b
  | None ->
    let b = Some? (Dep.implementation_of deps (Dep.module_key_for_target deps (Options.codegen_target ()) m')) in
    HashTable.add has_impl_memo m' b;
    b

let module_is_loaded (deps:Dep.deps) (env:TcEnv.env) (m:string) : ML bool =
  let m' = String.lowercase m in
  let want_impl =
    has_impl deps m'
    && None? (HashTable.try_find iface_only m') in
  loaded env m want_impl

(* The search [Dep.cache_file_name] makes, without its failure. *)
let impl_is_checked (deps:Dep.deps) (m:string) : ML bool =
  match Dep.implementation_of deps (Dep.module_key_for_target deps (Options.codegen_target ()) m) with
  | None -> false
  | Some fn -> Some? (Find.find_file (Filepath.basename fn ^ ".checked"))

(* Modules whose loading is in progress, to break the recursion below. *)
let loading : HashTable.t string unit = HashTable.create 100

let rec ensure_loaded (deps:Dep.deps) (env:TcEnv.env) (m:string) : ML TcEnv.env =
  if module_is_loaded deps env m then env
  else if Some? (HashTable.try_find loading (String.lowercase m)) then env
  else
    let rec first_usable (fns:list string) : ML (string & Ch.tc_result) =
      match fns with
      | [] ->
        E.raise_error0 E.Error_CustardEntryNotFound [
          text ("Custard needs module " ^ m ^ ", but no usable checked file for \
                it is in the dependency graph.");
          text "Verify the module first, or pass --already_cached appropriately."
        ]
      | fn :: fns ->
        prime_cache' false deps env fn;
        match Prof.timed "cachefile" (fun () -> Ch.load_module_from_cache env fn) with
        | None -> first_usable fns
        | Some tcr -> (fn, tcr)
    in
    let fn, tcr = first_usable (candidate_files deps m) in
    record_source deps fn;
    (* Desugaring [m]'s declarations resolves the names they mention, so every
       module [m] depends on has to be in the desugaring environment first --
       [FStarC.TypeChecker.NBETerm]'s [val]s say [ML], which lives in
       [FStarC.Effect].  Batch mode gets this for free by walking the
       dependency graph in order, and so does a whole-program Custard run whose
       entry point transitively depends on everything.  A run whose entry point
       does not -- a plugin, whose compiler-side references are reached through
       a linked unit (section 12) rather than through its own imports -- does
       not, and the failure is an Error 133 in a module nobody named.
       [prime_cache] validates checked files without registering them.
       An initializer may come through the interface alone. Visit its
       imports in place without loading the same module twice. *)
    HashTable.add loading (String.lowercase m) ();
    let load_import env file = ensure_loaded deps env (Dep.module_name_of_file file) in
    let env =
      Dep.full_deps_of deps fn |> List.fold_left (fun env dfn ->
        if Dep.is_interface dfn && Dep.lowercase_module_name dfn = String.lowercase m
        then Dep.full_deps_of deps dfn |> List.fold_left load_import env
        else load_import env dfn) env in
    HashTable.remove loading (String.lowercase m);
    (* We asked for an implementation and got an interface: the implementation
       is realized by hand and nothing ever checked it (section 8.2).  Record
       that, so later requests for this module stop asking.  If the driver had
       already loaded that interface -- which it has, for every module the
       entry point depends on -- there is nothing left to do, and pushing its
       sigelts a second time would be an Error 47. *)
    if not (Dep.is_implementation fn) then
      HashTable.add iface_only (String.lowercase m) ();
    if not (Dep.is_implementation fn) && loaded env m false then env
    else begin
        (* If the driver already registered this module's *interface*, its
           names are in the desugaring environment; adding them again is an
           Error 47 (duplicate top-level name).  Custard resolves everything
           through lids anyway, so the desugaring environment only needs to be
           extended for a module it has never seen -- and that question has to
           be asked of the desugaring environment itself, because a module can
           be registered there without appearing among [TcEnv.modules]. *)
        let dsenv =
          if DsEnv.open_modules env.dsenv |> List.existsb (fun (l, _) ->
               String.lowercase (Ident.string_of_lid l) = String.lowercase m)
          then env.dsenv
          else
            let _, dsenv =
              FStarC.ToSyntax.ToSyntax.add_modul_to_env
                tcr.checked_module
                tcr.mii
                env.dsenv
            in
            dsenv
        in
        let env = Tc.load_checked_module { env with dsenv } tcr.checked_module in
        (* [Tc.load_checked_module] deliberately skips every sigelt of an
           implementation whose name already came from that module's
           *interface* -- which is exactly the [val]s Custard is here to
           replace by their definitions (section 4.2).  So push the
           implementation's declarations again, this time forcing them over
           whatever the interface contributed.  As in [Tc], each name is
           looked up right away to populate the environment's cache. *)
        if tcr.checked_module.is_interface then env
        else
          tcr.checked_module.declarations |> List.fold_left (fun env se ->
            let env = TcEnv.push_sigelt_force env se in
            U.lids_of_sigelt se |> List.iter (fun l ->
              ignore (TcEnv.lookup_sigelt env l));
            env) env
    end

(* Sorted, so that the .cui does not depend on the hash table's order, which
   differs between a compiler built with OCaml and one built with Cherry. *)
let loaded_digests () : ML (list (string & string)) =
  HashTable.keys loaded_files
  |> List.sortWith String.compare
  |> List.map (fun fn -> (fn, BU.digest_of_file fn))
