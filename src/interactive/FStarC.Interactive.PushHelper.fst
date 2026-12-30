(*
   Copyright 2019 Microsoft Research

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

(* FStarC.Interactive.Ide needs to push various *
 * text fragments and update state; this file collects helpers for them *)

module FStarC.Interactive.PushHelper

open FStarC
open FStarC.Effect
open FStarC.Class.Show
open FStarC.List
open FStarC.Ident
open FStarC.Errors
open FStarC.Universal
open FStarC.Parser.Frontend
open FStarC.TypeChecker.Env
open FStarC.Interactive.JsonHelper
open FStarC.Interactive.Ide.Types

module U = FStarC.Util
module SS = FStarC.Syntax.Syntax
module DsEnv = FStarC.Syntax.DsEnv
module TcEnv = FStarC.TypeChecker.Env
module CTable = FStarC.Interactive.CompletionTable

let repl_stack : ref repl_stack_t = mk_ref []

let set_check_kind env check_kind : ML env_t =
  { env with admit = (check_kind = LaxCheck || Options.admit_smt_queries());
             dsenv = DsEnv.set_syntax_only env.dsenv (check_kind = SyntaxCheck)}

(** Build a list of dependency loading tasks from a list of dependencies **)
let repl_ld_tasks_of_deps (deps: list string) (final_tasks: list repl_task) : ML (list repl_task) =
  let wrap (fname:string) : ML timed_fname = { tf_fname = fname; tf_modtime = Time.get_time_of_day () } in
  let rec aux (deps:list string) (final_tasks:list repl_task)
    : ML (list repl_task) =
    match deps with
    | intf_or_impl :: deps' ->
      LDSingle (wrap intf_or_impl) :: aux deps' final_tasks
    | [] -> final_tasks in
  aux deps final_tasks

(** Compute dependencies of `filename` and steps needed to load them.

The dependencies are a list of file name.  The steps are a list of
``repl_task`` elements, to be executed by ``run_repl_task``. **)
let deps_and_repl_ld_tasks_of_our_file filename
    : ML (list string
        & list repl_task
        & FStarC.Parser.Dep.deps) =
  let get_mod_name fname =
    Parser.Dep.lowercase_module_name fname in
  let our_mod_name =
    get_mod_name filename in
  let has_our_mod_name f =
    (get_mod_name f = our_mod_name) in

  let parse_data_cache = FStarC.CheckedFiles.load_parsing_data_from_cache in
  let deps, dep_graph = FStarC.Dependencies.find_deps_if_needed [filename] parse_data_cache in
  let same_name, real_deps =
    List.partition has_our_mod_name deps in

  let intf_tasks =
    match same_name with
    | [intf; impl] ->
      if not (Parser.Dep.is_interface intf) then
         raise_error0 Errors.Fatal_MissingInterface (Format.fmt1 "Expecting an interface, got %s" intf);
      if not (Parser.Dep.is_implementation impl) then
         raise_error0 Errors.Fatal_MissingImplementation
           (Format.fmt1 "Expecting an implementation, got %s" impl);
      [LDInterfaceOfCurrentFile ({ tf_fname = intf; tf_modtime = Time.get_time_of_day () }) ]
    | [impl] ->
      []
    | _ ->
      let mods_str = String.concat " " same_name in
      let message = "Too many or too few files matching %s: %s" in
      raise_error0 Errors.Fatal_TooManyOrTooFewFileMatch (Format.fmt message [our_mod_name; mods_str]);
      [] in

  let tasks =
    repl_ld_tasks_of_deps real_deps intf_tasks in
  real_deps, tasks, dep_graph

(** Checkpoint the current (typechecking and desugaring) environment **)
let snapshot_env env msg : ML (repl_depth_t & env_t) =
  let ctx_depth, env = TypeChecker.Tc.snapshot_context env msg in
  let opt_depth, () = Options.snapshot () in
  (ctx_depth, opt_depth), env

let push_repl msg push_kind_opt task st : ML repl_state =
  let depth, env = snapshot_env st.repl_env msg in
  //clear buffered queries when pushing, otherwise this can cause an infinite loop
  //of reprocessing queries when popping
  repl_stack := (depth, (task, { st with repl_buffered_input_queries=[] })) :: !repl_stack;
  match push_kind_opt with
  | None -> st
  | Some push_kind ->
    { st with repl_env = set_check_kind env push_kind } // repl_env is the only mutable part of st

(* Record the issues that were raised by the last push *)
let adjust_topmost_push_frag (f:repl_task -> repl_task) : ML unit =
  match !repl_stack with
  | (depth, (PushFragment x, st))::rest -> (
    let pf = f (PushFragment x) in
    repl_stack := (depth, (pf, st)) :: rest
  )
  | _ -> ()


let add_issues_to_push_fragment (issues: list json) : ML unit =
  let adjust (t:repl_task) : repl_task =
    match t with
    | PushFragment(frag, push_kind, i, deps) ->
      PushFragment(frag, push_kind, issues @ i, deps)
    | x -> x
  in
  adjust_topmost_push_frag adjust

(* Record dependences that were loaded on the fly to the last push *)
let add_filenames_to_push_fragment (deps: list string) : ML unit =
  let adjust (t:repl_task) : repl_task =
    match t with
    | PushFragment(frag, push_kind, i, deps') ->
      PushFragment(frag, push_kind, i, deps@deps')
    | x -> x
  in
  adjust_topmost_push_frag adjust

(** Revert to a previous checkpoint.

Usage note: A proper push/pop pair looks like this:

  let noop =
    let env', depth = snapshot_env env in
    // [Do stuff with env']
    let env'' = rollback_env env'.solver depth in
    env''

In most cases, the invariant should hold that ``env'' === env`` (look for
assertions of the form ``physical_equality _ _`` in the sources).

You may be wondering why we need ``snapshot`` and ``rollback``.  Aren't ``push``
and ``pop`` sufficient?  They are not.  The issue is that the typechecker's code
can encounter (fatal) errors at essentially any point, and was not written to
clean up after itself in these cases.  Fatal errors are handled by raising an
exception, skipping all code that would ``pop`` previously pushed state.

That's why we need ``rollback``: all that rollback does is call ``pop``
sufficiently many times to get back into the state we were before the
corresponding ``pop``. **)
let rollback_env solver msg depth : ML env_t =
  let (ctx_depth, opt_depth) = depth in
  let env = TypeChecker.Tc.rollback_context solver msg (Some ctx_depth) in
  Options.rollback (Some opt_depth);
  env

let should_reset (task:repl_task) =
  match task with
  | PushFragment (_, _, _, deps) -> Cons? deps
  | _ -> false

let pop_repl msg st : ML repl_state =
  match !repl_stack with
  | [] -> failwith "(pop_repl) Too many pops"
  | (depth, (p, st')) :: stack_tl ->
    // Format.print1 "(pop_repl) popping %s\n" (string_of_repl_task p);
    let env = rollback_env st.repl_env.solver msg depth in
    repl_stack := stack_tl;
    // Because of the way ``snapshot`` is implemented, the `st'` and `env`
    // that we rollback to should be consistent:
    FStarC.Common.runtime_assert
      (U.physical_equality env st'.repl_env)
      "Inconsistent stack state";
    //if we popped past some dependences that were loaded on the fly
    //reset the solver to clear those deps from its state too
    if should_reset p then st'.repl_env.solver.refresh None;
    { st' with repl_buffered_input_queries=st.repl_buffered_input_queries }


(** Load the file or files described by `task` **)
let run_repl_task (repl_fname:string) (curmod: optmod_t) (env: env_t) (task: repl_task) lds : ML (optmod_t & env_t & lang_decls_t) =
  match task with
  | LDSingle intf_or_impl ->
    curmod, load_file env intf_or_impl.tf_fname, []
  | LDInterfaceOfCurrentFile intf ->
    (* The interface of the file being edited is loaded like any other
       dependency; [Tc.tc_partial_modul] then uses its checked sigelts as the
       implementation's to-do list. *)
    curmod, load_interface_of_current_file env intf.tf_fname, []
  | PushFragment (frag, _, _, filenames_to_load) ->
    let frag  =
      match frag with
      | Inl frag -> Inl (frag, lds)
      | Inr decl -> Inr decl
    in
    let is_interface = FStarC.Parser.Dep.is_interface repl_fname in
    let o, e, langs, filenames = 
      if FStarC.Parser.Dep.fly_deps_enabled()
      then
        // copy_deps shares the file map across pops. On a new header, resolve
        // dependencies from the same include scan as module completion.
        let env =
          if None? curmod then TcEnv.set_dep_graph env (Parser.Dep.empty_deps [repl_fname])
          else env in
        load_fly_deps_and_tc_one_fragment repl_fname is_interface curmod env frag
      else let o, e, langs = tc_one_fragment is_interface curmod env frag in
           o, e, langs, []
    in
    add_filenames_to_push_fragment filenames;
    o, e, langs
  | Noop ->
    curmod, env, []

(*******************************************)
(* Name tracking: required for completions *)
(*******************************************)

let query_of_ids (ids: list ident) : ML CTable.query =
  List.map string_of_id ids

let query_of_lid (lid: lident) : ML CTable.query =
  query_of_ids (ns_of_lid lid @ [ident_of_lid lid])

let update_names_from_event cur_mod_str table evt : ML CTable.table =
  let is_cur_mod lid = (string_of_lid lid) = cur_mod_str in
  match evt with
  | NTAlias (host, id, included) ->
    if is_cur_mod host then
      CTable.register_alias
        table (string_of_id id) [] (query_of_lid included)
    else
      table
  | NTOpen (host, (included, kind, _)) ->
    if is_cur_mod host then
      CTable.register_open
        table (kind = FStarC.Syntax.Syntax.Open_module) [] (query_of_lid included)
    else
      table
  | NTInclude (host, included) ->
    CTable.register_include
      table (if is_cur_mod host then [] else query_of_lid host) (query_of_lid included)
  | NTBinding binding ->
    let lids =
      match binding with
      | Inl (SS.Binding_lid (lid, _)) -> [lid]
      | Inr (lids, _) -> lids
      | _ -> [] in
    List.fold_left
      (fun tbl lid ->
         let ns_query = if nsstr lid = cur_mod_str then []
                        else query_of_ids (ns_of_lid lid) in
         CTable.insert
           tbl ns_query (string_of_id (ident_of_lid lid)) lid)
      table lids

let commit_name_tracking' cur_mod names name_events : ML CTable.table =
  let cur_mod_str = match cur_mod with
                    | None -> "" | Some md -> string_of_lid (SS.mod_name md) in
  let updater = update_names_from_event cur_mod_str in
  List.fold_left updater names name_events

let fresh_name_tracking_hooks () : ML (ref (list name_tracking_event) & DsEnv.dsenv_hooks & TcEnv.tcenv_hooks) =
  let events = mk_ref [] in
  let push_event evt = events := evt :: !events in
  events,
  DsEnv.mk_dsenv_hooks
      (fun dsenv op -> push_event (NTOpen (DsEnv.current_module dsenv, op)))
      (fun dsenv ns -> push_event (NTInclude (DsEnv.current_module dsenv, ns)))
      (fun dsenv x l -> push_event (NTAlias (DsEnv.current_module dsenv, x, l))),
  { TcEnv.tc_push_in_gamma_hook =
      (fun _ s -> push_event (NTBinding s)) }

let track_name_changes (env: env_t)
    : ML (env_t & (env_t -> ML (env_t & list name_tracking_event))) =
  let set_hooks dshooks tchooks env =
    let (), tcenv' = with_dsenv_of_tcenv env (fun dsenv -> (), DsEnv.set_ds_hooks dsenv dshooks) in
    TcEnv.set_tc_hooks tcenv' tchooks in

  let old_dshooks, old_tchooks = DsEnv.ds_hooks env.dsenv, TcEnv.tc_hooks env in
  let events, new_dshooks, new_tchooks = fresh_name_tracking_hooks () in

  set_hooks new_dshooks new_tchooks env,
  (fun env -> set_hooks old_dshooks old_tchooks env,
           List.rev !events)

// Little helper
let tf_of_fname fname : ML timed_fname =
  { tf_fname = fname;
    tf_modtime = Parser.Frontend.get_file_last_modification_time fname }

// Little helper: update timestamps in argument task to last modification times.
let update_task_timestamps (task:repl_task) : ML repl_task =
  match task with
  | LDSingle intf_or_impl ->
    LDSingle (tf_of_fname intf_or_impl.tf_fname)
  | LDInterfaceOfCurrentFile intf ->
    LDInterfaceOfCurrentFile (tf_of_fname intf.tf_fname)
  | other -> other

let module_query modname =
  let capitalize str = if str = "" then str
                       else let first = String.substring str 0 1 in
                       String.uppercase first ^ String.substring str 1 (String.length str - 1) in
  Util.split (capitalize modname) "."

let add_module_completions this_fname deps table : ML CTable.table =
  let open FStarC.PSMap in
  let mods =
    FStarC.Parser.Dep.build_inclusion_candidates_list () in
  let loaded_mods_set =
    List.fold_left
      (fun acc dep -> psmap_add acc (Parser.Dep.lowercase_module_name dep) true)
      (psmap_empty ()) deps
  in
  let loaded modname =
    psmap_find_default loaded_mods_set modname false in
  let this_mod_key =
    Parser.Dep.lowercase_module_name this_fname in
  let this_tgt = Parser.Dep.target_of_file this_fname in
  // A previous scan may have registered a module that is now ambiguous or gone.
  let table = CTable.clear_module_paths table in
  List.fold_left (fun table (modname, mod_path) ->
      // modname is the filename part of mod_path, possibly with a target
      let modname, _ = FStarC.Target.split_target modname in
      let mod_key = String.lowercase modname in
      if Parser.Dep.module_path_for_target this_tgt mod_key <> Some mod_path then
        table // Only register the file selected for this target
      else if this_mod_key = mod_key then
        table // Exclude current module from completion
      else
        let ns_query = module_query modname in
        CTable.register_module_path table (loaded mod_key) mod_path ns_query)
    table (List.rev mods) // List.rev to process files in order or *increasing* precedence

let mark_module_loaded table filename =
  let query = module_query (Parser.Dep.module_name_of_file filename) in
  match CTable.find_module_or_ns table query with
  | Some (CTable.Module m) -> CTable.register_module_path table true m.mod_path query
  | _ -> table

let commit_name_tracking st name_events : ML repl_state =
  let names = commit_name_tracking' st.repl_curmod st.repl_names name_events in
  // With fly_deps there is no up-front load_deps. Index visible modules
  // when the module header is pushed, then update only newly loaded deps.
  let names =
    match !repl_stack with
    | (_, (PushFragment (_, _, _, deps), prev)) :: _
      when Parser.Dep.fly_deps_enabled () && Some? st.repl_curmod ->
      if None? prev.repl_curmod then add_module_completions st.repl_fname deps names
      else List.fold_left mark_module_loaded names deps
    | _ -> names
  in
  { st with repl_names = names }
