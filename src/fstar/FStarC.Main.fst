(*
   Copyright 2008-2016 Nikhil Swamy and Microsoft Research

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
module FStarC.Main
open FStarC
open FStarC.Effect
open FStarC.List
open FStarC.Format
open FStarC.Getopt
open FStarC.Ident
open FStarC.CheckedFiles
open FStarC.Universal
open FStarC.Util
open FStarC.Syntax.Print

open FStarC.Hooks (* KEEP: we need this module for its top-level effect. *)

open FStarC.Class.Show

module E = FStarC.Errors
module UF = FStarC.Syntax.Unionfind

let cleanup () = Util.kill_all ()

let print_stats () =
  if !Stats.ever_enabled then
    print1_error "Stats:\n%s\n" (Stats.print_all ())

(* These modules only mentioned to put them in the dep graph
and hence compile and link them in. They do not export anything,
instead they register primitive steps in the normalizer during
initialization. *)
open FStarC.Reflection.V2.Interpreter {}
(* Same, except that it only defines some types for userspace to refer to. *)
open FStarC.Tactics.Types.Reflection {}
open FStarC.NormSteps {}

(* process_args:  parses command line arguments, setting FStarC.Options *)
(*                returns an error status and list of filenames        *)
let process_args () : ML (parse_cmdline_res & list string) =
  Options.parse_cmd_line ()

(* printing a finished message *)
let finished_message fmods errs : ML unit =
  let print_to : string -> ML unit = if errs > 0 then print_error else print_string in
  if not (Options.silent()) then begin
    fmods |> List.iter (fun (iface, name) ->
                let tag = if iface then "i'face (or impl+i'face)" else "module" in
                if Options.should_print_message (string_of_lid name)
                then print_to (fmt2 "Verified %s: %s\n" tag (Ident.string_of_lid name)));
    if errs > 0
    then if errs = 1
         then print_error "1 error was reported (see above)\n"
         else print1_error "%s errors were reported (see above)\n" (show errs)
    else print1 "%s\n" (colorize_bold "All verification conditions discharged successfully")
  end

(* printing total error count *)
let report_errors fmods =
  FStarC.Errors.report_all () |> ignore;
  let nerrs = FStarC.Errors.get_err_count() in
  if nerrs > 0 then begin
    finished_message fmods nerrs;
    print_stats ();
    cleanup ();
    exit 1
  end

let load_native_tactics () =
    let open FStarC.Errors.Msg in
    let modules_to_load = Options.load() |> List.map Ident.lid_of_str in
    let cmxs_to_load = Options.load_cmxs () |> List.map Ident.lid_of_str in
    let ml_module_name m = String.concat "_" (List.map Ident.string_of_id (Ident.ids_of_lid m)) in
    let ml_file m = ml_module_name m ^ FStarC.Plugins.Base.plugin_source_extension in
    let cmxs_file m =
        let cmxs = ml_module_name m ^ FStarC.Plugins.Base.plugin_extension in
        match Find.find_file_odir cmxs with
        | Some f -> f
        | None ->
          if List.contains m cmxs_to_load  //if this module comes from the cmxs list, fail hard
          then E.raise_error0 E.Fatal_FailToCompileNativeTactic (Format.fmt1 "Could not find %s to load" cmxs)
          else  //else try to find and compile the ml file
            match Find.find_file_odir (ml_file m) with
            | None ->
              E.raise_error0 E.Fatal_FailToCompileNativeTactic [
                text "Failed to compile native tactic.";
                text (fmt1 "Extracted module %s not found." (ml_file m))
              ]
            | Some ml ->
              let dir = Filepath.dirname ml in
              Plugins.compile_modules dir [ml_module_name m];
              begin match Find.find_file_odir cmxs with
                | None ->
                  E.raise_error0 E.Fatal_FailToCompileNativeTactic [
                    text "Failed to compile native tactic.";
                    text (fmt1 "Compilation seemingly succeeded, but compiled object %s not found." cmxs);
                  ]
                | Some f -> f
              end
    in

    let cmxs_files = (modules_to_load@cmxs_to_load) |> List.map cmxs_file in
    Plugins.load_plugins cmxs_files;
    Options.use_native_tactics () |> Option.iter Plugins.load_plugins_dir;
    ()


(* Need to keep names of input files for a second pass when prettyprinting *)
(* This reference is set once in `go` and read in `main` if the print or *)
(* print_in_place options are passed *)
let fstar_files: ref (option (list string)) = mk_ref None

(* This is used to print a backtrace when F* is interrupted by SIGINT *)
let set_error_trap () =
  let h = get_sigint_handler () in
  let h' s =
    let open FStarC.Pprint in
    let open FStarC.Errors.Msg in
    Util.kill_all ();
    Debug.enable (); (* make sure diag is printed *)
    Options.set_option "error_contexts" (Options.Bool true);
    (* ^ Print context. Stack trace will be added since we have trace_error. *)
    Errors.diag Range.dummyRange [
      text "GOT SIGINT! Exiting";
    ];
    print_stats ();
    exit 1
  in
  set_sigint_handler (sigint_handler_f h')

let print_help_for (o : string) : ML unit =
  match Options.help_for_option o with
  | None ->
    Format.print_string "Use `--help` to see all available options.\n";
    ()
  | Some doc ->
    print_error (Errors.Msg.renderdoc doc)
  
let ( ||| ) x y =
  match x with
  | None -> y
  | _ -> x

(* The modules that [fn] befriends. A friend dependence must be the first
   dependence on a module, so the fly-deps scanner must know about them before
   it loads anything else, in particular before the interface of [fn]'s own
   module, which may itself depend on them. *)
let friends_of_implementation (fn:string) : ML (list Ident.lident) =
  let ast, _ = FStarC.Parser.Driver.parse_file fn in
  FStarC.Parser.AST.decls_of_modul ast |> List.collect (fun d ->
    match d.FStarC.Parser.AST.d with
    | FStarC.Parser.AST.Friend l ->
      [Ident.set_lid_range (FStarC.String.lowercase (Ident.string_of_lid l) |> Ident.lid_of_str)
                          (Ident.range_of_lid l)]
    | _ -> [])

(* Normal mode with some flags, files, etc *)
let go_normal () : ML unit =
  let res, filenames0 = process_args () in

  if Some? (Options.output_to()) &&
     not (Some? (Options.dep ())) &&
     List.length filenames0 > 1
  then
    Errors.raise_error0 Errors.Fatal_OptionsNotCompatible [
      Errors.Msg.text "When using -o, you can only provide a single file in the
        command line (except for dependency analysis).";
    ];

  let chopsuf (suf s : string) : ML (option string) =
    if ends_with s suf
    then Some (String.substring s 0 (String.length s - String.length suf))
    else None
  in
  let checked_of (f:string) =
    chopsuf ".checked" f
  in

  let filenames =
    filenames0 |>
    List.map (fun f ->
      if not (Filepath.file_exists f) then f else
      (* ^ only rewrite if file exists *)
      match checked_of f with
      | Some f' ->
        if Debug.any () then
          print1 "Rewriting argument file %s to its source file\n" f;
        (match Find.find_file (Filepath.basename f') with
         | Some r -> r
         | None -> failwith "Couldn't find source for file" ^ f' ^ "!\n")
      | None -> f
    )
  in
  if Debug.high () then
    print2 "Rewrote\n%s\ninto\n%s\n\n" (show filenames0) (show filenames);

  (* Compat: create the --odir and --cache_dir if they don't exist.
  F* has done this for a long time, only sinc it simplified
  the handling of options. I think this should probably be removed,
  but a few makefiles here and there rely on it. *)
  Option.iter (mkdir false true) (Find.get_odir ());
  Option.iter (mkdir false true) (Find.get_cache_dir ());

  let check_no_filenames opt =
    if Cons? filenames then (
      print1_error "error: No filenames should be passed with option %s\n" opt;
      exit 1
    )
  in
  if Options.trace_error () then set_error_trap ();
  match res with
    | _ when Options.help () ->
      Options.display_usage();
      exit 0

    | Empty ->
      print1 "F* version %s\n" !Options._version;
      print1 "Usage: %s [options] file.fst\n" Util.argv0;
      print_string "Use `--help` to see all available options.\n";
      exit 1

    | Error (msg, opt) ->
      print_error ("error: " ^ msg);
      print_help_for opt;
      exit 1

    | Success when Options.print_cache_version () ->
      print1 "F* cache version number: %s\n"
                   (show FStarC.CheckedFiles.cache_version_number);
      exit 0

    (* --dep: Just compute and print the transitive dependency graph;
              don't verify anything *)
    | Success when Options.dep () <> None ->
      load_native_tactics ();
      let _, deps = Parser.Dep.collect filenames FStarC.CheckedFiles.load_parsing_data_from_cache in
      Parser.Dep.print deps;
      report_errors []

    (* --print: Emit files in canonical source syntax *)
    | Success when (Options.print () || Options.print_in_place ()) ->
      let printing_mode =
        if Options.print ()
        then Prettyprint.FromTempToStdout
        else Prettyprint.FromTempToFile
      in
      Prettyprint.generate printing_mode filenames

    (* --read_checked: read and print a checked file *)
    | Success when Some? (Options.read_checked_file ()) -> (
      let path = Some?.v <| Options.read_checked_file () in
      let env = Universal.init_env (Parser.Dep.empty_deps filenames) in
      let res = CheckedFiles.load_tc_result path in
      match res with
      | None ->
        let open FStarC.Pprint in
        Errors.raise_error0 Errors.Fatal_ModuleOrFileNotFound [
          Errors.Msg.text "Could not read checked file:" ^/^ doc_of_string path
        ]

      | Some (deps, tcr) ->
        print1 "Deps: %s\n" (show deps);
        print1 "Inclusion info: %s\n" (show tcr.mii);
        print1 "Checked module: %s\n" (show tcr.checked_module);
        print1 "SMT decls: %s\n" (show <| tcr.smt_encoding.me_decls ());
        print1 "SMT fvars: %s\n" (show <| tcr.smt_encoding.me_fvbs)
    )

    (* --export_docs: read a checked file and emit its JSON documentation index *)
    | Success when Some? (Options.export_docs ()) ->
      let path = Some?.v <| Options.export_docs () in
      (* As for --read_checked_file: initialize the environment so that
         the printers used on the loaded module behave as they do during
         a normal run. *)
      let _env = Universal.init_env (Parser.Dep.empty_deps filenames) in
      FStarC.Docs.export_docs path;
      report_errors []

    (* --read_krml_file: read and print a krml file *)
    | Success when Some? (Options.read_krml_file ()) -> (
      let path = Some?.v <| Options.read_krml_file () in
      match Custard.KrmlJson.read_file path with
      | None ->
        let open FStarC.Pprint in
        Errors.raise_error0 Errors.Fatal_ModuleOrFileNotFound [
          Errors.Msg.text "Could not read krml file:" ^/^ doc_of_string path
        ]
      | Some (version, files) ->
        print1 "Karamel format version: %s\n" (show version);
        (* Just "show decls" would print it, we just format this a bit *)
        files |> List.iter (fun (name, decls) ->
          print1 "%s:\n" name;
          decls |> List.iter (fun d -> print1 "%s\n\n" (show d))
        )
    )

    (* --list_plugins: emit a list of plugins and exit *)
    | Success when Options.list_plugins () ->
      load_native_tactics ();
      let ps = TypeChecker.Cfg.list_plugins () in
      let ts = Tactics.Interpreter.native_tactics_steps () in
      print1 "Registered plugins:\n%s\n" (String.concat "\n" (List.map (fun p -> "  " ^ show p.TypeChecker.Primops.Base.name) ps));
      print1 "Registered tactic plugins:\n%s\n" (String.concat "\n" (List.map (fun p -> "  " ^ show p.TypeChecker.Primops.Base.name) ts));
      ()

    (* --locate, --locate_lib, --locate_ocaml, --locate_file *)
    | Success when Some? (Options.expand_include ()) ->
      let Some d = Options.expand_include () in
      let ds = Find.expand_include_d d in
      List.iter (fun s -> print_string (Filepath.canonicalize s ^ "\n")) ds;
      exit 0

    | Success when Options.locate () ->
      check_no_filenames "--locate";
      print1 "%s\n" (Find.locate ());
      exit 0

    | Success when Options.locate_lib () -> (
      check_no_filenames "--locate_lib";
      match Find.locate_lib () with
      | None ->
        print_error "No library found (is --no_default_includes set?)\n";
        exit 1
      | Some s ->
        print1 "%s\n" s;
        exit 0
    )

    | Success when Options.locate_ocaml () ->
      check_no_filenames "--locate_ocaml";
      print1 "%s\n" (Find.locate_ocaml ());
      exit 0

    | Success when Some? (Options.locate_file ()) -> (
      check_no_filenames "--locate_file";
      let f = Some?.v (Options.locate_file ()) in
      match Find.find_file f with
      | None ->
        print1_error "File %s was not found in include path.\n" f;
        exit 1
      | Some fn ->
        print1 "%s\n" (Filepath.normalize_file_path fn);
        exit 0
    )

    | Success when Some? (Options.locate_z3 ()) -> (
      check_no_filenames "--locate_z3";
      let v = Some?.v (Options.locate_z3 ()) in
      match Find.Z3.locate_z3 v with
      | None ->
        // Use an actual error to reuse the pretty printing.
        Errors.log_issue0 Errors.Error_Z3InvocationError ([
          Errors.Msg.text <| Format.fmt1 "Z3 version ‘%s’ was not found." v;
          ] @ Find.Z3.z3_install_suggestion v);
        report_errors []; // but make sure to report.
        exit 1
      | Some fn ->
        print1 "%s\n" fn;
        exit 0
    )

    (* --dump_ast *)
    | Success when Options.dump_ast () -> (
      filenames |> List.iter (fun fn ->
        let ast, _ = Parser.Driver.parse_file fn in
        print2 "Parsed %s:\n%s\n\n" fn (Pprint.render (Class.PP.pp ast))
      );
      exit 0
    )

    (* either batch or interactive mode *)
    | Success ->
      fstar_files := Some filenames;

      if Debug.any () then (
        print3 "- F* version %s -- %s (on %s)\n"  !Options._version !Options._commit (Platform.kernel ());
        print1 "- Executable: %s\n" (Util.exec_name);
        print1 "- Library root: %s\n" (Option.dflt "<none>" (Find.lib_root ()));
        print1 "- Full include path: %s\n" (show (Find.full_include_path ()));
        print_string "\n";
        ()
      );

      (* Set the unionfind graph to read-only mode.
       * This will be unset by the typechecker and other pieces
       * of code that intend to use it. It helps us catch errors. *)
      UF.set_ro ();

      (* Try to load the plugins that are specified in the command line *)
      load_native_tactics ();

      (* --ide: Interactive mode *)
      if Options.interactive () then begin
        UF.set_rw ();
        match filenames with
        | [] -> (* input validation: move to process args? *)
          Errors.log_issue0 Errors.Error_MissingFileName
            "--ide: Name of current file missing in command line invocation\n";
          exit 1
        | _ :: _ :: _ -> (* input validation: move to process args? *)
          Errors.log_issue0 Errors.Error_TooManyFiles
            "--ide: Too many files in command line invocation\n";
          exit 1
        | [filename] ->
          Interactive.Ide.interactive_mode filename
        end

      (* Normal, batch mode compiler *)
      else begin
        if Nil? filenames then
          Errors.raise_error0 Errors.Error_MissingFileName "No file provided";
        let filenames, dep_graph, fly_deps = 
          if FStarC.Parser.Dep.fly_deps_enabled()
          then (
            (* Deciding what to check below may build the module map more
               than once (for [fn] and for its interface's dependences); scan
               the include directories only once for all of them. *)
            FStarC.Parser.Dep.with_include_scan_snapshot fun () ->
            //we first check if fn is already has a valid .checked file
            //if so, we disable fly_deps and proceed; this will cause the
            //batch mode tc to load all the checked files. It is important
            //for --codegen mode, where typically, all the checked files
            //already exists, and we do not want to check them again
            //This also means that if you do `fstar.exe A.fst` and A.fst.checked
            //is valid, then the compiler does nothing. This is something we could
            //revisit and change.
            match filenames with
            | [fn] ->
              let m = FStarC.Parser.Dep.lowercase_module_name fn in
              Options.add_verify_module m;
              let default_flydeps () =
                //by default, just initialize an empty dep graph
                //return the file and go
                let deps = FStarC.Parser.Dep.empty_deps [fn] in
                let filenames =
                  if FStarC.Parser.Dep.is_implementation fn
                  then (
                    (* The fly-deps scanner must know about the friends of [fn]
                       from the start: a friend dependence has to be the first
                       dependence on a module, and the interface of this very
                       module (checked first) may depend on those modules too. *)
                    FStarC.Parser.Dep.set_root_friends (friends_of_implementation fn);
                    match FStarC.Parser.Dep.interface_of deps (FStarC.Parser.Dep.module_key_of_file fn) with
                    | None -> [fn]
                    | Some iface ->
                      (* If the interface already has a usable checked file, do
                         not seed it into the batch: scanning the module header
                         of [fn] makes the interface an on-the-fly dependence,
                         so it is *loaded* from [M.fsti.checked] rather than
                         rechecked and rewritten (see #4399). Otherwise we have
                         to check it, and it must come first.

                         With -o, [tc_one_file] deliberately ignores the cache
                         for the module being written, so there is no point in
                         relying on it here; nothing is clobbered in that mode
                         either, since the checked file is written to the -o
                         path. *)
                      if None? (Options.output_to ())
                      && Some? (CheckedFiles.scan_deps_and_check_cache_validity iface)
                      then [fn]
                      else [iface; fn]
                  )
                  else [fn]
                in
                filenames, deps, true
              in
              if Options.force() then default_flydeps() else
              begin match CheckedFiles.scan_deps_and_check_cache_validity fn with
              | Some (files, deps) ->
                files, deps, false //we have all the checked files; no need to fly deps
              | None -> 
                default_flydeps()
              end
            | _ ->
              Errors.raise_error0 Errors.Error_TooManyFiles
                "When using --ext fly_deps, only one file can be provided."
          )
          else (
            let files, deps = 
              Dependencies.find_deps_if_needed
                filenames 
                CheckedFiles.load_parsing_data_from_cache
            in
            files, deps, false
          )
        in
        let tcrs, env, cleanup = Universal.batch_mode_tc fly_deps filenames dep_graph in
        ignore (cleanup env);
        let module_names =
          tcrs
          |> List.map (fun tcr ->
             Universal.module_or_interface_name tcr.checked_module)
        in
        report_errors module_names;
        finished_message module_names 0
      end //end batch mode

(****************************************************************************)
(* Main function                                                            *)
(****************************************************************************)

(* choose a main driver function and go *)
let go () : ML unit =
  let args = Util.get_cmd_args () in
  match args with
  | _ :: "--ocamlenv" :: [] ->
    let new_ocamlpath = OCaml.new_ocamlpath () in
    print1 "OCAMLPATH='%s'; export OCAMLPATH;\n" (OCaml.shellescape new_ocamlpath);
    exit 0

  | _ :: "--ocamlenv" :: cmd :: args ->
    OCaml.exec_in_ocamlenv cmd args

  | _ :: "--ocamlc" :: rest ->
    OCaml.exec_ocamlc rest

  | _ :: "--ocamlopt" :: rest ->
    OCaml.exec_ocamlopt rest

  | _ :: "--ocamlopt_plugin" :: rest ->
    OCaml.exec_ocamlopt_plugin rest

  | _ :: "--cc_plugin" :: rest ->
    Plugins.exec_cc_plugin rest

  | _ -> go_normal ()

let handle_error (e:exn) : ML unit =
    if FStarC.Errors.handleable e then
      FStarC.Errors.err_exn e
    else begin
      print1_error "Unexpected error: %s\n" (Util.message_of_exn e);
      if Options.trace_error() then
        print1_error "Trace:\n%s\n" (Util.trace_of_exn e)
      else
        print_error "Please file a bug report, ideally with a minimized version of the source program that triggered the error.\n"
    end;
    report_errors []

let main () =
  try
    let _, time = Timing.record_ms go in
    if FStarC.Options.query_stats()
    then print2_error "TOTAL TIME %s ms: %s\n"
              (show time)
              (String.concat " " (FStarC.Getopt.cmdline()));
    print_stats();
    cleanup ();
    exit 0
  with
  | e ->
    handle_error e;
    print_stats();
    exit 1
