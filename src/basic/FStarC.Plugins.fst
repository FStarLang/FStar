(*
   Copyright 2008-2016 Microsoft Research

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

module FStarC.Plugins

include FStarC.Plugins.Base
open FStarC
open FStarC.Effect
open FStarC.Plugins.Base

module BU = FStarC.Util
module E   = FStarC.Errors
open FStarC.Class.Show
open FStar.List.Tot

let loaded : ref (list string) = mk_ref []

let dbg_Plugin = Debug.get_toggle "Plugin"

let pout  s   = if !dbg_Plugin then Format.print_string s
let pout1 s x = if !dbg_Plugin then Format.print1 s x
let perr  s   = if !dbg_Plugin then Format.print_error s
let perr1 s x = if !dbg_Plugin then Format.print1_error s x

let do_dynlink (fname:string) : ML unit =
  try
    dynlink_loadfile fname
  with DynlinkError e ->
    E.log_issue0 E.Error_PluginDynlink [
      E.text (Format.fmt1 "Failed to load plugin file %s" fname);
      Pprint.prefix 2 1 (E.text "Reason:") (E.text e);
      E.text (Format.fmt1 "Remove the `--load` option or use `--warn_error -%s` to ignore and continue."
                (show (E.errno E.Error_PluginDynlink)))
    ];
    (* If we weren't ignoring this error, just stop now *)
    E.stop_if_err ()

let dynlink (fname:string) : ML unit =
  if List.mem fname !loaded then (
    pout1 "Plugin %s already loaded, skipping\n" fname
  ) else (
    pout ("Attempting to load " ^ fname ^ "\n");
    do_dynlink fname;
    loaded := fname :: !loaded;
    pout1 "Loaded %s\n" fname;
    ()
  )

let load_plugin tac : ML _ =
  dynlink tac

let load_plugins tacs : ML _ =
  List.iter load_plugin tacs

let load_plugins_dir dir : ML _ =
  (* Dynlink all plugin files (.cmxs, or .so for Cherry) in the given directory *)
  (* fixme: confusion between FStarC.String and FStar.String *)
  let ext = plugin_extension in
  let k = String.length ext in
  Filepath.readdir dir
  |> List.filter (fun s -> String.length s >= k && FStar.String.sub s (String.length s - k) k = ext)
  |> List.map (fun s -> dir ^ "/" ^ s)
  |> load_plugins

(* The C compilers to try, in order.  A binary package records the compiler of
   the machine that built it, which the user may not have. *)
let cc_plugin_compilers () : ML (list string) =
  match BU.expand_environment_variable "FSTAR_CC" with
  | Some c when c <> "" -> [c]
  | _ ->
    let recorded = Platform.Base.build_info "cc" in
    (if recorded = "" then [] else [recorded]) @
    List.filter (fun c -> c <> recorded) ["clang"; "cc"]

let cc_plugin_args (args:list string) : ML (list string) =
  let incs =
    (match Find.lib_root () with
     | Some lib -> [lib ^ "/ulib/c"]
     | None -> []) @
    (match Find.locate_fstarc_cui () with
     | Some cui -> [Filepath.dirname cui]
     | None -> [])
  in
  (* The generated code is not warning-clean. *)
  ["-std=c11"; "-O2"; "-fPIC"; "-shared"; "-w"]
      @ List.map (fun d -> "-I" ^ d) incs @ args

(* Starts the first of [ccs] that can be started; [failed] are the errors of
   those that could not, most recent first. *)
let rec start_cc (ccs:list string) (args:list string) (failed:list string) : ML (string & int) =
  match ccs with
  | [] ->
    E.raise_error0 E.Fatal_FailToCompileNativeTactic [
      E.text "Could not run a C compiler to build the plugin.";
      Pprint.prefix 2 1 (E.text "Tried:")
        (Pprint.separate_map Pprint.hardline Pprint.arbitrary_string (List.rev failed));
      E.text "Set the environment variable FSTAR_CC to the C compiler to use."
    ]
  | cc :: ccs ->
    let pid =
      try Inl (BU.create_process cc (cc :: args)) with
      | Failure msg -> Inr msg
      | e -> Inr (cc ^ ": " ^ BU.message_of_exn e)
    in
    match pid with
    | Inl pid -> cc, pid
    | Inr msg -> start_cc ccs args (msg :: failed)

let run_cc_plugin (args:list string) : ML (string & int) =
  let args = cc_plugin_args args in
  let cc, pid = start_cc (cc_plugin_compilers ()) args [] in
  let rc =
    match BU.waitpid pid with
    | Inl rc -> rc
    | Inr _ -> 1
  in
  String.concat " " (cc :: args), rc

let exec_cc_plugin (args:list string) : ML unit =
  exit (snd (run_cc_plugin args))

let compile_modules dir ms : ML _ =
   let compile_cherry m =
     let cmd, rc = run_cc_plugin ["-I"; dir; "-o"; m ^ ".so"; m ^ ".c"] in
     if rc <> 0
     then E.raise_error0 E.Fatal_FailToCompileNativeTactic [
            E.text "Failed to compile native tactic.";
            E.text (Format.fmt2 "Command\n‘%s’\nreturned with exit code %s"
                                  cmd (show rc))
          ]
   in
   let compile m =
     let packages = [ "fstar.compiler" ] in
     let pkg pname = "-package " ^ pname in
     let args = ["ocamlopt"; "-shared"] (* FIXME shell injection *)
                @ ["-I"; dir]
                @ ["-w"; "-8-11-20-21-26-28" ]
                @ (List.map pkg packages)
                @ ["-o"; m ^ ".cmxs"; m ^ ".ml"] in
     (* Note: not useful when in an OPAM setting *)
     let old_ocamlpath =
       match BU.expand_environment_variable "OCAMLPATH" with
       | Some s -> s
       | None -> ""
     in
     let env_setter = Format.fmt3 "env OCAMLPATH=\"%s%s%s\""
       (Find.locate_ocaml ())
       Platform.ocamlpath_sep
      //  Options.fstar_bin_directory // needed?
      //  ocamlpath_sep
       old_ocamlpath
     in
     let cmd = String.concat " " (env_setter :: "ocamlfind" :: args) in
     let rc = BU.system_run cmd in
     if rc <> 0
     then E.raise_error0 E.Fatal_FailToCompileNativeTactic [
            E.text "Failed to compile native tactic.";
            E.text (Format.fmt2 "Command\n‘%s’\nreturned with exit code %s"
                                  cmd (show rc))
          ]
     else ()
   in
   try
     ms
      |> List.map (fun m -> dir ^ "/" ^ m)
      |> List.iter (if plugin_codegen = "Cherry" then compile_cherry else compile)
   with e ->
     perr (Format.fmt1 "Failed to load native tactic: %s\n" (Util.print_exn e));
     raise e

(* Tries to load a plugin named like the extension. Returns true
if it could find a plugin with the proper name. This will fail hard
if loading the plugin fails. *)
let autoload_plugin (ext:string) : ML bool =
  if Options.Ext.enabled "noautoload" then false else (
  if !dbg_Plugin then
    Format.print1 "Trying to find a plugin for extension %s\n" ext;
  match Find.find_file (ext ^ plugin_extension) with
  | Some fn ->
    if List.mem fn !loaded then false
    else (
    if !dbg_Plugin then
      Format.print1 "Autoloading plugin %s ...\n" fn;
    load_plugin fn;
    true
    )
  | None ->
    false
)
