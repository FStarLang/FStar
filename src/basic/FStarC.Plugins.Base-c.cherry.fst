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
module FStarC.Plugins.Base

(* The Cherry implementation.  A plugin is a shared object extracted with
   --custard_link against this compiler's own unit, fstarc.cui, so that it
   calls the compiler's definitions rather than carrying copies of them. *)

open FStarC.Effect

(* In ulib/c/cherry.c: dlopen(3) the file, then run the unit initializer its
   name implies, [<stem>_init_globals], which registers the plugin's
   primitive steps.  The plugin must be a unit named after its file
   (--custard_unit <stem>) extracted with --custard_init_globals, so that the
   initializer exists even when there is nothing to register;
   [Options.desugar_plugin_codegen] sets both for --codegen Plugin.  A file
   that does not define it is an error.  The error message, or "" on
   success. *)
[@@custard_extern "cherry_dynlink"]
private assume val c_dynlink : string -> ML string

(* 1 on Windows, 0 elsewhere (as FStarC.Platform.Base). *)
[@@custard_extern "cherry_os_type"]
private assume val c_os_type : unit -> FStar.UInt32.t

(* On Windows the compiler cannot export its unit to a DLL (mk/cherry-exe.mk),
   so a plugin there fails to load. *)
let plugin_extension = if c_os_type () = 1ul then ".dll" else ".so"

let plugin_codegen = "Cherry"

let plugin_source_extension = ".c"

let dynlink_loadfile fname =
  let err = c_dynlink fname in
  if err <> "" then raise (DynlinkError err)
