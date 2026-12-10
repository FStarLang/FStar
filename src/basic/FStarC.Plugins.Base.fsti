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

module FStarC.Plugins.Base

open FStarC.Effect

exception DynlinkError of string

(** The extension of a file [dynlink_loadfile] loads, with the dot. *)
val plugin_extension : string

(** The --codegen a plugin for this compiler is extracted with, which
    --codegen Plugin stands for: "OCaml", or "Cherry" for a compiler built
    with Cherry (doc/ref/custard.md, section 13.8). *)
val plugin_codegen : string

(** The extension of the file that extraction writes and that is compiled
    into a plugin, with the dot. *)
val plugin_source_extension : string

val dynlink_loadfile : string -> ML unit
