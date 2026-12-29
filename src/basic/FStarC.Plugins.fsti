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

open FStarC.Effect
include FStarC.Plugins.Base

val load_plugin          : string -> ML unit
val load_plugins         : list string -> ML unit
val load_plugins_dir     : string -> ML unit

(* [fstar.exe --cc_plugin args]: compiles a Cherry plugin and exits with the C
   compiler's status.  The code is position-independent and shared, compiled
   against cherry.h and the compiler's own unit header (doc/ref/custard.md,
   section 13.8); [args] are the sources, [-o] and the like.  The compiler is
   $FSTAR_CC if set, and otherwise the first that can be run of the one this
   compiler was built with, clang and cc. *)
val exec_cc_plugin       : list string -> ML unit

val compile_modules      : string -> list string -> ML unit

(* Tries to load a plugin named like the extension. Returns true
if it could find a plugin with the proper name. This will fail hard
if loading the plugin fails. *)
val autoload_plugin (ext:string) : ML bool
