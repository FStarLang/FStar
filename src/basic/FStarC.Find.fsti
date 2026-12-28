(*
   Copyright 2008-2024 Microsoft Research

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
module FStarC.Find
(* Utilities for finding files in the include path and related
operations. *)

open FStarC.Effect

(* [Flat] provides only immediate files. [Recursive] also provides files in
subdirectories. *)
type module_include_path_kind =
    | Flat
    | Recursive

type module_include_path = {
    dir: string;
    kind: module_include_path_kind
}

(* --include *)
val get_include_path () : ML (list string)
val set_include_path (path : list string) : ML unit

(* Source files given on the command line. *)
val set_file_list (files : list string) : ML unit

(* --cache_dir *)
val get_cache_dir () : ML (option string)
val set_cache_dir (path : string) : ML unit

(* --odir *)
val get_odir () : ML (option string)
val set_odir (path : string) : ML unit

(* --no_default_includes *)
val get_no_default_includes () : ML bool
val set_no_default_includes (b : bool) : ML unit

val get_with_fstarc () : ML bool
val set_with_fstarc (b : bool) : ML unit

(* A bit silly to have this, but this is the directory where the fstar.exe executable is in. *)
val fstar_bin_directory : string

(* The root directory of the F* library, if any *)
val lib_root () : ML (option string)

(* Given a directory, follow the fstar.include files and return
all transitive includes. *)
val expand_include_d (dirname : string) : ML (list string)

(* Whether a file lies under the F* library (or, with --with_fstarc, the
   compiler's installed sources) rather than in the user's own tree. *)
val is_library_file (path : string) : ML bool

(* A counter that is bumped whenever the include path (or any other setting
affecting file resolution) changes. Clients caching results derived from the
include path can compare it to detect that their caches are stale. *)
val epoch () : ML int

(* The full include path. We search files in all of these directories. *)
val full_include_path () : ML (list string)

(* Directories providing modules, normalized into absolute paths. *)
val module_include_paths_normalized () : ML (list module_include_path)

(* A source path relative to its longest applicable include root. *)
val relative_source_path (filename : string) : ML (option string)

(* Include-relative path (or basename), with directory separators as dots.
   The file suffix and any target tag are preserved. *)
val module_path_of_file (filename : string) : ML string

(* Try to find a file by absolute path or by a path relative to an include root. *)
val find_file (filename : string) : ML (option string)

(* The relocatable filename stored in source ranges: A/B/C.fst under a
recursive include root, or the basename for a flat source file. Relative
names are resolved through the include path, or preserved if not found. *)
val source_file_name (filename : string) : ML string

(* As above, but also looks in the output directory (--odir). This is useful to find
plugins that we might have created. *)
val find_file_odir (basename : string) : ML (option string)

val prepend_cache_dir           : string  -> ML string
val prepend_output_dir          : string  -> ML string

(* Return absolute path of directory where fstar.exe lives *)
val locate () : ML string

(* Return absolute path of F* library, if any.
(this will be empty with --no_default_includes) *)
val locate_lib () : ML (option string)

(* Return absolute path of OCaml-installed components of F*. *)
val locate_ocaml () : ML string

(* Return the absolute path of the Custard unit interface of the compiler
itself, if this installation has one.  A plugin is compiled against it: see
FStarC.Options and doc/ref/custard.md, section 13.6. *)
val locate_fstarc_cui () : ML (option string)

(* Try to find a file from an include-relative path we might have read in a
checked file. Leave the name unchanged if lookup or normalization fails. *)
val refind_file (f:string) : ML string
