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
module FStarC.Custard.PrintC

open FStarC.Effect
open FStarC.Custard.Syntax

(** Whether a string is a C identifier: ASCII letters, digits and
    underscores, not starting with a digit (section 45.1). *)
val is_c_identifier : string -> ML bool

(** Validate --custard_c_bool_type, --custard_c_true and --custard_c_false,
    and reserve their spellings so that no generated local or field shadows
    them.  Runs before anything is printed. *)
val check_bool_options : unit -> ML unit
(** What separate compilation adds (section 42).  Empty in whole-program mode,
    which is [no_unit]. *)
type unit_info = {
  (** The `--custard_unit` name, when there is one.  It is what namespaces the
      global initializer (section 42.3); its absence is what keeps every
      whole-program output byte-identical to what it was. *)
  cu_name:    option string;
  (** The header file of each linked unit, in link order, to `#include`
      (section 42.2). *)
  cu_headers: list string;
  (** The global initializer of each linked unit, in link order.  The unit
      holding the entry point calls these before its own (section 42.3). *)
  cu_inits:   list string;
  (** Section 115.  The `--custard_c_no_prefix` modules of each linked unit.
      A name imported from one of them is spelled the way that unit's header
      declares it, which is a function of the *producer's* setting and not of
      this run's. *)
  cu_no_prefix: list string;
  (** All definition names provided by linked static headers, by owning unit.
      Includes unrequested helpers so local names cannot collide with them. *)
  cu_c_names: list (string & list (string & string));
}

val no_unit : unit_info

(** The name of this program's global initializer, or [None] when it has no
    globals and there is nothing for a downstream [main] to call.  It is what
    a `.cui` records (section 42.3), and it shares its predicate with the
    printer so that what the interface promises and what the source defines
    cannot drift apart. *)
val init_globals_name : unit_info -> program -> ML (option string)

(** Whether a declaration is part of this translation unit's public API
    (section 24). Ordinary C output gives these external linkage; static-header
    output preserves API visibility but gives all definitions internal linkage. *)
val is_public : dlet -> ML bool

(** Whether a consumer may link against a definition: a public one, or, in a
    split Cherry unit, any definition that is not [static] (section 116.1). *)
val unit_linkable : dlet -> ML bool

(** Whether a name is a C or C++ keyword, or otherwise unavailable as the
    name of a definition (section 31.4). *)
val reserved_c_name : string -> ML bool

(** Resolve foreign C targets using the same naming rules as the printer. *)
val foreign_targets : unit_info -> program -> ML (list (string & string))

(** Actual names of definitions emitted in a static header, for its CUI.
    Uses the same naming pass as the printer, including private-name clashes.
    In a split Cherry unit, the linkable definitions the naming pass renamed. *)
val unit_c_names : unit_info -> program -> ML (list (string & string))

(** The whole program as one self-contained C11 translation unit (section 6,
    M8): a header and a source, in that order, or a header and an empty source
    with [--custard_static_header]. The first argument is the stem
    of the output file, which the source includes and the include guard is
    derived from.

    The program includes the declarations linked units already compiled
    (section 12.4 rule 2).  They are needed for the tables this builds -- a
    later decision about an imported type or call has to be the one its home
    unit made -- and are skipped at every emission site, since the header they
    came from is included instead (section 42.2).

    In ordinary C output, only the [Root] declarations appear in the header;
    everything else is [static] (section 24). Static-header output also puts
    private dependencies and all function definitions in the header. *)
(* With Cherry and [--custard_split], also the further files to write next to
   the source: one [stem.M.c] per F* module [M]. *)
val print_program : string -> unit_info -> program
  -> ML (string & string & list (string & string))
