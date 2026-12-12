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

(** Unit interfaces: the `.cui` file, and the index a run consults.

    See section 12 of doc/ref/custard.md.  A Custard unit is a whole program
    with holes, and [FStarC.Custard.Extract.request] is the single place a hole
    can be filled; separate compilation teaches it a third answer, alongside
    "already requested in this run" and "not yet requested": *someone else
    already built that*.

    A `.cui` is a serialized slice of the post-[Layout], post-[Rename] IR with
    the bodies stripped, together with the layout verdict of every type the
    unit reached.  It is deliberately not a source-level interface: none of the
    decisions it has to pin down are source-level decisions. *)
module FStarC.Custard.Unit

open FStarC
open FStarC.Effect
open FStarC.List
open FStarC.Custard.Syntax

(** One exported declaration.  [ue_key] is the canonical specialization key
    (section 12.3), which is what a downstream [request] looks up; it is
    produced by [Extract.key_of_term] and is independent of every printing
    option. *)
type entry = {
  ue_key:   string;
  ue_decl:  decl;             (** post-[Layout], post-[Rename]; body stripped *)
  ue_type:  option type_info; (** present exactly for a [DType] *)
  (** The F* module whose file this declaration was emitted into, when the
      producing run split its output (section 12.9).  A whole-program unit
      emits everything into one OCaml module named after the unit, and there is
      nothing to say; a split one puts each declaration in a file of its own
      choosing, and a downstream reference has to be qualified by *that* file,
      not by the unit.  It is also what tells the consumer that the name it
      sees may be an at-home one, spelled plainly rather than mangled. *)
  ue_home:  option string;
}

(** The header exists to make a mismatch an error rather than a silent
    miscompilation.  [uh_digests] covers every checked file the run *loaded*,
    not merely those that contributed an emitted declaration: a unit that
    inlines an upstream [inline_for_extraction] definition depends on a body
    that appears in no interface at all (section 12.6). *)
type header = {
  uh_version: int;
  uh_name:    string;
  uh_backend: string;
  uh_options: list (string & string);
  uh_digests: list (string & string);
  (** Section 115.  The `--custard_c_no_prefix` modules this unit was built
      with.  Not an entry in [uh_options], because it is not a setting the
      consumer has to *match*: it is a record of how the producer spelled the
      names in its header, and a consumer that includes that header has to
      spell them the same way whether or not it passes the option itself. *)
  uh_no_prefix: list string;
  (** The header file this unit emitted, for a downstream unit to `#include`
      (section 42.2).  Recorded rather than derived from [uh_name] because
      [-o] is what names it.  [None] for a backend with no header file. *)
  uh_header:  option string;
  (** The name of this unit's global initializer, absent when the unit has no
      globals and so there is nothing for a downstream [main] to call
      (section 42.3). *)
  uh_init:    option string;
  (** Emission policy, not a layout option: ordinary C units may include and
      call a static-header unit without enabling this option themselves. *)
  uh_static_header: bool;
  (** Actual C spellings of definitions provided by a static header, including
      private helpers without specialization keys. Imports adopt these names;
      new definitions must not collide with any of them. *)
  uh_c_names: list (string & string);
}

(** A non-owning binding, never an answer to an implementation lookup. *)
type foreign_binding = {
  uf_key: string;
  uf_decl: dexternal;
}

type iface = {
  ui_header:  header;
  ui_entries: list entry;
  ui_foreign: list foreign_binding;
  (** Section 13.8.  Each instantiation [Monomorphize] made: its key, the
      polymorphic declaration and arguments, and the name it chose.
      Collision numbering makes the name depend on what else the run
      instantiated, so a consumer cannot recompute it. *)
  ui_mono:    list (string & name & list cty & name);
}

(** Bumped whenever the IR or this format changes shape.  A `.cui` written by a
    different version is rejected, the same way a stale `.checked` file is. *)
val current_version : int

(** The options that can change a layout, as recorded in a header and compared
    on link. *)
val layout_options : unit -> ML (list (string & string))

(** Section 116.  The key a type declaration is exported under when no
    request created it -- a [Monomorphize] clone.  A namespace of its own,
    because this is a name and not a specialization key, and the two must not
    be confused: a duplicate of one is an error, a duplicate of the other is
    two units that monomorphized the same type the same way. *)
val type_key : name -> ML string

(** Whether [k] is one of those. *)
val is_type_key : string -> ML bool

val write_iface : string -> iface -> ML unit

(** Strip ownership/reachability flags before publishing a binding. *)
val foreign_flags : list flag -> ML (list flag)

(** Check a consumer's signature and explicit choices, then adopt the binding.
    The signatures are compared after the first argument, which expands
    type abbreviations, has been applied to both. *)
val apply_foreign : (cty -> ML cty) -> string -> foreign_binding -> dexternal ->
                    option string -> bool -> list flag -> ML dexternal

(** Read and validate.  Raises a Custard error naming the file if the version,
    the backend or a layout option disagrees with this run. *)
val read_iface : string -> ML iface

(** A readable rendering, for [--custard_dump_cui]. *)
val iface_to_string : iface -> ML string

(** {1 The index} *)

(** Everything the linked units between them export, indexed by key. *)
val links : Type0

val empty_links : links

(** Load and validate every [--custard_link] file.  Two interfaces exporting
    the same key is an error: it would make which one a request resolves to
    depend on link order. *)
val load_links : list string -> ML links

(** The unit an entry came from, and the entry, or [None] for a miss. *)
val lookup : links -> string -> ML (option (string & entry))

(** A separate lookup: a hit does not mean the symbol has been implemented. *)
(** The type declaration a linked unit emitted under this name, if any. *)
val lookup_type_name : links -> string -> ML (option (string & entry))

val lookup_foreign : links -> string -> ML (option (string & foreign_binding))

val is_empty : links -> ML bool

(** Every file the linked units emitted into (section 12.9).  These names are
    taken: this run may not emit a file of the same name, or the target linker
    would see two compilation units with one name. *)
val link_homes : links -> ML (list string)

(** The header file of each linked unit that has one, in `--custard_link`
    order.  The C backend `#include`s these rather than re-declaring what they
    contain (section 42.2). *)
val link_headers : links -> ML (list string)

(** The global initializer of each linked unit that has one, in
    `--custard_link` order.  The unit holding the entry point calls these
    before its own (section 42.3). *)
val link_inits : links -> ML (list string)

(** Section 115.  Every linked unit's `--custard_c_no_prefix` modules.  The C
    backend adds these to its own when it computes the C spelling of an
    imported declaration, so that a call goes out under the name the header
    it is compiled against declares. *)
val link_no_prefix : links -> ML (list string)

(** The names of every declaration and foreign binding the linked units export. *)
val link_decl_names : links -> ML (list name)

(** Every linked unit's [ui_mono], first unit first. *)
val link_mono_names : links -> ML (list (string & name & list cty & name))

(** Static-header definition names, grouped by the unit that provides them. *)
val link_c_names : links -> ML (list (string & list (string & string)))
