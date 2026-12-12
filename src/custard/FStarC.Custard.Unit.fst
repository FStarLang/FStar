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
module FStarC.Custard.Unit

open FStarC
open FStarC.Effect
open FStarC.List
open FStarC.Class.Show
open FStarC.Custard.Syntax
open FStarC.Errors
open FStarC.Pprint

module BU  = FStarC.Format
module U   = FStarC.Util
module E   = FStarC.Errors
module O   = FStarC.Options
module HashTable = FStarC.HashTable
module S   = FStarC.Serialize
open FStarC.Custard.Serialize

let current_version = 36

(* A `.cui` is written with FStarC.Serialize (the instances for the IR are in
   FStarC.Custard.Serialize), so that units written by a compiler built with
   one backend can be read by one built with another.  The format version
   comes first, on its own, so that a unit in another format is reported as
   such instead of as malformed.  --custard_dump_cui covers the case where a
   human wants to look. *)

let layout_options () : ML (list (string & string)) =
  (* Only the options that can change what an interface *means*.  Printing and
     debugging options are deliberately absent: two units built with different
     --custard_dump_ir settings still agree about layout, and refusing to link
     them would be gratuitous. *)
  [ "codegen",                    O.codegen_name ();
    "custard_monomorphize_types", string_of_bool (O.custard_monomorphize_types ());
    (* Section 95.  This one changes no IR layout at all -- the IR still says
       [Sizet] -- but it changes the C every struct containing a [size_t] field
       is laid out with, and a unit is compiled separately.  Two units that
       disagree would link and be wrong. *)
    "custard_sizet_width",        (if O.custard_sizet_32 () then "32" else "native");
    (* Section 119.  With it, [FStar.UInt128.t] is [unsigned __int128]; without
       it, the record of two [UInt64.t]s the F* implementation defines.  Two
       units that disagree would link and be wrong. *)
    "custard_int128",             string_of_bool (O.custard_int128 ());
    (* The C spelling of [Prims.bool] and its constants.  [bool] and [BOOL]
       differ in size, and even [bool] and [BOOLEAN] make two prototypes of
       one function conflict, so two units that disagree cannot be linked. *)
    "custard_c_bool_type",        O.custard_c_bool_type ();
    "custard_c_true",             O.custard_c_true ();
    "custard_c_false",            O.custard_c_false () ]

let type_key (n:name) : ML string = "<type>" ^ string_of_name n

let is_type_key (k:string) : ML bool =
  String.length k >= 6 && String.substring k 0 6 = "<type>"

instance serializable_entry : S.serializable entry = {
  ser = (fun w e -> S.ser w e.ue_key; S.ser w e.ue_decl; S.ser w e.ue_type; S.ser w e.ue_home);
  deser = (fun r ->
    let ue_key : string = S.deser r in
    let ue_decl : decl = S.deser r in
    let ue_type : option type_info = S.deser r in
    let ue_home : option string = S.deser r in
    { ue_key; ue_decl; ue_type; ue_home });
}

instance serializable_header : S.serializable header = {
  ser = (fun w h ->
    S.ser w h.uh_version; S.ser w h.uh_name; S.ser w h.uh_backend;
    S.ser w h.uh_options; S.ser w h.uh_digests; S.ser w h.uh_no_prefix;
    S.ser w h.uh_header; S.ser w h.uh_init; S.ser w h.uh_static_header;
    S.ser w h.uh_c_names);
  deser = (fun r ->
    let uh_version : int = S.deser r in
    let uh_name : string = S.deser r in
    let uh_backend : string = S.deser r in
    let uh_options : list (string & string) = S.deser r in
    let uh_digests : list (string & string) = S.deser r in
    let uh_no_prefix : list string = S.deser r in
    let uh_header : option string = S.deser r in
    let uh_init : option string = S.deser r in
    let uh_static_header : bool = S.deser r in
    let uh_c_names : list (string & string) = S.deser r in
    { uh_version; uh_name; uh_backend; uh_options; uh_digests; uh_no_prefix;
      uh_header; uh_init; uh_static_header; uh_c_names });
}

instance serializable_foreign_binding : S.serializable foreign_binding = {
  ser = (fun w b -> S.ser w b.uf_key; S.ser w b.uf_decl);
  deser = (fun r ->
    let uf_key : string = S.deser r in
    let uf_decl : dexternal = S.deser r in
    { uf_key; uf_decl });
}

instance serializable_iface : S.serializable iface = {
  ser = (fun w i -> S.ser w i.ui_header; S.ser w i.ui_entries; S.ser w i.ui_foreign; S.ser w i.ui_mono);
  deser = (fun r ->
    let ui_header : header = S.deser r in
    let ui_entries : list entry = S.deser r in
    let ui_foreign : list foreign_binding = S.deser r in
    let ui_mono : list (string & name & list cty & name) = S.deser r in
    { ui_header; ui_entries; ui_foreign; ui_mono });
}

let write_iface (fn:string) (i:iface) : ML unit =
  let w = S.writer_create () in
  S.ser w current_version;
  S.ser w i;
  U.write_file_atomic fn (S.writer_contents w)

let bad (#a:Type) (fn:string) (msg:list document) : ML a =
  E.raise_error0 E.Error_CustardBadUnitInterface
    (text (BU.fmt1 "Cannot link the Custard unit interface %s." fn) :: msg)

let foreign_flag (f:flag) : ML bool =
  match f with
  | Root | Private | Entrypoint | Imported _ | Rec _ | Inline | Member _ -> false
  | _ -> true

let foreign_flags (fs:list flag) : ML (list flag) = List.filter foreign_flag fs

let foreign_signature (x:dexternal) : ML cty =
  subst_cty (x.dx_typars |> List.mapi (fun i p -> (p, TVar ("foreign_" ^ show i)))) x.dx_ty

let same_signature (a b:dexternal) : ML bool =
  List.length a.dx_typars = List.length b.dx_typars &&
  foreign_signature a = foreign_signature b &&
  List.filter CallArity? a.dx_flags = List.filter CallArity? b.dx_flags

(* [expand] unfolds type abbreviations.  The unit recorded its binding after
   its [Layout] expanded its own abbreviations, while the consumer's imported
   ones keep their names ([ref_proofstate] against [gcref proofstate]), so
   the two signatures are compared with both expanded. *)
let apply_foreign (expand:cty -> ML cty) (u:string) (b:foreign_binding) (x:dexternal)
                  (target:option string) (header:bool) (flags:list flag) : ML dexternal =
  let fail (what:string) : ML unit =
    bad u [text ("Conflicting foreign binding for " ^ b.uf_key ^ ": " ^ what ^ ".");
           text "Use compatible bindings and signatures; foreign bindings are not implementations."] in
  let expanded (d:dexternal) : ML dexternal = { d with dx_ty = expand d.dx_ty } in
  if not (same_signature (expanded b.uf_decl) (expanded x)) then
    bad u [text ("Conflicting foreign binding for " ^ b.uf_key ^ ": the consumer signature differs.");
           text ("The unit has: " ^ show (foreign_signature b.uf_decl) ^ ".");
           text ("The consumer has: " ^ show (foreign_signature x) ^ ".");
           text "Use compatible bindings and signatures; foreign bindings are not implementations."];
  (match target with
   | Some t when Some t <> b.uf_decl.dx_target -> fail "the consumer explicitly selects another target"
   | _ -> ());
  if header && x.dx_header <> b.uf_decl.dx_header then
    fail "the consumer explicitly selects another header";
  if flags |> List.existsb (fun f -> not (List.mem f b.uf_decl.dx_flags)) then
    fail "the consumer explicitly selects different declaration attributes";
  { x with dx_target = b.uf_decl.dx_target; dx_header = b.uf_decl.dx_header;
           dx_flags = (x.dx_flags |> List.filter (fun f -> not (foreign_flag f)))
                      @ b.uf_decl.dx_flags }

let read_iface (fn:string) : ML iface =
  let unreadable () : ML iface =
    bad fn [text "The file is missing or could not be read."] in
  let i : iface =
    match (try Some (U.file_get_contents fn) with _ -> None) with
    | None -> unreadable ()
    | Some s ->
      let r = S.reader_create s (FStarC.SmallInt.of_int 0) in
      let version : option int = (try Some (S.deser r) with _ -> None) in
      (match version with
       | Some v when v <> current_version ->
         bad fn [
           text (BU.fmt2 "It was written by a different version of Custard \
                             (format %s, but this F* speaks %s)."
                   (show v) (show current_version));
           text "Rebuild the unit."
         ]
       | None -> unreadable ()
       | Some _ ->
         let i : option iface = (try Some (S.deser r) with _ -> None) in
         match i with
         | Some i -> i
         | None -> unreadable ())
  in
  let h = i.ui_header in
  let mine = layout_options () in
  (* An option mismatch is a miscompilation waiting to happen, not a warning:
     a unit built with --custard_monomorphize_types lays its types out
     differently from one built without, and the interface has no way to say
     so beyond this check. *)
  mine |> List.iter (fun (k, v) ->
    match List.tryFind (fun (k', _) -> k = k') h.uh_options with
    | Some (_, v') when v = v' -> ()
    | Some (_, v') ->
      bad fn [
        text (BU.fmt3 "It was built with --%s %s, but this run uses %s."
                k v' v);
        text "Layout decisions depend on that option, so the two cannot be mixed."
      ]
    | None ->
      bad fn [text (BU.fmt1 "It records no value for --%s." k)]);
  (* Section 115.  The unit's IR was extracted from these checked files, and
     nothing so far has looked at them again.  A `.cui` that outlived an edit
     to its own source therefore links silently, and the program gets the old
     implementation compiled against the new source's assumptions -- a
     miscompilation whose only symptom is the wrong answer at run time.

     The digest is the same one the checked-file machinery uses, so this
     costs a hash of files this run is about to read anyway.  A file that is
     no longer *there* is not an error: a unit may legitimately be shipped
     without the sources it was built from, and this run is then linking
     against a binary artifact and has nothing to compare.  It is only when
     the file is present and has changed that the interface is known stale. *)
  (* Section 117.4.  The recorded path is the producer's, and is absolute
     (section 116.3) so that it means the same thing from any directory on
     the machine that wrote it.  On another machine, or in another checkout,
     or once the `.cui' has been copied out of the build tree it was made in
     -- which is what a `.cui' is *for* -- it resolves to nothing, and the
     "shipped without its sources" branch takes itself, even when the
     consumer is compiling against a genuinely different version of that very
     source.  Absence was standing in for "this run has no copy of the file",
     and a path that has moved is not absent.

     So when the recorded path is gone, the file is looked for again under
     its own name on this run's include path, which is where the consumer's
     copy of a module it also builds from source will be.  Only a name that
     resolves to nothing anywhere is treated as shipped. *)
  h.uh_digests |> List.iter (fun (f, d) ->
    let found =
      if FStarC.Filepath.file_exists f then Some f
      else FStarC.Find.find_file (FStarC.Filepath.basename f) in
    match found with
    | Some g when U.digest_of_file g <> d ->
      bad fn [
        text (BU.fmt1 "It was built from a different version of %s."
                (if g = f then f else BU.fmt2 "%s (found here as %s)" f g));
        text "Rebuild the unit."
      ]
    | _ -> ());
  i

(** {1 Dumping} *)

let type_info_to_string (ti:type_info) : ML string =
  let l =
    match ti.ti_layout with
    | L_erased     -> "erased"
    | L_newtype nt -> BU.fmt1 "newtype(%s)" nt.nt_field
    | L_struct cls -> BU.fmt1 "struct(%s ctors)" (show (List.length cls))
    | L_abbrev _   -> "abbrev"
    | L_opaque     -> "opaque"
  in
  if ti.ti_erased then l ^ ", erased" else l

let entry_to_string (e:entry) : ML string =
  let what =
    match e.ue_decl with
    | DType d ->
      BU.fmt2 "type %s [%s]" (show d.dt_name)
        (match e.ue_type with
         | Some ti -> type_info_to_string ti
         | None    -> "?")
    | DLet d      -> BU.fmt1 "let %s"      (show d.dl_name)
    | DExternal d -> BU.fmt1 "external %s" (show d.dx_name)
    | DExn d      -> BU.fmt1 "exception %s" (show d.de_name)
    | DModule d   -> BU.fmt1 "module %s" (show d.dm_name)
  in
  BU.fmt3 "  %s\n    key: %s%s\n" what e.ue_key
    (match e.ue_home with Some m -> "\n    home: " ^ m | None -> "")

let iface_to_string (i:iface) : ML string =
  let h = i.ui_header in
  let opt (label:string) (v:option string) : string =
    match v with Some f -> "\n  " ^ label ^ ": " ^ f | None -> "" in
  BU.fmt4 "unit %s (format %s, backend %s)%s"
    h.uh_name (show h.uh_version) h.uh_backend
    (opt "header" h.uh_header ^ opt "init" h.uh_init ^
     (if h.uh_static_header then "\n  static-header: true" else "") ^ "\n" ^
     String.concat "" (h.uh_c_names |> List.map (fun (n, c) ->
       BU.fmt2 "  C name: %s = %s\n" n c)) ^
     BU.fmt3 "  options: %s\n  %s checked files\n\n%s"
       (String.concat ", " (h.uh_options |> List.map (fun (k, v) -> k ^ "=" ^ v)))
       (show (List.length h.uh_digests))
       (String.concat "" (i.ui_entries |> List.map entry_to_string) ^
        String.concat "" (i.ui_foreign |> List.map (fun b ->
          "  foreign binding " ^ b.uf_key ^ "\n" ^
          "    target: " ^ (match b.uf_decl.dx_target with Some t -> t | None -> "<default>") ^ "\n" ^
          "    header: " ^ (match b.uf_decl.dx_header with Some h -> h | None -> "<declaration>") ^ "\n"))))

(** {1 The index} *)

(* What a linked unit is, beyond the entries it contributed.  Kept in
   [--custard_link] order because section 42.3's [main] calls the
   initializers in that order, and a hash table has no order to offer. *)
type unit_ref = {
  ur_name:   string;
  ur_header: option string;
  ur_init:   option string;
  ur_no_prefix: list string;
  ur_c_names: list (string & string);
}

(* [string & entry]: the unit an entry came from, kept alongside it so a
   backend can qualify the name without a second lookup. *)
type links = {
  lk_tbl:   HashTable.t string (string & entry);
  lk_foreign: HashTable.t string (string & foreign_binding);
  lk_units: list unit_ref;   (* in --custard_link order *)
  lk_mono:  list (string & name & list cty & name);
  (* The type declarations, by the name they were emitted under. *)
  lk_types: HashTable.t string (string & entry);
}

let empty_links : links =
  { lk_tbl = HashTable.create 1; lk_foreign = HashTable.create 1; lk_units = []; lk_mono = [];
    lk_types = HashTable.create 1 }

let load_links (fns:list string) : ML links =
  let tbl : HashTable.t string (string & entry) = HashTable.create 1000 in
  let foreign : HashTable.t string (string & foreign_binding) = HashTable.create 100 in
  let c_names : HashTable.t string (string & string) = HashTable.create 100 in
  let types : HashTable.t string (string & entry) = HashTable.create 1000 in
  (* [List.map] rather than a reference, so that [lk_units] comes out in
     --custard_link order without a reversal to get wrong. *)
  let units = fns |> List.map (fun fn ->
    let i = read_iface fn in
    let u = i.ui_header.uh_name in
    i.ui_entries |> List.iter (fun e ->
      match HashTable.try_find tbl e.ue_key with
      (* Section 116.  Two units that both monomorphized [duo] at [uint32]
         agree by construction -- a consumer takes the names its linked units
         chose (see [ui_mono]), and the layouts were settled under the same
         [layout_options], which {!read_iface} has already checked.  So a
         second copy is not a conflict; the first one wins and the second
         unit's header defines the same [struct] under the same name, which
         is what an include guard is for.  The error below is about a
         *specialization*, where the two copies may genuinely differ. *)
      | Some _ when is_type_key e.ue_key -> ()
      | Some (u', _) when u' <> u ->
        (* Which unit a request resolves to would otherwise depend on the
           order of the --custard_link flags, and the two copies may well have
           different layouts.  Section 12.6 allows a specialization to be
           duplicated across *sibling* units; it does not allow both of them to
           be linked into the same program. *)
        bad fn [
          text (BU.fmt2 "Both %s and %s export a definition for the same \
                            specialization key." u' u);
          text (BU.fmt1 "The key is: %s" e.ue_key);
          text "Link only one of them, or merge the two units."
        ]
      | _ -> HashTable.add tbl e.ue_key (u, e));
    i.ui_entries |> List.iter (fun e ->
      match e.ue_decl with
      | DType dt ->
        let k = string_of_name dt.dt_name in
        if not (HashTable.mem types k) then HashTable.add types k (u, e)
      | _ -> ());
    i.ui_foreign |> List.iter (fun b ->
      match HashTable.try_find foreign b.uf_key with
      | Some (u', b') ->
        if not (same_signature b.uf_decl b'.uf_decl) ||
           b.uf_decl.dx_target <> b'.uf_decl.dx_target ||
           b.uf_decl.dx_header <> b'.uf_decl.dx_header ||
           b.uf_decl.dx_flags <> b'.uf_decl.dx_flags then
          bad fn [
            text (BU.fmt3 "Units %s and %s have conflicting foreign bindings for %s." u' u b.uf_key);
            text "Link order cannot select a foreign binding; rebuild with compatible bindings."
          ]
      | None -> HashTable.add foreign b.uf_key (u, b));
    i.ui_header.uh_c_names |> List.iter (fun (n, c) ->
      match HashTable.try_find c_names c with
      | Some (u', n') when u' <> u ->
        bad fn [
          text (BU.fmt3 "Static headers from %s and %s both define the C name `%s'." u' u c);
          text (BU.fmt2 "The definitions are %s and %s." n' n);
          text "Rebuild one unit with the other linked, or rename one of the definitions."
        ]
      | _ -> HashTable.add c_names c (u, n));
    { ur_name   = u;
      ur_header = i.ui_header.uh_header;
      ur_init   = i.ui_header.uh_init;
      ur_no_prefix = i.ui_header.uh_no_prefix;
      ur_c_names = i.ui_header.uh_c_names }, i.ui_mono) in
  if O.custard_dump_cui () && fns <> [] then
    BU.print1 "Custard: linked %s specializations.\n" (show (List.length (HashTable.keys tbl)));
  { lk_tbl = tbl; lk_foreign = foreign; lk_units = List.map fst units;
    lk_mono = List.collect snd units; lk_types = types }

let lookup (l:links) (k:string) : ML (option (string & entry)) =
  HashTable.try_find l.lk_tbl k

let lookup_type_name (l:links) (n:string) : ML (option (string & entry)) =
  HashTable.try_find l.lk_types n

let lookup_foreign (l:links) (k:string) : ML (option (string & foreign_binding)) =
  HashTable.try_find l.lk_foreign k

let is_empty (l:links) : ML bool = HashTable.keys l.lk_tbl = [] && Nil? l.lk_units

let link_homes (l:links) : ML (list string) =
  HashTable.fold l.lk_tbl (fun _ (_, e) acc ->
    match e.ue_home with
    | Some h -> if List.mem h acc then acc else h :: acc
    | None -> acc) []

(* A unit contributing no entry still contributes a header and an
   initializer: it may have exported nothing this run happened to request and
   still have globals that have to be set up. *)
let link_headers (l:links) : ML (list string) =
  l.lk_units |> List.collect (fun u ->
    match u.ur_header with Some h -> [h] | None -> [])

let link_inits (l:links) : ML (list string) =
  l.lk_units |> List.collect (fun u ->
    match u.ur_init with Some i -> [i] | None -> [])

let link_no_prefix (l:links) : ML (list string) =
  l.lk_units |> List.collect (fun u -> u.ur_no_prefix)

let link_decl_names (l:links) : ML (list name) =
  HashTable.fold l.lk_foreign (fun _ (_, b) acc -> b.uf_decl.dx_name :: acc)
    (HashTable.fold l.lk_tbl (fun _ (_, e) acc -> name_of_decl e.ue_decl :: acc) [])

let link_mono_names (l:links) : ML (list (string & name & list cty & name)) = l.lk_mono

let link_c_names (l:links) : ML (list (string & list (string & string))) =
  l.lk_units |> List.map (fun u -> (u.ur_name, u.ur_c_names))
