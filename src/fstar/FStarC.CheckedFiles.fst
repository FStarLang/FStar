(*
   Copyright 2008-2018 Microsoft Research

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

module FStarC.CheckedFiles
open FStarC.TypeChecker.Env
open FStarC.Syntax
open FStarC
open FStarC.Effect
module HashTable = FStarC.HashTable

open FStarC.Class.Show

(* Module abbreviations for the universal type-checker  *)
module Syntax  = FStarC.Syntax.Syntax
module TcEnv   = FStarC.TypeChecker.Env
module BU      = FStarC.Util
module Dep     = FStarC.Parser.Dep
open FStarC.SMTEncoding.Term
open FStarC.SMTEncoding.Env

let dbg = Debug.get_toggle "CheckedFiles"
[@@FStar.Attributes.custard_inline]
let debug (f:unit -> ML unit) : ML unit = if !dbg then f () else ()

(*
 * We write this version number to the cache files, and
 * detect when loading the cache that the version number is same
 *
 * Bumped whenever the format of checked files changes, see the container
 * format below and FStarC.Serialize.
 *)
let cache_version_number = 111

(*
 * Abbreviation for what we store in the checked files (stages as described below)
 *)
type checked_file_entry_stage1 =
{
  //cache version number
  version: int;

  //digest of this source file to check if parsing data is valid
  digest: string;

  //parsing data for this file
  parsing_data: Parser.Dep.parsing_data
}

//The persisted part of a tc_result. The SMT encoding's declarations are not
//included: they are written as a third value in the checked file so that they
//can be read on demand. Their index is small and is stored here, since it is
//needed as soon as the module is loaded.
type tc_result_stored =
{
  stored_checked_module: Syntax.modul;
  stored_mii: DsEnv.module_inclusion_info;
  stored_smt_index: list FStarC.SMTEncoding.Pruning.elt_summary;
  stored_smt_fvbs: list FStarC.SMTEncoding.Env.fvar_binding
}

type checked_file_entry_stage2 =
{
  //list of (file_name * digest) of direct dependences
  //file_name is name of the source file and
  //digest is that of the corresponding checked file
  //except when the entries are for the current .fst and .fsti,
  //digest is that of the source file
  deps_dig: list (string & string);

  //typechecking result, excluding the smt encoding
  tc_res: tc_result_stored
}

open FStarC.Serialize
open FStarC.Syntax.Serialize
open FStarC.SMTEncoding.Serialize

exception IncorrectVersion

instance _ : serializable checked_file_entry_stage1 = {
  ser = (fun w e ->
    ser w e.version;
    ser w e.digest;
    ser w e.parsing_data);
  deser = (fun r ->
    let version : int = deser r in
    if version <> cache_version_number then raise IncorrectVersion;
    let digest : string = deser r in
    let parsing_data : Parser.Dep.parsing_data = deser r in
    { version; digest; parsing_data });
}

instance _ : serializable tc_result_stored = {
  ser = (fun w e ->
    ser w e.stored_checked_module;
    ser w e.stored_mii;
    ser w e.stored_smt_index;
    ser w e.stored_smt_fvbs);
  deser = (fun r ->
    let stored_checked_module : Syntax.modul = deser r in
    let stored_mii : DsEnv.module_inclusion_info = deser r in
    let stored_smt_index : list FStarC.SMTEncoding.Pruning.elt_summary = deser r in
    let stored_smt_fvbs : list fvar_binding = deser r in
    { stored_checked_module; stored_mii; stored_smt_index; stored_smt_fvbs });
}

instance _ : serializable checked_file_entry_stage2 = {
  ser = (fun w e ->
    ser w e.deps_dig;
    ser w e.tc_res);
  deser = (fun r ->
    let deps_dig : list (string & string) = deser r in
    let tc_res : tc_result_stored = deser r in
    { deps_dig; tc_res });
}

(*
 * Local cache for checked files contents
 * Note that a checked file could have valid parsing data but stale tc data
 *)

(*
 * Cache files could be loaded in two steps
 *
 * Initially the dependence analysis is just interested in the parsing data
 *   and till that point we don't have the dependences sorted out, because of
 *   which we can't check the validity of tc data (since we need to check hashes
 *   of direct dependences etc.)
 *
 * So in this step, we read the checked file and mark the validity if tc data as Unknown
 *
 * Later on, we have figured the complete dependence graph, and want to load
 *   the tc data
 *
 *  At that point, the cache is updated to either Valid or Invalid w.r.t. the tc data
 *)
type tc_result_t =
  | Unknown of string  //digest of the checked file; validity of the tc data not yet determined
  | Invalid of string  //reason why this is invalid
  | Valid   of string  //digest of the checked file

instance _ : showable tc_result_t = {
  show = (function Unknown s -> "Unknown " ^ show s
                 | Invalid s -> "Invalid " ^ show s
                 | Valid   s -> "Valid " ^ show s);
}

(*
 * The cache of checked files
 *)
type cache_t =
  tc_result_t &  //tc data part

  //either: reason why this checked file is not valid for parsing data
  //or    : parsing_data
  either string Dep.parsing_data

//Internal cache
(*
 * The container format of checked files.
 *
 * A checked file holds three values, each written with FStarC.Serialize
 * (without sharing between them): the stage1 entry, the stage2 entry, and
 * the declarations of the module's SMT encoding.  They are preceded by a
 * fixed-size header of [header_size] ASCII bytes: the digest of the values
 * (32 hex digits), then their byte lengths (16 decimal digits each).
 *
 * Storing the digest in the file means readers do not have to hash the
 * (large) contents to obtain the file's content identity, which is what
 * dependents record in their [deps_dig].  The lengths allow reading the
 * first value alone (for dependency analysis), or the third one alone (the
 * SMT encoding, which is read on demand).
 *)
let header_size = 80

let pad16 (n:int) : ML string =
  let s = string_of_int n in
  String.make (16 - String.length s) '0' ^ s

let blen (s:string) : int = FStarC.SmallInt.to_int (String.byte_length s)

(* Reads a value spanning [len] bytes of [s] from [off]. *)
let deser_at (#a:Type) {| FStarC.Serialize.serializable a |} (s:string) (off len:int) : ML a =
  let r = FStarC.Serialize.reader_create s (FStarC.SmallInt.of_int off) in
  let x : a = FStarC.Serialize.deser r in
  if FStarC.SmallInt.to_int (FStarC.ByteBuffer.reader_pos (FStarC.Serialize.raw_reader r)) <> off + len
  then FStarC.Serialize.malformed "length mismatch";
  x

(* The digest and the lengths of the three values. *)
let read_header (fn:string) : ML (option (string & int & int & int)) =
  let h = BU.file_get_range fn 0 header_size in
  if blen h <> header_size then None else
  let num (i:int) = BU.safe_int_of_string (String.substring h (32 + 16 * i) 16) in
  match num 0, num 1, num 2 with
  | Some l1, Some l2, Some l3 -> Some (String.substring h 0 32, l1, l2, l3)
  | _ -> None

(* [None] if the file does not exist or is malformed. *)
let try_load (#a:Type) (fn:string) (f:string & int & int & int -> ML a) : ML (option a) =
  try
    match read_header fn with
    | Some h -> Some (f h)
    | None -> None
  with
  | _ -> None

let load_stage1 (fn:string) : ML (option (either string (string & checked_file_entry_stage1))) =
  try_load fn (fun (dig, l1, _, _) ->
    let s = BU.file_get_range fn header_size l1 in
    try Inr (dig, deser_at s 0 l1) with
    | IncorrectVersion -> Inl (Format.fmt1 "checked file %s has incorrect version" fn))

let load_stages (fn:string)
  : ML (option (string & checked_file_entry_stage1 & checked_file_entry_stage2)) =
  try_load fn (fun (dig, l1, l2, _) ->
    let s = BU.file_get_range fn header_size (l1 + l2) in
    let s1 : checked_file_entry_stage1 = deser_at s 0 l1 in
    let s2 : checked_file_entry_stage2 = deser_at s l1 l2 in
    (dig, s1, s2))

let load_smt_decls (fn:string) : ML (option decls_t) =
  try_load fn (fun (_, l1, l2, l3) ->
    let s = BU.file_get_range fn (header_size + l1 + l2) l3 in
    (deser_at s 0 l3 <: decls_t))

(* Returns the digest. *)
let save_checked_file (fn:string)
  (stage1:checked_file_entry_stage1)
  (stage2:checked_file_entry_stage2)
  (smt_decls:decls_t)
  : ML string =
  let b1 = FStarC.Serialize.serialize stage1 in
  let b2 = FStarC.Serialize.serialize stage2 in
  let b3 = FStarC.Serialize.serialize smt_decls in
  (* A Merkle-style digest of the two halves. *)
  let dig = BU.digest_of_string (BU.digest_of_string (b1 ^ b2) ^ BU.digest_of_string b3) in
  let contents = dig ^ pad16 (blen b1) ^ pad16 (blen b2) ^ pad16 (blen b3) ^ b1 ^ b2 ^ b3 in
  if blen dig <> 32 then failwith "save_checked_file: unexpected digest length";
  (try BU.write_file_atomic fn contents
   with
   (* The atomic write leaves [fn] untouched on failure, but an older, now
      stale, file may still be there: get rid of it. *)
   | e -> (try BU.delete_file fn with _ -> ()); raise e);
  dig

let mcache : HashTable.t string cache_t = HashTable.create 50
let add_and_return checked_fn elt = 
  HashTable.add mcache checked_fn elt; elt
let try_find_in_cache checked_fn = HashTable.try_find mcache checked_fn
let dump_cache_keys tag = 
  if !dbg then Format.print2 "(%s) Cache contains %s\n" tag (show (HashTable.keys mcache))
 

(* [digest_of_file] memoizes a path for the life of the process.
   The IDE can see disk edits between two reads of the same path. *)
let source_digests : ref (option (HashTable.t string string)) = mk_ref None

let with_source_digest_cache load =
  let saved = !source_digests in
  source_digests := Some (HashTable.create 40);
  BU.finally (fun () -> source_digests := saved) load

let source_digest fn =
  match Parser.Frontend.read_vfs_entry fn with
  | Some (_, contents) -> BU.digest_of_string contents
  | None ->
    let read (f:string -> ML string) =
      try f fn with
      | BU.SigInt -> raise BU.SigInt
      | e ->
        if Filepath.file_exists fn then raise e
        else Errors.raise_error0 Errors.Fatal_UnableToReadFile
               (Format.fmt1 "Unable to read file %s" fn)
    in
    let fresh () = BU.digest_of_string (read BU.file_get_contents) in
    match !source_digests with
    | None -> if Options.ide () then fresh () else read BU.digest_of_file
    | Some cache ->
      match HashTable.try_find cache fn with
      | Some digest -> digest
      | None ->
        let digest = fresh () in
        HashTable.add cache fn digest;
        digest

(* Refresh the parsing data after edits. Preserve validation of the same
   checked file so that its clients can still use its digest. *)
let load_checked_file (fn:string) (checked_fn:string) : ML cache_t =
  debug (fun _ ->
      Format.print1
        "Trying to load checked file result %s\n"
        checked_fn);
  let cached = try_find_in_cache checked_fn in
  match cached with
  | Some entry when not (Options.ide ()) && None? (Parser.Frontend.read_vfs_entry fn) -> entry
  | _ ->
    let add_and_return = add_and_return checked_fn in
    if not (Filepath.file_exists checked_fn)
    then let msg = Format.fmt1 "checked file %s does not exist" checked_fn in
         add_and_return (Invalid msg, Inl msg)
    else let entry = load_stage1 checked_fn in
         match entry with
         | None ->
           let msg = Format.fmt1 "checked file %s is corrupt" checked_fn in
           add_and_return (Invalid msg, Inl msg)
         | Some (Inl msg) -> add_and_return (Invalid msg, Inl msg)
         | Some (Inr (checked_digest, x)) ->
           let current_digest = source_digest fn in
           if x.digest <> current_digest
           then begin
             debug (fun _ ->
               Format.print4 "Checked file %s is stale since incorrect digest of %s, \
                 expected: %s, found: %s\n"
                 checked_fn fn current_digest x.digest);
             let msg = Format.fmt2 "checked file %s is stale (digest mismatch for %s)" checked_fn fn in
             add_and_return (Invalid msg, Inl msg)
           end
           else
             let state = match cached with
               | Some (Valid d, _) when d = checked_digest -> Valid d
               | _ -> Unknown checked_digest
             in
             add_and_return (state, Inr x.parsing_data)

(* Module keys are lowercase. Keep these entries distinct from modules
   named Source or Interface when checking [--already_cached]. *)
let source_key = "@source"
let interface_key = "@interface"

let hash_dependences (deps:Dep.deps) (fn:string) (deps_of_fn:list string): ML (either string (list (string & string))) =
  Stats.record "hash_dependences" fun () ->
  let fn =
    match Find.find_file fn with
    | Some fn -> fn
    | _ -> fn
  in
  let module_name = Dep.lowercase_module_name fn in
  (* Reordering includes can change a binding without changing binary_deps. *)
  let source_hash f =
    match Dep.source_deps deps f with
    | [] -> source_digest f
    | sources -> BU.digest_of_string (String.concat "" (List.map source_digest (f :: sources)))
  in
  let interface_source_file_name =
    if Dep.is_implementation fn
    then Dep.interface_of deps (Dep.module_key_of_file fn)
    else None
  in
  let binary_deps = deps_of_fn
    |> List.filter (fun fn ->
         not (Dep.is_interface fn &&
              Dep.lowercase_module_name fn = module_name)) in
  let binary_deps =
    match interface_source_file_name with
    | None -> binary_deps
    | Some iface ->
      let covered f =
        List.existsb (fun other ->
          other = f || (Dep.is_interface f && Dep.is_implementation other &&
                        Dep.lowercase_module_name f = Dep.lowercase_module_name other)) binary_deps
      in
      List.append binary_deps (Dep.deps_of deps iface |> List.filter (fun f -> not (covered f)))
  in
  let binary_deps =
    FStarC.List.sortWith
      (fun fn1 fn2 ->
       String.compare (Dep.lowercase_module_name fn1)
                      (Dep.lowercase_module_name fn2))
    binary_deps in
  (* The implementation's checked file records the digest of its interface's
     source. The two files may use different members of one re-export.
     Include both sets of dependencies. A friend implementation also
     covers its interface. *)
  let maybe_add_iface_hash out =
    match interface_source_file_name with
    | None -> Inr ((source_key, source_hash fn)::out)
    | Some iface ->
      let iface =
        match Find.find_file iface with
        | Some f -> f
        | None -> iface
      in
      Inr ((source_key, source_hash fn)::(interface_key, source_hash iface)::out)
  in

  let rec hash_deps out (l:list string) : ML (either string (list (string & string))) = match l with
  | [] -> maybe_add_iface_hash out
  | fn::deps ->
    let cache_fn = Dep.cache_file_name fn in
    (*
     * It is crucial to get the digest of fn from cache, rather than computing it directly
     * See #1668
     *)
    let digest =
      match try_find_in_cache cache_fn with
      | None ->
        let msg = Format.fmt2 "For dependency %s, cache file %s is not loaded" fn cache_fn in
        debug (fun _ -> Format.print1 "%s\n" msg);
        Inl msg
      | Some (Invalid msg, _) -> Inl msg
      | Some (Valid dig, _)   -> Inr dig
      (* The IDE can keep a loaded module while a new scan refreshes
         its cache entry. Its clients must then be checked again. *)
      | Some (Unknown _, _) when Options.ide () ->
        Inl (Format.fmt1 "cache file %s has not been validated" cache_fn)
      | Some (Unknown _, _)   ->
        failwith (Format.fmt2
                    "Impossible: unknown entry in the cache for dependence %s of module %s"
                    fn module_name)
    in
    match digest with
    | Inl msg -> Inl msg
    | Inr dig ->
      let mn = Dep.lowercase_module_name fn in
      hash_deps ((mn, dig) :: out) deps
  in
  hash_deps [] binary_deps


(* Reads the declarations of the SMT encoding of [checked_fn] -- the third value
   in the file -- and memoizes the result, so that they are read at most once
   even if the thunk is forced repeatedly. *)
let smt_decls_thunk (checked_fn:string) : ML (unit -> ML decls_t) =
  let memo : ref (option decls_t) = mk_ref None in
  fun () ->
    match !memo with
    | Some d -> d
    | None ->
      let d =
        match load_smt_decls checked_fn with
        | Some d -> d
        | None ->
          failwith (Format.fmt1 "Could not read the SMT encoding from checked file %s" checked_fn)
      in
      memo := Some d;
      d

let tc_result_of_stored (checked_fn:string) (s:tc_result_stored) : ML tc_result =
  { checked_module = s.stored_checked_module;
    mii = s.stored_mii;
    smt_encoding = { me_index = s.stored_smt_index;
                     me_fvbs = s.stored_smt_fvbs;
                     me_decls = smt_decls_thunk checked_fn };
    tc_time = 0;
    extraction_time = 0 }

let load_tc_result (checked_fn:string) : ML (option (list (string & string) & tc_result)) =
  let entry : option (string & checked_file_entry_stage1 & checked_file_entry_stage2) =
    load_stages checked_fn
  in
  match entry with
  | Some ((_,_,s2)) -> Some (s2.deps_dig, tc_result_of_stored checked_fn s2.tc_res)
  | _ -> None

(*
 * Second step for loading checked files, validates the tc data
 * Either the reason why tc_result is invalid
 *   or tc_result
 *)
let load_checked_file_with_tc_result
  (deps:Dep.deps)
  (fn:string)
  (checked_fn:string)
  : ML (either string tc_result)
=
  debug (fun _ -> Format.print1 "Trying to load checked file with tc result %s\n" checked_fn);

  (* The first phase of the load only reads the head of the checked file. A
     concurrent fstar.exe sharing this --cache_dir may replace the file in
     between the two phases, in which case reading the rest of it fails. That
     is not an internal error: just record the entry as invalid, so that the
     caller rechecks the module. *)
  let vanished () : ML (either string tc_result) =
    let msg = Format.fmt1 "checked file %s changed while it was being read" checked_fn in
    let _ = add_and_return checked_fn (Invalid msg, Inl msg) in
    Inl msg
  in

  let elt = load_checked_file fn checked_fn in  //first step, in case some client calls it directly
  match elt with
  | Invalid msg, _ -> Inl msg
  (* An IDE edit can change the export selected by a previous lookup
     while the importing file stays unchanged. Check the inputs again. *)
  | Valid _, _ when not (Options.ide ()) -> (
    match load_tc_result checked_fn with
    | None -> vanished ()
    | Some (_, tc_result) -> Inr tc_result
  )
  | Valid checked_digest, parsing_data
  | Unknown checked_digest, parsing_data ->
    match hash_dependences deps fn (Dep.deps_of deps fn) with
    | Inl msg ->
      let elt = (Invalid msg, parsing_data) in
      let _ = add_and_return checked_fn elt in
      Inl msg
    | Inr deps_dig' ->
    match load_tc_result checked_fn with
    | None -> vanished ()
    | Some (deps_dig, tc_result) ->
      let module_name = fn |> Dep.module_name_of_file in
      let inputs = List.filter (fun (name, _) -> name = source_key || name = interface_key) in
      if deps_dig = deps_dig'
      || (Options.should_be_already_cached module_name && inputs deps_dig = inputs deps_dig')
      then begin
        //mark the tc data of the file as valid
        let elt = (Valid checked_digest, parsing_data) in
        let _ = add_and_return checked_fn elt in
        (*
         * if there exists an interface for it, mark that too as valid
         * this is specially needed for extraction, which reads implementations
         * across interfaces
         * for example, consider a scenario:
         * A.fst -> B.fsti -> Prims.fst
         *            ^      ^
         *            |     /
         *             B.fst
         *
         * when all the checked files are present and F* is invoked to extract A
         * during parsing, all checked files are loaded with tc data statemachine as Unknown
         * since extraction looks through interfaces, the client
         * then loads B.fst.checked BUT NOT B.fsti.checked
         * this advances the state machine for B.fst, but not for B.fsti
         * so when client loads A.fst.checked, B.fsti -- a dependence of A -- is still in Unknown
         * following code relies on the invariant that:
         * validity of implementaton tc data implies validity of iface tc data
         *
         * an alternative is to not do this, but in hash_dependences, if some dependence
         * is in Unknown state, it could call load_checked_file_with_tc_result
         *)
        let validate_iface_cache () =
          let iface = fn |> Dep.module_key_of_file |> Dep.interface_of deps in
          match iface with
          | None -> ()
          | Some iface ->
            try
              let iface_checked_fn = iface |> Dep.cache_file_name in
              match try_find_in_cache iface_checked_fn with
              | Some (Unknown iface_digest, parsing_data) ->
                let _ = add_and_return iface_checked_fn (Valid iface_digest, parsing_data) in
                ()
              | _ -> ()
            with
              | _ -> ()
        in
        validate_iface_cache ();
        Inr tc_result
      end
      else begin
        debug (fun _ ->
          Format.print4 "FAILING to load.\nHashes computed (%s):\n%s\n\nHashes read (%s):\n%s\n"
            (show (List.length deps_dig'))
            (FStarC.Parser.Dep.print_digest deps_dig')
            (show (List.length deps_dig))
            (FStarC.Parser.Dep.print_digest deps_dig);
          if List.length deps_dig = List.length deps_dig'
          then List.iter2 (fun (x,y) (x', y') ->
                 if x<>x' || y<>y'
                 then Format.print2 "Differ at: Expected %s\n Got %s\n"
                                (FStarC.Parser.Dep.print_digest [(x,y)])
                                (FStarC.Parser.Dep.print_digest [(x',y')])) deps_dig deps_dig'
        );
        let msg =
          Format.fmt1
            "checked file %s is stale (dependence hash mismatch, use --debug CheckedFiles for more details)"
            checked_fn
        in
        let elt = (Invalid msg, Inl msg) in
        let _ = add_and_return checked_fn elt in
        Inl msg
      end


let load_parsing_data_from_cache file_name : ML (option Parser.Dep.parsing_data) =
  (*
   * the code below suppresses the already_cached assertion failure
   * following is the reason for it:
   *
   * consider a scenario:
   * A.fst -> B.fsti -> Prims.fst
   *            ^      ^
   *            |     /
   *             B.fst
   *
   * the dependence analysis marks B.fsti as a dependence of A.fst
   * so when we use the makefiles to build this,
   *   makefile could first build prims, then B.fsti, and then tried to build A.fst
   *   with: fstar.exe A.fst already_cached '* -A'
   * now F* starts to build the dependence graph for A
   * it sees that A depends on B, so it reads the parsing data
   *   of B.fsti from its existing checked file
   * however, the dependence analysis ALSO reads B.fst so as to detect cycles
   * and calls load_parsing_data_from_cache_file with B.fst
   * clearly until this point, B.fst has not been checked and so its checked file doesn't exist
   * so cache_file_name raises an exception since B is in the already_cached list
   *
   * suppressing the exception here is not too bad since this exception is raised at other places
   *   e.g. when loading the checked file for typechecking purposes
   *
   * another way to handle this kind of thing would be to NOT load B.fst for cycle detection,
   *   rather provide a separate F* command --detect_cycles --alredy_cached '*' that builds
   *   can invoke in the end for cycle detection
   *)
  Errors.with_ctx ("While loading parsing data from " ^ file_name) (fun () ->
  let cache_file =
    try
     Parser.Dep.cache_file_name file_name |> Some
    with _ -> None
  in
  match cache_file with
  | None -> None
  | Some cache_file ->
    match load_checked_file file_name cache_file with
    | _, Inl msg  -> None
    | _, Inr data -> Some data
  )

(* The reason the most recent load failed, kept whether or not it was
   reported.  {!load_module_from_cache_internal} suppresses the warning for a
   module the user named on the command line, on the grounds that rechecking
   it is what was asked for --- but the caller under [--codegen] with
   cross-module inlining does not recheck, it raises, and the reason is then
   the only thing that identifies which dependence went stale. *)
let last_failure : ref (option string) = mk_ref None

let load_module_from_cache_internal =
  //this is only used for supressing more than one cache invalid warnings
  let already_failed = mk_ref false in
  fun (try_load:bool) deps fn -> Errors.with_ctx ("While loading module from file " ^ fn) (fun () ->
    let load_it fn () =
      let cache_file = Dep.cache_file_name fn in
      let fail msg cache_file =
        (* Remembered whether or not it is reported: the caller that raises
           rather than rechecking has no other way to say what went stale.
           See {!last_load_failure}. *)
        last_failure := Some (Format.fmt2 "%s is not usable since %s"
                                cache_file msg);
        //Don't feel too bad if fn is the file on the command line
        //Also suppress the warning if already given to avoid a deluge
        let suppress_warning = try_load || Options.should_check (Dep.module_name_of_file fn) || !already_failed in
        if not suppress_warning || !dbg then begin
          already_failed := true;
          FStarC.Errors.log_issue (Range.mk_range (Find.source_file_name fn) (Range.mk_pos 0 0) (Range.mk_pos 0 0))
            Errors.Warning_CachedFile [Errors.text (Format.fmt3
               "Unable to load %s since %s; will recheck %s (suppressing this warning for further modules)"
               cache_file msg fn)
          ]
        end
      in
      match load_checked_file_with_tc_result
              deps
              fn
              cache_file with
      | Inl msg -> fail msg cache_file; None
      | Inr tc_result ->
        debug (fun _ ->
          Format.print1 "Successfully loaded module from checked file %s\n" cache_file);
        Some tc_result
      (* | _ -> failwith "load_checked_file_tc_result must have an Invalid or Valid entry" *)
    in

    (*
     * AR: cf. #1919, A.fst.checked implicitly depends on A.fsti.checked
     *       and thus, transitively on the dependencies of A.fsti.checked
     *     the dependency on A.fsti.checked is unusual in the sense that
     *       tcenv is not populated with its contents
     *     that happens via interleaving later
     *     this is just to make sure that we correctly track the dependence of A.fst
     *       on the dependences of A.fsti
     *)

    let load_with_profiling fn = Profiling.profile
      (load_it fn)
      None
      "FStarC.CheckedFiles" in

    let i_fn_opt = Dep.interface_of
      deps
      (Dep.module_key_of_file fn) in

    if Dep.is_implementation fn
    && (i_fn_opt |> Some?)
    then let i_fn = i_fn_opt |> Option.must in
         let i_tc = load_with_profiling i_fn in
         match i_tc with
         | None -> None
         | Some _ -> load_with_profiling fn
           
    else load_with_profiling fn
  )

//This functions checks if the checked file for fn exists
//and if so, whether all its dependences are also checked
//and the hashes are all valid.
//It is used in fly_deps mode when starting up the batch mode
//compiler---if the checked files are all valid, no need to
//check anything again, just load them and go.
let scan_deps_and_check_cache_validity fn : ML (option (list string & Dep.deps)) =
  Dep.with_fly_deps_disabled fun _ ->
  //do it with fly deps disabled so that we compute the full dep graph at once
  let checked_fn = Dep.cache_file_name fn in
  match Find.find_file checked_fn with
  | None -> None //checked files does not exists
  | Some checked_fn ->
    let filenames, dep_graph = 
      FStarC.Parser.Dep.with_fly_deps_disabled
        (fun _ ->
          FStarC.Dependencies.find_deps_if_needed [fn] load_parsing_data_from_cache)
    in
    let rec try_load_all fns : ML (option (list string & Dep.deps)) =
      match fns with
      | [] ->
        Some (filenames, dep_graph)
      | fn::rest ->
        match load_module_from_cache_internal false dep_graph fn with
        | None -> None
        | Some tcres -> try_load_all rest
    in
    try_load_all filenames
 
let load_module_from_cache env fn : ML (option tc_result) =
  load_module_from_cache_internal false (TcEnv.dep_graph env) fn

let is_validated_in_cache fn : ML bool =
  match try_find_in_cache (Dep.cache_file_name fn) with
  | Some (Valid _, _) -> true
  | _ -> false

let last_load_failure () : ML (option string) = !last_failure

(*
 * Just to make sure data has the right type
 *)
let store_values_to_cache
    (cache_file:string)
    (stage1:checked_file_entry_stage1)
    (stage2:checked_file_entry_stage2)
    (smt_decls:decls_t)
    :ML string =
  Errors.with_ctx ("While writing checked file " ^ cache_file) (fun () ->
    save_checked_file cache_file stage1 stage2 smt_decls)

instance _ : showable Dep.parsing_data = {
  show = Dep.str_of_parsing_data
}

let store_module_to_cache env fn parsing_data_and_direct_deps tc_result : ML unit =
  if Options.cache_checked_modules()
  && not (Options.cache_off())
  then begin
    debug (fun () -> 
      Format.print2 "Storing checked file for %s with %s dependences\n"
        fn (show parsing_data_and_direct_deps)
    );
    if Dep.fly_deps_enabled () then (
      //populate the cache with the interface file, if it exists
      //otherwise dependence hashing will fail
      let i_fn_opt = Dep.interface_of
          (TcEnv.dep_graph env)
          (Dep.module_key_of_file fn) in
      match i_fn_opt with
      | None -> ()
      | Some iface ->
        debug (fun () -> 
          Format.print1 "Tryng to load interface %s from cache before storing\n"
            iface
        );

        ignore <| load_module_from_cache_internal true (TcEnv.dep_graph env) iface
    );
    let cache_file =
      match Options.output_to () with
      | Some fn -> fn
      (* Note: ^ in this case, main guarantees we were called on a single file, or
         we would clobber previously-written checked files. *)
      | None -> FStarC.Parser.Dep.cache_file_name fn
    in
    (* Never overwrite a checked file that is already there and valid. A module
       can have more than one valid encoding of its checked file: checking
       [M.fst] reveals the implementations of the modules it befriends, so the
       sigelts recorded for [M.fsti] then point at those implementations rather
       than at their interfaces, even though the dependence hashes are the same.
       Rewriting a valid [M.fsti.checked] as a side effect of the [M.fst] job
       silently invalidates every module that was already checked against the
       file we are about to clobber. See #4399. *)
    let already_valid =
      None? (Options.output_to ())
      && not (Options.force ())
      && (match try_find_in_cache cache_file with
          | Some (Valid _, _) -> true
          | _ -> false)
    in
    if already_valid then
      debug (fun () ->
        Format.print1 "Not rewriting checked file %s: it is already present and valid\n"
          cache_file)
    else
    let parsing_data, deps_of_fn = parsing_data_and_direct_deps in
    let digest = hash_dependences (TcEnv.dep_graph env) fn deps_of_fn in
    match digest with
    | Inr hashes ->
      let stage1 = {version=cache_version_number; digest=(source_digest fn); parsing_data=parsing_data} in
      let stored = {stored_checked_module=tc_result.checked_module;
                    stored_mii=tc_result.mii;
                    stored_smt_index=tc_result.smt_encoding.me_index;
                    stored_smt_fvbs=tc_result.smt_encoding.me_fvbs} in
      let stage2 = {deps_dig=hashes; tc_res=stored} in
      let checked_digest = store_values_to_cache cache_file stage1 stage2 (tc_result.smt_encoding.me_decls ()) in
      (* Record the digest we just wrote, so that dependents of this module can
         use it without having to read the file back. *)
      ignore <| add_and_return cache_file (Valid checked_digest, Inr parsing_data)
    | Inl msg ->
      let open FStarC.Errors in
      let open FStarC.Errors.Msg in
      let open FStarC.Pprint in
      debug (fun _ ->
          Format.print2 "FAILING to store cache file for %s, with deps %s\n"
            fn (show deps_of_fn));

      log_issue (FStarC.Range.mk_range (Find.source_file_name fn) (FStarC.Range.mk_pos 0 0)
                                 (FStarC.Range.mk_pos 0 0))
        Errors.Warning_FileNotWritten [
          text <| Format.fmt1 "Checked file %s was not written." cache_file;
          prefix 2 1 (doc_of_string "Reason:") (text msg)
      ]
  end

let unsafe_raw_load_checked_file (checked_fn:string) : ML (option (FStarC.Parser.Dep.parsing_data & list string & tc_result))
  = let entry : option (string & checked_file_entry_stage1 & checked_file_entry_stage2) =
      load_stages checked_fn
    in
    match entry with
     | Some ((_,s1,s2)) ->
       Some (s1.parsing_data, List.map fst s2.deps_dig, tc_result_of_stored checked_fn s2.tc_res)
     | _ -> None
