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
module FStarC.Filepath

(* The Cherry implementation.  The OCaml one uses Batteries' BatPathGen for
   paths, whose behaviour this follows: a path is absolute if it is empty or
   starts with '/', empty components are dropped, and normalizing it in a
   tree removes '.' components and resolves '..' ones lexically.  On Windows,
   as there, '\' separates components too, and a path is also absolute if it
   starts with a drive ("C:" alone or followed by a separator), which is then
   its root; the paths built use '/', which Win32 accepts. *)

open FStarC.Effect
module I = FStarC.SmallInt
module S = FStarC.String

(* In ulib/c/cherry.c. *)
[@@custard_extern "cherry_io_error"]
private assume val io_error : unit -> ML string
[@@custard_extern "cherry_basename"]
private assume val c_basename : string -> string
[@@custard_extern "cherry_dirname"]
private assume val c_dirname : string -> string
[@@custard_extern "cherry_getcwd"]
private assume val c_getcwd : unit -> ML string
[@@custard_extern "cherry_readdir"]
private assume val c_readdir : string -> ML string
[@@custard_extern "cherry_same_file"]
private assume val c_same_file : string -> string -> ML bool
[@@custard_extern "cherry_file_exists"]
private assume val c_file_exists : string -> bool
[@@custard_extern "cherry_is_directory"]
private assume val c_is_directory : string -> bool

(* 1 on Windows, 0 elsewhere (as FStarC.Platform.Base, which this does not
   depend on, so that tests/custard can extract it on its own). *)
[@@custard_extern "cherry_os_type"]
private assume val c_os_type : unit -> FStar.UInt32.t
private let windows : bool = c_os_type () = 1ul

(* Raises the error the last external recorded, if any. *)
private let check () : ML unit =
  let e = io_error () in
  if e <> "" then failwith e

(* What follows the last '.', and "" if there is none (where OCaml raises
   Not_found). *)
let get_file_extension fn =
  let rec last (l:list string) : string =
    match l with
    | [] | [_] -> ""
    | [_; x] -> x
    | _ :: l -> last l in
  last (S.split_on_string fn ".")

private
let is_sep (c:I.t) : bool =
  c = I.of_char '/' || (windows && c = I.of_char '\\')

private
let is_ascii_letter (c:I.t) : bool =
  I.((c >= of_char 'a' && c <= of_char 'z') || (c >= of_char 'A' && c <= of_char 'Z'))

(* Whether [s] starts with a drive, on Windows. *)
private
let has_drive (s:string) : bool =
  windows &&
  is_ascii_letter (S.byte_at s I.zero) &&
  S.byte_at s I.one = I.of_char ':' &&
  (let c = S.byte_at s (I.of_int 2) in c = I.of_int (-1) || is_sep c)

(* The root of an absolute path ("" for a separator, or a drive), and None
   for a relative one. *)
private
let root (s:string) : option string =
  if s = "" || is_sep (S.byte_at s I.zero) then Some ""
  else if has_drive s then Some (S.byte_substring s I.zero (I.of_int 2))
  else None

let is_path_absolute s = Some? (root s)

(* The components of a path after its root, without the empty ones. *)
private
let components (s:string) : list string =
  let s = if has_drive s then S.byte_substring s (I.of_int 2) (S.byte_length s) else s in
  let pieces = if windows then S.split ['/'; '\\'] s else S.split_on_string s "/" in
  List.Tot.filter (fun c -> c <> "") pieces

private
let path_to_string (root:option string) (cs:list string) : string =
  match root with
  | Some r -> r ^ "/" ^ S.concat "/" cs
  | None -> if Nil? cs then "." else S.concat "/" cs

(* An absolute [q] is the result on its own (where OCaml raises
   Invalid_argument). *)
let join_paths p q =
  match root q with
  | Some _ -> path_to_string (root q) (components q)
  | None -> path_to_string (root p) (List.Tot.append (components p) (components q))

let basename s = c_basename s

let dirname s = c_dirname s

let getcwd () =
  let s = c_getcwd () in
  check ();
  s

let readdir dir =
  let entries = c_readdir dir in
  check ();
  if entries = "" then []
  else S.split_on_string entries "\x00"

let paths_to_same_file f g =
  let r = c_same_file f g in
  check ();
  r

let file_exists f = c_file_exists f

let is_directory f = c_is_directory f

(* [rev_out] is the normalized prefix, reversed; it starts with a '..' only
   if all of it is.  A '..' above the root is the root, as in POSIX (where
   OCaml raises Malformed_path). *)
private
let rec normalize (absolute:bool) (rev_out cs:list string) : Tot (list string) (decreases cs) =
  match cs with
  | [] -> List.Tot.rev rev_out
  | "." :: cs -> normalize absolute rev_out cs
  | ".." :: cs ->
    (match rev_out with
     | c :: rev_out' when c <> ".." -> normalize absolute rev_out' cs
     | _ ->
       if absolute then normalize absolute rev_out cs
       else normalize absolute (".." :: rev_out) cs)
  | c :: cs -> normalize absolute (c :: rev_out) cs

let canonicalize s =
  let r = root s in
  path_to_string r (normalize (Some? r) [] (components s))

(* The cwd never changes during a run of F* (we never call chdir), so we
   cache it: normalize_file_path is called very often on relative paths. *)
private
let cwd_cache : ref (option string) = mk_ref None

private
let cached_getcwd () : ML string =
  match !cwd_cache with
  | Some cwd -> cwd
  | None ->
    let cwd = getcwd () in
    cwd_cache := Some cwd;
    cwd

let normalize_file_path s =
  if is_path_absolute s then canonicalize s
  else canonicalize (join_paths (cached_getcwd ()) s)
