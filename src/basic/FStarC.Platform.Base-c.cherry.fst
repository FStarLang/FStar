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
module FStarC.Platform.Base

(* The Cherry implementation.  The C runtime is POSIX's, or Win32's
   (MinGW-w64, doc/ref/cherry.md, Windows). *)

open FStarC.Effect
module U32 = FStar.UInt32

(* In ulib/c/cherry.c: 1 on Windows, 0 elsewhere. *)
[@@custard_extern "cherry_os_type"]
private assume val c_os_type : unit -> U32.t

let system = if c_os_type () = 1ul then Win32 else Unix

(* In ulib/c/cherry.c: uname(2)'s sysname, which is what the uname command
   prints, or "Unix" (OCaml's Sys.os_type) if it fails; "Windows" on
   Windows. *)
[@@custard_extern "cherry_uname"]
private assume val c_uname : unit -> ML string

let kernel () = c_uname ()

(* In ulib/c/cherry.c, from the table the link defines (mk/cherry-exe.mk). *)
[@@custard_extern "cherry_build_info"]
private assume val c_build_info : string -> ML string

let build_info k = c_build_info k
