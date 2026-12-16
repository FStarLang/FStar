module FStarC.Platform.Base

open FStarC.Effect

type sys =
  | Unix
  | Win32
  | Cygwin

val system : sys

(* Tries to read the output of the `uname` command. *)
val kernel : unit -> ML string

(* What the build recorded about this executable under [key], or "" if it
   recorded nothing there.  The Cherry build records "version", "platform",
   "compiler", "date" and "commit" (the [Options._version] and the rest), and
   "cc", the C compiler that built it.  The OCaml build sets the [Options]
   references from a generated module instead, and records nothing here. *)
val build_info : string -> ML string
