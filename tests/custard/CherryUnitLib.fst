module CherryUnitLib
open FStar.All
open FStar.Dyn
module U32 = FStar.UInt32

(* The first of three Cherry units (CherryUnitMid links this one, and
   CherryUnitApp both), compiled the way the F* compiler and Pulse are: split,
   at monomorphized types.  What crosses the boundary is what the compiler
   hands Pulse: exceptions (some with payloads that are instances of
   polymorphic types), an external over an abbreviation, and values in a dyn.
   Linked together, the three must not define a symbol twice: an exception's
   info belongs to the unit declaring it, and each unit's any type has its
   own name. *)

exception Errs of list string
exception Located of (string & int)
exception Msg of string

let fail_list (s:string) : ML int = raise (Errs [s; "!"])
let fail_pair (s:string) (n:int) : ML int = raise (Located (s, n))
let fail_msg (s:string) : ML int = raise (Msg s)

(* A signature with a specialization in it: this unit's interface, which the
   units linking it must not warn about as theirs. *)
let names (s:string) : list string = [s; s]

type cell = ref int

[@@custard_extern "ext_cell_tag"; custard_c_header "CherryUnit_stubs.h"]
assume val cell_tag : cell -> ML U32.t

let tag_of (n:int) : ML U32.t = cell_tag (alloc n)

let wrap_int (n:int) : dyn = mkdyn n
let unwrap_int (d:dyn) : ML int =
  assume (dyn_has_ty d int);
  undyn d

(* A boxed type whose constructor holds a record payload of another counted
   type, as [FStarC.Syntax.Syntax.Tm_delayed] does.  A consumer that only
   ever sees [tm] still frees it, and so needs the payload's types too. *)
noeq type subs = { names: list string; depth: int }
noeq type tm =
  | Var of string
  | Delayed { body: tm; subs: subs }

let delayed (s:string) : tm = Delayed { body = Var s; subs = { names = [s; s]; depth = 1 } }
