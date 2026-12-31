module MonoThunk
open FStar.All
open FStar.IO
module U32 = FStar.UInt32

(* Section 3.1.  A specialization takes no [Mono] argument, so a definition
   none of whose binders is [Poly] became a *value* once specialized: its body
   ran once at initialization, or not at all, and the calls below vanished.
   Each call has to print, in order, between "begin" and "end". *)

let say ([@@@FStar.Attributes.monomorphize] n:U32.t) : ML unit =
  print_string ("say " ^ string_of_int (U32.v n) ^ "\n")

(* The last binder is an erased implicit, and the other one is [Mono]. *)
let say_erased ([@@@FStar.Attributes.monomorphize] n:U32.t)
               (#p:FStar.Ghost.erased bool) : ML unit =
  print_string ("say_erased " ^ string_of_int (U32.v n) ^ "\n")

class greeter = { greeting : string }
instance hello : greeter = { greeting = "hello" }

(* A dictionary is [Mono] by rule 2. *)
let greet {| g:greeter |} : ML unit =
  print_string (g.greeting ^ "\n")

(* A pure body evaluated once is the same value: it stays one. *)
let double ([@@@FStar.Attributes.monomorphize] n:U32.t) : U32.t =
  U32.add_mod n n

let main () : ML unit =
  print_string "begin\n";
  say 1ul;
  say_erased 2ul #(FStar.Ghost.hide true);
  greet #hello;
  say 1ul;
  greet #hello;
  print_string (string_of_int (U32.v (double 4ul)) ^ "\n");
  print_string "end\n"
