module InitGlobalsAlways
module U32 = FStar.UInt32

(* Section 139.  A unit whose only global is a C constant, so it has nothing
   to initialize at run time.  Under --custard_init_globals it still has an
   initializer, declared in its header, so that the code embedding it can
   call it without knowing whether it does anything. *)
let base : U32.t = 7ul

let add (x:U32.t) : U32.t = U32.add_mod base x
