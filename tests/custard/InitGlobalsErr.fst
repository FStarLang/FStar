module InitGlobalsErr
module U32 = FStar.UInt32

(* Issue #4796, section 139.  A library unit -- no generated [main] -- with a
   global that is assigned at run time: a record is never a C constant
   initializer.  Without --custard_init_globals this is error 401, naming
   [g]; with it, the unit declares and defines InitGlobalsErr_init_globals,
   and the hand-written driver that embeds the unit calls it. *)
noeq type pair = { a : U32.t; b : U32.t }

let compute (x:U32.t) : U32.t = U32.add_mod x 1ul

let g : pair = { a = compute 41ul; b = 2ul }

let get (x:U32.t) : U32.t = U32.add_mod g.a (U32.add_mod g.b x)
