module ReflTypingExtendEnv

open FStar.Stubs.Reflection.Types
open FStar.Stubs.Reflection.V2.Data
module R  = FStar.Reflection.V2
module RT = FStar.Reflection.Typing

let t1 : term = R.pack_ln (Tv_Const C_True)
let t2 : term = R.pack_ln (Tv_Const C_False)

(* [RT.extend_env] must remember the sort, as [RT.lookup_bvar_extend_env]
   says; with the sort sealed, these two were provably equal. *)
[@@expect_failure [19]]
let extend_env_forgets_sort (g:env) (x:var) =
  FStar.Sealed.sealed_singl (FStar.Sealed.seal t1) (FStar.Sealed.seal t2);
  assert (RT.extend_env g x t1 == RT.extend_env g x t2)

let extend_env_lookup (g:env) (x:var) (t:term) =
  assert (RT.lookup_bvar (RT.extend_env g x t) x == Some t)
