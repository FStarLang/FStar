(*
   Copyright 2008-2014 Microsoft Research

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

module FStarC.TypeChecker.Cfg

open FStarC
open FStarC.Effect
open FStar.String
open FStarC.Const
open FStar.Char
open FStarC.Errors
open FStarC.Syntax
open FStarC.Syntax.Syntax
open FStarC.Syntax.Subst
open FStarC.Syntax.Util
open FStarC.TypeChecker
open FStarC.TypeChecker.Env
open FStarC.TypeChecker.Primops

open FStarC.Class.Show
open FStarC.Class.Deq

module S  = FStarC.Syntax.Syntax
module I  = FStarC.Ident

(* 176 bytes unboxed, and built by a fold over the steps of every
   normalizer call: boxed under Cherry, so that the fold updates one cell in
   place rather than copying the record in and out of each step. *)
[@@FStar.Attributes.cherry_boxed]
type fsteps = {
     beta : bool;
     iota : bool;
     zeta : bool;
     zeta_full : bool;
     weak : bool;
     hnf  : bool;
     primops : bool;
     unrepresentable_primops : bool;
     do_not_unfold_pure_lets : bool;
     unfold_until : option S.delta_depth;
     unfold_only  : option (list I.lid);
     unfold_once  : option (list I.lid);
     unfold_fully : option (list I.lid);
     unfold_attr  : option (list I.lid);
     unfold_qual  : option (list string);
     unfold_namespace: option (Path.forest string bool);
     dont_unfold_attr : option (list I.lid);
     pure_subterms_within_computations : bool;
     simplify : bool;
     erase_universes : bool;
     allow_unbound_universes : bool;
     reify_ : bool; // 'reify' is reserved
     compress_uvars : bool;
     no_full_norm : bool;
     check_no_uvars : bool;
     unmeta : bool;
     unascribe : bool;
     in_full_norm_request: bool;
     weakly_reduce_scrutinee:bool;
     nbe_step:bool;
     for_extraction:bool;
     unrefine:bool;
     default_univs_to_zero:bool; (* Default unresolved universe levels to zero *)
     tactics : bool;
     reduce_projections : bool;
}

instance val deq_fsteps : deq fsteps

val default_steps : fsteps
val fstep_add_one : step -> fsteps -> ML fsteps
val to_fsteps : list step -> ML fsteps

type debug_switches = {
    gen              : bool;
    top              : bool;
    cfg              : bool;
    primop           : bool;
    unfolding        : bool;
    b380             : bool;
    wpe              : bool;
    norm_delayed     : bool;
    print_normalized : bool;
    debug_nbe        : bool;
    erase_erasable_args: bool;
}

val no_debug_switches : debug_switches

(* A set of primitive steps, keyed by name. *)
type prim_step_set = FStarC.HashMap.t Ident.lident primitive_step

(* The weak values of top-level definitions computed so far by one
   normalization context, keyed by name and universe instantiation; the table
   is allocated when a definition is first looked up. They are only valid for the
   context's policy, possibly made weak; cfgs derived with another policy
   (e.g. [unfold_once] or a nested norm request) have none. *)
type global_values = ref (option (FStarC.HashTable.t string term))

(* Large and passed to every call of the normalizer: boxed under Cherry, so
   that passing it is passing a pointer. *)
[@@FStar.Attributes.cherry_boxed]
type cfg = {
     steps: fsteps;
     tcenv: Env.env;
     debug: debug_switches;
     delta_level: list Env.delta_level;  // Controls how much unfolding of definitions should be performed
     primitive_steps:prim_step_set;
     env_dependent_steps:Env.env -> Ident.lident -> ML (option primitive_step); // looked up when [primitive_steps] has no entry
     strong : bool;                       // under a binder
     memoize_lazy : bool;     (* What exactly is this? Seems to be always true now. *)
     normalize_pure_lets: bool;
     reifying : bool;
     compat_memo_ignore_cfg:bool; (* See #2155, #2161, #2986 *)
     global_values : option global_values; (* None if this policy unfolds no definitions *)
}

val simplification_steps : prim_step_set

instance val showable_cfg : showable cfg

val cfg_env: cfg -> Env.env

val find_prim_step: cfg -> fv -> ML (option primitive_step)
val is_prim_step: cfg -> fv -> ML bool

(* Is [fv] implemented by one of the built-in primitive steps, i.e. can the
   normalizer replace an application of it by its value?  Unlike
   [is_prim_step] this does not need a [cfg], so it can be consulted by the
   typechecker. *)
val is_built_in_primop: fv -> ML bool

val log : cfg -> (unit -> ML unit) -> ML unit
val log_top : cfg -> (unit -> ML unit) -> ML unit
val log_cfg : cfg -> (unit -> ML unit) -> ML unit
val log_primops : cfg -> (unit -> ML unit) -> ML unit
val log_unfolding : cfg -> (unit -> ML unit) -> ML unit
val log_nbe : cfg -> (unit -> ML unit) -> ML unit

(* Profiling primitive operators *)
val primop_time_reset : unit -> ML unit
val primop_time_count : string -> int -> ML unit
val primop_time_report : unit -> ML string

(* Signal that primitive steps changed, see [mk_cached_prim_steps]. *)
val invalidate_prim_steps : unit -> ML unit

val register_plugin : primitive_step -> ML unit
val register_extra_step : primitive_step -> ML unit

(* for debugging *)
val list_plugins : unit -> ML (list primitive_step)
val list_extra_steps : unit -> ML (list primitive_step)

(* The registered primitive steps, extended with (and overridden by) the
   given ones. *)
val prim_steps_with : list primitive_step -> ML prim_step_set

(* [mk_cached_prim_steps f] returns a function computing the registered
   primitive steps extended with [f ()]. The result is memoized until a
   primitive step is registered or [--no_plugins] changes; whenever the
   result of [f] changes, [invalidate_prim_steps] must be called. *)
val mk_cached_prim_steps : (unit -> ML (list primitive_step)) -> ML (unit -> ML prim_step_set)

(* Like [config'], but the set must already include the registered steps,
   e.g. as computed by [mk_cached_prim_steps]. *)
val config_with_prim_step_set : prim_step_set -> list step -> Env.env -> ML cfg
val config': list primitive_step -> list step -> Env.env -> ML cfg
val config: list step -> Env.env -> ML cfg

val should_reduce_local_let : cfg -> letbinding -> ML bool

val translate_norm_steps: list NormSteps.norm_step -> ML (list Env.step)

(* Env.erase_erasable_args, if this configuration asks for it. *)
val maybe_erase_erasable_args : cfg -> head:term -> args -> ML args
