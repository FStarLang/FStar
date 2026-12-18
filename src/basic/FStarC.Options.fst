(*
   Copyright 2008-2020 Microsoft Research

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
module FStarC.Options

open FStarC.BaseTypes
open FStarC
open FStarC.Effect
open FStarC.List
open FStarC.String
open FStarC.Util
open FStarC.Getopt
open FStar.VConfig
open FStarC.Class.Show
open FStarC.Class.Deq

open FStarC.PSMap
module HashTable = FStarC.HashTable

module Util = FStarC.Util
module List = FStarC.List

(* Set externally, checks if the directory exists and otherwise
logs an issue. Cannot do it here due to circular deps. *)
let check_include_dir = mk_ref (fun (s:string) -> () <: ML unit)

module Ext = FStarC.Options.Ext

let debug_embedding = mk_ref false
let eager_embedding = mk_ref false

let as_bool = function
  | Bool b -> b
  | _ -> failwith "Impos: expected Bool"
let as_int = function
  | Int b -> b
  | _ -> failwith "Impos: expected Int"
let as_string = function
  | String b -> b
  | Path b -> b
  | _ -> failwith "Impos: expected String"
let as_list' = function
  | List ts -> ts
  | _ -> failwith "Impos: expected List"
let as_list (as_t: option_val -> ML 'a) x : ML (list 'a) =
  as_list' x |> List.map as_t
let as_option (as_t: option_val -> ML 'a) : option_val -> ML (option 'a) = function
  | Unset -> None
  | v -> Some (as_t v)
let as_comma_string_list = function
  | List ls -> List.flatten <| List.map (fun l -> split (as_string l) ",") ls
  | _ -> failwith "Impos: expected String (comma list)"

(* The option state is a stack of stacks. Why? First, we need to
 * support #push-options and #pop-options, which provide the user with
 * a stack-like option control, useful for rlimits and whatnot. Second,
 * there's the interactive mode, which allows to traverse a file and
 * backtrack over it, and must update this state accordingly. So for
 * instance consider the following code:
 *
 *   1. #push-options "A"
 *   2. let f = ...
 *   3. #pop-options
 *
 * Running in batch mode starts with a singleton stack, then pushes,
 * then pops. In the interactive mode, say we go over line 1. Then
 * our current state is a stack with two elements (original state and
 * state+"A"), but we need the previous state too to backtrack if we run
 * C-c C-p or whatever. We can also go over line 3, and still we need
 * to keep track of everything to backtrack. After processing the lines
 * one-by-one in the interactive mode, the stacks are: (top at the head)
 *
 *      (orig)
 *      (orig + A) (orig)
 *      (orig)
 *
 * No stack should ever be empty! Any of these failwiths should never be
 * triggered externally. IOW, the API should protect this invariant.
 *
 * We also keep a snapshot of the stateful modules that are modified by
 * changing options. Currently: Debug, Ext (extension options) and Stats.
 *)
let history1 =
  Debug.saved_state &
  Ext.ext_state &
  bool & (* value of Stats.enabled *)
  optionstate

let fstar_options : ref optionstate = mk_ref (PSMap.empty ())

(* Bumped on every write to [fstar_options], so that [cached] getters can
   tell whether their value is still current. *)
let fstar_options_gen : ref int = mk_ref 0

let set_fstar_options (o : optionstate) : ML unit =
  fstar_options := o;
  fstar_options_gen := !fstar_options_gen + 1

let snapshot_all () : ML history1 =
  (Debug.snapshot (), Ext.save (), !Stats.enabled, !fstar_options)

let restore_all (h : history1) : ML unit =
  let dbg, ext, stats, opts = h in
  Debug.restore dbg;
  Ext.restore ext;
  Stats.enabled := stats;
  set_fstar_options opts


let history : ref (list (list history1)) =
  mk_ref [] // IRRELEVANT: see clear() below

let peek () : ML optionstate = !fstar_options

let internal_push () =
  let lev1::rest = !history in
  let newhd = snapshot_all () in
  history := (newhd :: lev1) :: rest

let internal_pop () =
  let lev1::rest = !history in
  match lev1 with
  | [] -> false
  | snap :: lev1' ->
    restore_all snap;
    history := lev1' :: rest;
    true

let push () = // already signal-atomic
  (* This turns a stack like

        4
        3
        2 1      current:5
  into:
        5
      4 4
      3 3
      2 2 1      current:5

  i.e.  current state does not change, and
  current minor stack does not change. The
  "next" previous stack (now with 2,3,4,5)
  has a copy of 5 at the top so we can restore regardless
  of what we do in the current stack or the current state. *)

  internal_push ();
  let lev1::_ = !history in
  history := lev1 :: !history;
  ignore (internal_pop());
  ()

let pop () = // already signal-atomic
  match !history with
  | [] -> failwith "TOO MANY POPS!"
  | _::levs ->
    history := levs;
    if not (internal_pop ()) then
      failwith "aaa!!!"

let set o =
  set_fstar_options o

let depth () =
  let lev::_ = !history in
  List.length lev

let snapshot ()    = Common.snapshot "Options" push history ()
let rollback depth = Common.rollback "Options" pop  history depth

let set_option k v =
  let map : optionstate = peek() in
  if k = "report_assumes"
  then match psmap_try_find map k with
       | Some (String "error") ->
         //It's already set to error; ignore any attempt to change it
         ()
       | _ -> set_fstar_options (psmap_add map k v)
  else set_fstar_options (psmap_add map k v)

let set_option' (k,v) =  set_option k v
let set_admit_smt_queries (b:bool) = set_option "admit_smt_queries" (Bool b)

let defaults = [
  ("abort_on"                                  , Int 0);
  ("admit_except"                              , Unset);
  ("admit_smt_queries"                         , Bool false);
  ("already_cached"                            , Unset);
  ("cache_checked_modules"                     , Bool false);
  ("cache_off"                                 , Bool false);
  ("codegen"                                   , Unset);
  ("custard_entry"                             , List []);
  ("custard_entrypoints"                       , List []);
  ("custard_entry_module"                      , List []);
  ("custard_c_no_prefix"                       , List []);
  ("custard_static_header"                     , Bool false);
  ("custard_hoist_locals"                      , Bool false);
  ("custard_init_locals"                       , String "no");
  ("custard_early_return"                      , String "no");
  ("custard_line_comments"                     , Bool false);
  ("custard_no_banner"                         , Bool false);
  ("custard_c_bool_type"                       , String "bool");
  ("custard_c_true"                            , String "true");
  ("custard_c_false"                           , String "false");
  ("custard_main"                              , Unset);
  ("target"                                    , Unset);
  ("custard_dump_ir"                           , Bool false);
  ("custard_dump_specializations"              , Bool false);
  ("custard_dump_layouts"                     , Bool false);
  ("custard_type_stats"                       , Bool false);
  ("custard_warn_any"                          , Bool false);
  ("custard_cherry_stack_mb"                   , Int 0);
  ("custard_fuel"                              , Int 100000);
  ("custard_max_specializations"               , Int 10000);
  ("custard_norm_budget"                       , Int 10000000);
  ("custard_monomorphize_types"                , Unset);
  ("custard_int128"                            , Bool true);
  ("custard_sizet_width"                       , String "native");
  ("custard_split"                             , Bool false);
  ("custard_unit"                              , Unset);
  ("custard_init_globals"                      , Bool false);
  ("custard_link"                              , List []);
  ("custard_extern_type"                       , List []);
  ("custard_krml_model"                        , List []);
  ("custard_no_unfold"                         , List []);
  ("custard_dump_cui"                          , Bool false);
  ("compat_pre_typed_indexed_effects"          , Bool false);
  ("debug_all"                                 , Bool false);
  ("debug_all_modules"                         , Bool false);
  ("debug"                                     , List []);
  ("defensive"                                 , String "no");
  ("dep"                                       , Unset);
  ("disallow_unification_guards"               , Bool false);
  ("dump_ast"                                  , Bool false);
  ("dump_module"                               , List []);
  ("eager_subtyping"                           , Bool false);
  ("error_contexts"                            , Bool false);
  ("expand_include"                            , Unset);
  ("expose_interfaces"                         , Bool false);
  ("export_docs"                               , Unset);
  ("ext"                                       , Unset);
  ("force"                                     , Bool false);
  ("fuel"                                      , Unset);
  ("help"                                      , Bool false);
  ("hide_uvar_nums"                            , Bool false);
  ("ide"                                       , Bool false);
  ("ide_id_info_off"                           , Bool false);
  ("ifuel"                                     , Unset);
  ("include"                                   , List []);
  ("initial_fuel"                              , Int 2);
  ("initial_ifuel"                             , Int 1);
  ("keep_query_captions"                       , Bool true);
  ("lang_extensions"                           , List []);
  ("lax"                                       , Bool false);
  ("list_plugins"                              , Bool false);
  ("load_cmxs"                                 , List []);
  ("load"                                      , List []);
  ("locate"                                    , Bool false);
  ("locate_file"                               , Unset);
  ("locate_lib"                                , Bool false);
  ("locate_ocaml"                              , Bool false);
  ("locate_z3"                                 , Unset);
  ("log_failing_queries"                       , Bool false);
  ("log_queries"                               , Bool false);
  ("log_types"                                 , Bool false);
  ("max_fuel"                                  , Int 8);
  ("max_ifuel"                                 , Int 2);
  ("message_format"                            , String "auto");
  ("no_plugins"                                , Bool false);
  ("__no_positivity"                           , Bool false);
  ("no_prelude"                                , Bool false);
  ("normalize_pure_terms_for_extraction"       , Bool false);
  ("no_smt"                                    , Bool false);
  ("no_tactics"                                , Bool false);
  ("output_deps_to"                            , Unset);
  ("output_ext"                                , Unset);
  ("output_to"                                 , Unset);
  ("pretype"                                   , Bool true);
  ("prims_ref"                                 , Unset);
  ("prims"                                     , Unset);
  ("print"                                     , Bool false);
  ("print_bound_var_types"                     , Bool false);
  ("print_cache_version"                       , Bool false);
  ("print_effect_args"                         , Bool false);
  ("print_expected_failures"                   , Bool false);
  ("print_full_names"                          , Bool false);
  ("print_implicits"                           , Bool false);
  ("print_in_place"                            , Bool false);
  ("print_universes"                           , Bool false);
  ("print_z3_statistics"                       , Bool false);
  ("prn"                                       , Bool false);
  ("profile_component"                         , Unset);
  ("profile_group_by_decl"                     , Bool false);
  ("profile"                                   , Unset);
  ("proof_recovery"                            , Bool false);
  ("quake_hi"                                  , Int 1);
  ("quake"                                     , Int 0);
  ("quake_keep"                                , Bool false);
  ("quake_lo"                                  , Int 1);
  ("query_cache"                               , Bool false);
  ("query_stats"                               , Bool false);
  ("read_checked_file"                         , Unset);
  ("read_krml_file"                            , Unset);
  ("record_options"                            , Bool false);
  ("report_assumes"                            , Unset);
  ("retry"                                     , Bool false);
  ("silent"                                    , Bool false);
  ("smtencoding.elim_box"                      , Bool false);
  ("smtencoding.l_arith_repr"                  , String "boxwrap");
  ("smtencoding.nl_arith_repr"                 , String "boxwrap");
  ("smt"                                       , Unset);
  ("stats"                                     , Bool false);
  ("tactic_raw_binders"                        , Bool false);
  ("tactics_failhard"                          , Bool false);
  ("tactics_info"                              , Bool false);
  ("__tactics_nbe"                             , Bool false);
  ("tactic_trace"                              , Bool false);
  ("tactic_trace_d"                            , Int 0);
  ("tcnorm"                                    , Bool true);
  ("timing"                                    , Bool false);
  ("trace_error"                               , Bool false);
  ("trivial_pre_for_unannotated_effectful_fns" , Bool true);
  ("ugly"                                      , Bool false);
  ("unsafe_tactic_exec"                        , Bool false);
  ("unthrottle_inductives"                     , Bool false);
  ("use_eq_at_higher_order"                    , Bool false);
  ("use_native_tactics"                        , Unset);
  ("use_nbe"                                   , Bool false);
  ("using_facts_from"                          , Unset);
  ("verify_module"                             , List []);
  ("warn_default_effects"                      , Bool false);
  ("warn_error"                                , List []);
  ("z3cliopt"                                  , List []);
  ("z3refresh"                                 , Bool false);
  ("z3rlimit_factor"                           , Int 1);
  ("z3rlimit"                                  , Int 5);
  ("z3seed"                                    , Int 0);
  ("z3smtopt"                                  , List []);
  ("z3version"                                 , String "5.3.0");
]

let init () =
  Debug.disable_all ();
  Ext.reset ();
  set_fstar_options (psmap_empty ());
  defaults |> List.iter set_option'                          //initialize it with the default values

let clear () =
  history := [[]];
  init()

(* Run it now. *)
let _ = clear ()

let get_option s =
  match psmap_try_find (peek ()) s with
  | None -> failwith ("Impossible: option " ^s^ " not found")
  | Some s -> s

let rec option_val_to_string (v:option_val) : ML string =
  match v with
  | Bool b -> "Bool " ^ show b
  | String s -> "String " ^ show s
  | Path s -> "Path " ^ show s
  | Int i -> "Int " ^ show i
  | List vs -> "List " ^ Common.string_of_list option_val_to_string vs
  | Unset -> "Unset"

instance showable_option_val : showable option_val = {
  show = option_val_to_string;
}

let rec eq_option_val (v1 v2 : option_val) : ML bool =
  match v1, v2 with
  | Bool x1, Bool x2
  | String x1, String x2
  | Path x1, Path x2
  | Int x1, Int x2 -> x1 =? x2
  | Unset, Unset -> true
  | List x1, List x2 ->
    Common.eq_list eq_option_val x1 x2
  | _, _ -> false

instance deq_option_val : deq option_val = {
  (=?) = eq_option_val;
}

let rec list_try_find #a #b {| deq a |} (k : a) (l : list (a & b))
: ML (option b)
=
  match l with
  | [] -> None
  | (k', v') :: l' ->
    if k =? k'
    then Some v'
    else list_try_find k l'

let show_options () =
  let s = peek () in
  let kvs : list (string & option_val) =
    let open FStarC.Class.Monad in
    let! k = Common.psmap_keys s in
    (* verify_module is only set internally. *)
    if k = "verify_module" then [] else
    let v = Some?.v <| psmap_try_find s k in
    let v0 = list_try_find k defaults in
    if v0 =? Some v then
      []
    else
      return (k, v)
  in
  let rec show_optionval v : ML string =
    match v with
    | String s -> "\"" ^ s ^ "\"" // FIXME: proper escape
    | Bool b -> show b
    | Int i -> show i
    | Path s -> s
    | List s -> List.map show_optionval s |> String.concat ","
    | Unset -> "<unset>"
  in
  let show1 (k, v) =
    Format.fmt2 "--%s %s" k (show_optionval v)
  in
  kvs |> List.map show1 |> String.concat "\n"

let set_verification_options o =
  (* This are all the options restored when processing a check_with
     attribute. All others are unchanged. We do this for two reasons:
     1) It's unsafe to just set everything (e.g. verify_module would
        cause lax verification, so we need to filter some stuff out).
     2) So we don't propagate meaningless debugging options, which
        is probably not intended.
   *)
  let verifopts = [
    "initial_fuel";
    "max_fuel";
    "initial_ifuel";
    "max_ifuel";
    "no_smt";
    "quake";
    "retry";
    "smtencoding.elim_box";
    "smtencoding.nl_arith_repr";
    "smtencoding.l_arith_repr";
    "tcnorm";
    "no_plugins";
    "no_tactics";
    "z3cliopt";
    "z3smtopt";
    "z3refresh";
    "z3rlimit";
    "z3rlimit_factor";
    "z3seed";
    "z3version";
    "trivial_pre_for_unannotated_effectful_fns";
  ] in
  List.iter (fun k -> set_option k (psmap_try_find o k |> Some?.v)) verifopts

[@@FStar.Attributes.custard_inline]
let lookup_opt s (c: option_val -> ML 'a) : ML 'a =
  c (get_option s)

(* [lookup_opt], remembering the result until the options next change.  For
   options read on hot paths (e.g. by every [Profiling.profile] call), where
   the string-keyed map lookup is otherwise a measurable cost. *)
let cached (cache : ref (option (int & 'a))) s (c: option_val -> ML 'a) : ML 'a =
  let gen = !fstar_options_gen in
  match !cache with
  | Some (g, v) when g = gen -> v
  | _ ->
    let v = lookup_opt s c in
    cache := Some (gen, v);
    v

let defensive_cache : ref (option (int & string)) = mk_ref None
let normalize_pure_terms_for_extraction_cache : ref (option (int & bool)) = mk_ref None
let profile_cache : ref (option (int & option (list string))) = mk_ref None
let profile_component_cache : ref (option (int & option (list string))) = mk_ref None
let timing_cache : ref (option (int & bool)) = mk_ref None
let trace_error_cache : ref (option (int & bool)) = mk_ref None

let get_abort_on                ()      = lookup_opt "abort_on"                 as_int
let get_admit_smt_queries       ()      = lookup_opt "admit_smt_queries"        as_bool
let get_admit_except            ()      = lookup_opt "admit_except"             (as_option as_string)

let get_compat_pre_typed_indexed_effects ()  = lookup_opt "compat_pre_typed_indexed_effects" as_bool
let get_disallow_unification_guards  ()      = lookup_opt "disallow_unification_guards"      as_bool

let get_already_cached          ()      = lookup_opt "already_cached"           (as_option (as_list as_string))
let get_cache_checked_modules   ()      = lookup_opt "cache_checked_modules"    as_bool
let get_cache_off               ()      = lookup_opt "cache_off"                as_bool
let get_print_cache_version     ()      = lookup_opt "print_cache_version"      as_bool
let get_codegen                 ()      = lookup_opt "codegen"                  (as_option as_string)
let get_custard_entry           ()      = lookup_opt "custard_entry"            (as_list as_string)
let get_custard_entrypoints     ()      = lookup_opt "custard_entrypoints"      (as_list as_string)
let get_custard_entry_module    ()      = lookup_opt "custard_entry_module"     (as_list as_string)
let get_custard_c_no_prefix     ()      = lookup_opt "custard_c_no_prefix"      (as_list as_string)
let get_custard_static_header   ()      = lookup_opt "custard_static_header"    as_bool
let get_custard_hoist_locals    ()      = lookup_opt "custard_hoist_locals"     as_bool
let get_custard_init_locals     ()      = lookup_opt "custard_init_locals"      as_string
let get_custard_early_return    ()      = lookup_opt "custard_early_return"     as_string
let get_custard_line_comments   ()      = lookup_opt "custard_line_comments"    as_bool
let get_custard_no_banner       ()      = lookup_opt "custard_no_banner"        as_bool
let get_custard_c_bool_type     ()      = lookup_opt "custard_c_bool_type"      as_string
let get_custard_c_true          ()      = lookup_opt "custard_c_true"           as_string
let get_custard_c_false         ()      = lookup_opt "custard_c_false"          as_string
let get_custard_main            ()      = lookup_opt "custard_main"             (as_option as_string)
let get_target                  ()      = lookup_opt "target"                   (as_option as_string)
let get_custard_dump_ir         ()      = lookup_opt "custard_dump_ir"          as_bool
let get_custard_dump_specializations () = lookup_opt "custard_dump_specializations" as_bool
let get_custard_dump_layouts ()          = lookup_opt "custard_dump_layouts"          as_bool
let get_custard_type_stats ()            = lookup_opt "custard_type_stats"            as_bool
let get_custard_warn_any ()             = lookup_opt "custard_warn_any"             as_bool
let get_custard_cherry_stack_mb ()      = lookup_opt "custard_cherry_stack_mb"  as_int
let get_custard_fuel            ()      = lookup_opt "custard_fuel"             as_int
let get_custard_max_specializations () = lookup_opt "custard_max_specializations" as_int
let get_custard_norm_budget     ()      = lookup_opt "custard_norm_budget"      as_int
let get_custard_monomorphize_types () = lookup_opt "custard_monomorphize_types" (as_option as_bool)
let get_custard_int128          ()      = lookup_opt "custard_int128"           as_bool
let get_custard_sizet_width     ()      = lookup_opt "custard_sizet_width"      as_string
let get_custard_split           ()      = lookup_opt "custard_split"           as_bool
let get_custard_unit            ()      = lookup_opt "custard_unit"            (as_option as_string)
let get_custard_init_globals    ()      = lookup_opt "custard_init_globals"    as_bool
let get_custard_link            ()      = lookup_opt "custard_link"            (as_list as_string)
let get_custard_extern_type     ()      = lookup_opt "custard_extern_type"     (as_list as_string)
let get_custard_krml_model      ()      = lookup_opt "custard_krml_model"      (as_list as_string)
let get_custard_no_unfold       ()      = lookup_opt "custard_no_unfold"       (as_list as_string)
let get_custard_dump_cui        ()      = lookup_opt "custard_dump_cui"        as_bool
let get_defensive               ()      = cached defensive_cache "defensive" as_string
let get_dep                     ()      = lookup_opt "dep"                      (as_option as_string)
let get_dump_ast                ()      = lookup_opt "dump_ast"                 as_bool
let get_dump_module             ()      = lookup_opt "dump_module"              (as_list as_string)
let get_eager_subtyping         ()      = lookup_opt "eager_subtyping"          as_bool
let get_error_contexts          ()      = lookup_opt "error_contexts"           as_bool
let get_expose_interfaces       ()      = lookup_opt "expose_interfaces"        as_bool
let get_message_format          ()      = lookup_opt "message_format"           as_string
let get_force                   ()      = lookup_opt "force"                    as_bool
let get_help                    ()      = lookup_opt "help"                     as_bool
let get_hide_uvar_nums          ()      = lookup_opt "hide_uvar_nums"           as_bool
let get_ide                     ()      = lookup_opt "ide"                      as_bool
let get_ide_id_info_off         ()      = lookup_opt "ide_id_info_off"          as_bool
let get_print                   ()      = lookup_opt "print"                    as_bool
let get_print_in_place          ()      = lookup_opt "print_in_place"           as_bool
let get_initial_fuel            ()      = lookup_opt "initial_fuel"             as_int
let get_initial_ifuel           ()      = lookup_opt "initial_ifuel"            as_int
let get_keep_query_captions     ()      = lookup_opt "keep_query_captions"      as_bool
let get_lang_extensions         ()      = lookup_opt "lang_extensions"                     (as_list as_string)
let get_lax                     ()      = lookup_opt "lax"                      as_bool
let get_load                    ()      = lookup_opt "load"                     (as_list as_string)
let get_load_cmxs               ()      = lookup_opt "load_cmxs"                (as_list as_string)
let get_log_queries             ()      = lookup_opt "log_queries"              as_bool
let get_log_failing_queries     ()      = lookup_opt "log_failing_queries"      as_bool
let get_log_types               ()      = lookup_opt "log_types"                as_bool
let get_max_fuel                ()      = lookup_opt "max_fuel"                 as_int
let get_max_ifuel               ()      = lookup_opt "max_ifuel"                as_int
let get_no_prelude              ()      = lookup_opt "no_prelude"               as_bool
let get_no_plugins              ()      = lookup_opt "no_plugins"               as_bool
let get_no_smt                  ()      = lookup_opt "no_smt"                   as_bool
let get_normalize_pure_terms_for_extraction
                                ()      = cached normalize_pure_terms_for_extraction_cache "normalize_pure_terms_for_extraction" as_bool
let get_output_to               ()      = lookup_opt "output_to"                (as_option as_string)
let get_output_deps_to          ()      = lookup_opt "output_deps_to"           (as_option as_string)
let get_output_ext              ()      = lookup_opt "output_ext"               (as_option as_string)
let get_ugly                    ()      = lookup_opt "ugly"                     as_bool
let get_prims                   ()      = lookup_opt "prims"                    (as_option as_string)
let get_print_bound_var_types   ()      = lookup_opt "print_bound_var_types"    as_bool
let get_print_effect_args       ()      = lookup_opt "print_effect_args"        as_bool
let get_print_expected_failures ()      = lookup_opt "print_expected_failures"  as_bool
let get_print_full_names        ()      = lookup_opt "print_full_names"         as_bool
let get_print_implicits         ()      = lookup_opt "print_implicits"          as_bool
let get_print_universes         ()      = lookup_opt "print_universes"          as_bool
let get_print_z3_statistics     ()      = lookup_opt "print_z3_statistics"      as_bool
let get_prn                     ()      = lookup_opt "prn"                      as_bool
let get_proof_recovery          ()      = lookup_opt "proof_recovery"           as_bool
let get_quake_lo                ()      = lookup_opt "quake_lo"                 as_int
let get_quake_hi                ()      = lookup_opt "quake_hi"                 as_int
let get_quake_keep              ()      = lookup_opt "quake_keep"               as_bool
let get_query_cache             ()      = lookup_opt "query_cache"              as_bool
let get_query_stats             ()      = lookup_opt "query_stats"              as_bool
let get_export_docs             ()      = lookup_opt "export_docs"              (as_option as_string)
let get_read_checked_file       ()      = lookup_opt "read_checked_file"        (as_option as_string)
let get_read_krml_file          ()      = lookup_opt "read_krml_file"           (as_option as_string)
let get_list_plugins            ()      = lookup_opt "list_plugins"             as_bool
let get_locate                  ()      = lookup_opt "locate"                   as_bool
let get_locate_lib              ()      = lookup_opt "locate_lib"               as_bool
let get_locate_ocaml            ()      = lookup_opt "locate_ocaml"             as_bool
let get_locate_file             ()      = lookup_opt "locate_file"              (as_option as_string)
let get_expand_include          ()      = lookup_opt "expand_include"           (as_option as_string)
let get_locate_z3               ()      = lookup_opt "locate_z3"                (as_option as_string)
let get_record_options          ()      = lookup_opt "record_options"           as_bool
let get_retry                   ()      = lookup_opt "retry"                    as_bool
let get_report_assumes          ()      = lookup_opt "report_assumes"           (as_option as_string)
let get_silent                  ()      = lookup_opt "silent"                   as_bool
let get_smt                     ()      = lookup_opt "smt"                      (as_option as_string)
let get_smtencoding_elim_box    ()      = lookup_opt "smtencoding.elim_box"     as_bool
let get_smtencoding_nl_arith_repr ()    = lookup_opt "smtencoding.nl_arith_repr" as_string
let get_smtencoding_l_arith_repr()      = lookup_opt "smtencoding.l_arith_repr" as_string
let get_stats                   ()      = lookup_opt "stats"                    as_bool
let get_tactic_raw_binders      ()      = lookup_opt "tactic_raw_binders"       as_bool
let get_tactics_failhard        ()      = lookup_opt "tactics_failhard"         as_bool
let get_tactics_info            ()      = lookup_opt "tactics_info"             as_bool
let get_tactic_trace            ()      = lookup_opt "tactic_trace"             as_bool
let get_tactic_trace_d          ()      = lookup_opt "tactic_trace_d"           as_int
let get_tactics_nbe             ()      = lookup_opt "__tactics_nbe"            as_bool
let get_tcnorm                  ()      = lookup_opt "tcnorm"                   as_bool
let get_timing                  ()      = cached timing_cache "timing" as_bool
let get_trace_error             ()      = cached trace_error_cache "trace_error" as_bool
let get_unthrottle_inductives   ()      = lookup_opt "unthrottle_inductives"    as_bool
let get_unsafe_tactic_exec      ()      = lookup_opt "unsafe_tactic_exec"       as_bool
let get_use_eq_at_higher_order  ()      = lookup_opt "use_eq_at_higher_order"   as_bool
let get_use_native_tactics      ()      = lookup_opt "use_native_tactics"       (as_option as_string)
let get_no_tactics              ()      = lookup_opt "no_tactics"               as_bool
let get_using_facts_from        ()      = lookup_opt "using_facts_from"         (as_option (as_list as_string))
let get_verify_module           ()      = lookup_opt "verify_module"            (as_list as_string)
let get_version                 ()      = lookup_opt "version"                  as_bool
let get_warn_default_effects    ()      = lookup_opt "warn_default_effects"     as_bool
let get_z3cliopt                ()      = lookup_opt "z3cliopt"                 (as_list as_string)
let get_z3smtopt                ()      = lookup_opt "z3smtopt"                 (as_list as_string)
let get_z3refresh               ()      = lookup_opt "z3refresh"                as_bool
let get_z3rlimit                ()      = lookup_opt "z3rlimit"                 as_int
let get_z3rlimit_factor         ()      = lookup_opt "z3rlimit_factor"          as_int
let get_z3seed                  ()      = lookup_opt "z3seed"                   as_int
let get_z3version               ()      = lookup_opt "z3version"                as_string
let get_no_positivity           ()      = lookup_opt "__no_positivity"          as_bool
let get_warn_error              ()      = lookup_opt "warn_error"               (as_list as_string)
let get_use_nbe                 ()      = lookup_opt "use_nbe"                  as_bool
let get_trivial_pre_for_unannotated_effectful_fns
                                ()      = lookup_opt "trivial_pre_for_unannotated_effectful_fns"    as_bool
let get_profile                 ()      = cached profile_cache "profile" (as_option (as_list as_string))
let get_profile_group_by_decl   ()      = lookup_opt "profile_group_by_decl"    as_bool
let get_profile_component       ()      = cached profile_component_cache "profile_component" (as_option (as_list as_string))

// See comment in the interface file
let _version = mk_ref (FStarC.Platform.Base.build_info "version")
let _platform = mk_ref (FStarC.Platform.Base.build_info "platform")
let _compiler = mk_ref (FStarC.Platform.Base.build_info "compiler")
let _date =
  mk_ref (match FStarC.Platform.Base.build_info "date" with
          | "" -> " not set"
          | d -> d)
let _commit = mk_ref (FStarC.Platform.Base.build_info "commit")

let display_version () =
  Format.print_string (Format.fmt6 "F* %s\nplatform=%s\nsystem=%s\ncompiler=%s\ndate=%s\ncommit=%s\n"
                                  !_version !_platform (show FStarC.Platform.system) !_compiler !_date !_commit)

let bold_doc (d:Pprint.document) : ML Pprint.document =
  let open FStarC.Pprint in
  (* very hacky, this would make no sense for documents going elsewhere
  other than stdout *)
  if Format.stdout_isatty () = Some true
  then fancystring "\x1b[39;1m" 0 ^^ d ^^ fancystring "\x1b[0m" 0
  else d

let display_debug_keys () =
  let keys = Debug.list_all_toggles () in
  keys |> List.sortWith String.compare |> List.iter (fun s -> Format.print_string (s ^ "\n"))

let usage_for (o : opt & Pprint.document) : ML Pprint.document =
  let open FStarC.Pprint in
  let open FStarC.Errors.Msg in
  let ((short, flag, p), explain) = o in
  let arg =
    match p with
    | ZeroArgs _ -> empty
    | OneArg (_, argname) -> blank 1 ^^ doc_of_string argname
  in
  let short_opt =
    if short <> noshort
    then [doc_of_string ("-" ^ String.make 1 short) ^^ arg]
    else []
  in
  let long_opt =
    if flag <> ""
    then [doc_of_string ("--" ^ flag) ^^ arg]
    else []
  in
  group (bold_doc (separate (comma ^^ blank 1) (short_opt @ long_opt))) ^^ hardline ^^
  group (blank 4 ^^ align explain) ^^ hardline

let display_usage_aux (specs : list (opt & Pprint.document)) : ML unit =
  let open FStarC.Pprint in
  let open FStarC.Errors.Msg in
  let text (s:string) : document = flow (break_ 1) (words s) in
  let d : document =
    doc_of_string "fstar.exe [options] file[s] [@respfile...]" ^/^
    doc_of_string (Format.fmt1 "  %srespfile: read command-line options from respfile\n" (Format.colorize_bold "@")) ^/^
    List.fold_right (fun o rest -> usage_for o ^^ rest) specs empty
  in
  Format.print_string (pretty_string (float_of_string "1.0") 80 d)

let mk_spec (o : char & string & opt_variant option_val) : ML opt =
    let ns, name, arg = o in
    let arg =
        match arg with
        | ZeroArgs f ->
          let g () = set_option name (f()) in
          ZeroArgs g

        | OneArg (f, d) ->
          let g x = set_option name (f x) in
          OneArg (g, d) in
    ns, name, arg

let accumulated_option name value =
    let prev_values = Option.dflt [] (lookup_opt name (as_option as_list')) in
    List (value :: prev_values)

let reverse_accumulated_option name value =
    let prev_values = Option.dflt [] (lookup_opt name (as_option as_list')) in
    List (prev_values @ [value])

let accumulate_string name post_processor value =
    set_option name (accumulated_option name (String (post_processor value)))

let add_verify_module s =
    accumulate_string "verify_module" String.lowercase s

exception InvalidArgument of string // option name

(** Parse option value `str_val` according to specification `typ`.

For example, to parse the value "OCaml" for the option "--codegen", this
function is called as ``parse_opt_val "codegen" (EnumStr ["OCaml"; "FSharp";
"C"]) "OCaml"`` and returns ``String "OCaml"``.

`opt_name` is only used in error messages. **)
let rec parse_opt_val (opt_name: string) (typ: opt_type) (str_val: string) : ML option_val =
  try
    match typ with
    | Const c -> c
    | IntStr _ -> (match safe_int_of_string str_val with
                  | Some v -> Int v
                  | None -> raise (InvalidArgument opt_name))
    | BoolStr -> Bool (if str_val = "true" then true
                         else if str_val = "false" then false
                         else raise (InvalidArgument opt_name))
    | PathStr _ -> Path str_val
    | SimpleStr _ -> String str_val
    | EnumStr strs -> if List.mem str_val strs then String str_val
                     else raise (InvalidArgument opt_name)
    | OpenEnumStr _ -> String str_val
    | PostProcessed (pp, elem_spec) -> pp (parse_opt_val opt_name elem_spec str_val)
    | Accumulated elem_spec -> let v = parse_opt_val opt_name elem_spec str_val in
                              accumulated_option opt_name v
    | ReverseAccumulated elem_spec -> let v = parse_opt_val opt_name elem_spec str_val in
                                     reverse_accumulated_option opt_name v
    | WithSideEffect (side_effect, elem_spec) -> side_effect ();
                                                parse_opt_val opt_name elem_spec str_val
  with
  | InvalidArgument opt_name ->
    failwith (Format.fmt1 "Invalid argument to --%s" opt_name)

let rec desc_of_opt_type typ : option string =
  let desc_of_enum cases = Some (String.concat "|" cases) in
  match typ with
  | Const c -> None
  | IntStr desc -> Some desc
  | BoolStr -> desc_of_enum ["true"; "false"]
  | PathStr desc -> Some desc
  | SimpleStr desc -> Some desc
  | EnumStr strs -> desc_of_enum strs
  | OpenEnumStr (strs, desc) -> desc_of_enum (strs @ [desc])
  | PostProcessed (_, elem_spec)
  | Accumulated elem_spec
  | ReverseAccumulated elem_spec
  | WithSideEffect (_, elem_spec) -> desc_of_opt_type elem_spec

let arg_spec_of_opt_type opt_name typ : ML (opt_variant option_val) =
  let wrap s = "<" ^ s ^ ">" in
  let parser = parse_opt_val opt_name typ in
  match desc_of_opt_type typ with
  | None -> ZeroArgs (fun () -> parser "")
  | Some desc ->
    let desc = wrap desc in
    OneArg (parser, desc)

let pp_validate_dir p =
  let pp = as_string p in
  mkdir (*clean=*)false (*mkparents=*)true pp;
  p

let abort_counter : ref int =
    mk_ref 0

let interp_quake_arg (s:string)
            : ML (int & int & bool) =
           (* min,  max,  keep_going *)
  let ios = int_of_string in
  match split s "/" with
  | [f] -> ios f, ios f, false
  | [f1; f2] ->
    if f2 = "k"
    then ios f1, ios f1, true
    else ios f1, ios f2, false
  | [f1; f2; k] ->
    if k = "k"
    then ios f1, ios f2, true
    else failwith "unexpected value for --quake"
  | _ -> failwith "unexpected value for --quake"

let set_option_warning_callback_aux,
    option_warning_callback =
    let cb = mk_ref None in
    let set (f:string -> ML unit) =
      cb := Some f
    in
    let call msg =
      match !cb with
      | None -> ()
      | Some f -> f msg
    in
    set, call
let set_option_warning_callback f = set_option_warning_callback_aux f

let specs_with_types warn_unsafe : ML (list (char & string & opt_type & Pprint.document)) =
  let open FStarC.Pprint in
  let open FStarC.Errors.Msg in
  let text (s:string) : document = flow (break_ 1) (words s) in
  [
  ( noshort, "abort_on",
    PostProcessed ((function Int x -> abort_counter := x; Int x
                           | x -> failwith "?"), IntStr "non-negative integer"),
    text "Abort on the n-th error or warning raised. Useful in combination with --trace_error. Count starts at 1, use 0 to disable. (default 0)");

  ( noshort,
    "admit_smt_queries",
    WithSideEffect ((fun _ -> if warn_unsafe then option_warning_callback "admit_smt_queries"),
                   BoolStr),
    text "Admit SMT queries, unsafe! (default 'false')");

  ( noshort,
    "admit_except",
    WithSideEffect ((fun _ -> if warn_unsafe then option_warning_callback "admit_except"),
                    SimpleStr "[symbol|(symbol, id)]"),
    text "Admit all queries, except those with label ( symbol,  id))\
          (e.g. --admit_except '(FStar.Fin.pigeonhole, 1)' or --admit_except FStar.Fin.pigeonhole)");

  ( noshort,
    "compat_pre_typed_indexed_effects",
    Const (Bool true),
    text "Retain untyped indexed effects implicits");

  ( noshort,
    "disallow_unification_guards",
    BoolStr,
    text "Fail if the SMT guard are produced when the tactic engine re-checks solutions produced by the unifier (default 'false')");

  ( noshort,
    "already_cached",
    ReverseAccumulated (SimpleStr "One or more space-separated occurrences of '[+|-]( * | namespace | module)'"),
    text "Expects all modules whose names or namespaces match the provided options \
          to already have valid .checked files in the include path");

  ( 'c',
    "cache_checked_modules",
    Const (Bool true),
    text "Write a '.checked' file for each module after verification.");

  ( noshort,
    "cache_dir",
    PostProcessed ((fun (Path s) ->
      (* Stateful, does not go to optionstate. *)
      Find.set_cache_dir s;
      Unset), PathStr "dir"),
    text "Read and write .checked files in directory dir");

  ( noshort,
    "cache_off",
    Const (Bool true),
    text "Do not read or write any .checked files");

  ( noshort,
    "print_cache_version",
    Const (Bool true),
    text "Print the version for .checked files and exit.");

  ( noshort,
    "codegen",
    EnumStr ["OCaml"; "FSharp"; "KrmlC"; "KrmlRust"; "C"; "Cherry"; "Plugin"],
    text "Extract the program with Custard, to the given language: OCaml \
source, F# source for .NET, karamel's AST for compilation to C or to Rust, or \
self-contained C11 source. KrmlC and KrmlRust share a printer but not a \
program: karamel models some modules on the Rust path only, so a .krml built \
for one target cannot be compiled for the other (section 20). FSharp targets \
net10.0 and, unlike OCaml, compiles machine integers and floats to .NET's \
own types rather than to a support library, so it accepts the programs the \
C backend accepts rather than the ones the OCaml backend does (section 122). \
Cherry is the C backend extended with reference-counted heap cells for \
recursive inductive types (experimental, see doc/ref/cherry.md). \
Plugin builds a compiler plugin: OCaml, with the plugin's own modules as \
entry points, linked against the compiler's unit (section 13.6)");

  ( noshort,
    "custard_entry",
    Accumulated (SimpleStr "long_name"),
    text "Entry point for whole-program extraction with --codegen. \
May be repeated; every occurrence is a root of the extraction. Custard only \
compiles the definitions reachable from these roots. It does *not* make them \
run: use --custard_main for that. A module name may be given instead of a \
definition, which makes the module's top-level effects part of the program \
without naming anything in it.");

  ( noshort,
    "custard_entrypoints",
    Accumulated (PathStr "file"),
    text "A file of --custard_entry roots, one per line; blank lines and \
lines whose first non-blank character is # are ignored. May be repeated. A \
plugin's hand-written realizations call the compiler by OCaml name, through \
no request Custard can see, so the plugin ships such a file and the compiler \
build reads it alongside its own.");

  ( noshort,
    "custard_c_no_prefix",
    Accumulated (SimpleStr "module_name"),
    text "With --codegen C, emit the public definitions of the named \
module under their unqualified names, as krml's -no-prefix does. May be \
repeated. This applies only to definitions that are already part of the \
translation unit's interface -- those named by --custard_entry or \
--custard_entry_module, which are exactly the ones emitted with external \
linkage and declared in the generated header. It does not apply to a \
specialization: a specialized name carries a hint (section 30.15) that is \
free to change when the monomorphizer's input changes, and is not something \
another translation unit may depend on. Two public definitions that would \
share an unqualified name is an error.");

  ( noshort,
    "custard_hoist_locals",
    Const (Bool true),
    text "With --codegen C, place all automatic local declarations at the \
beginning of each function, keeping initialization at its original execution \
point. Unsafe moves of variable-length arrays or C++ reference bindings are \
errors. This does not enable C89 compatibility or initialize uninitialized \
locals; see --custard_init_locals for that. Not implemented for Cherry or \
other code generators.");

  ( noshort,
    "custard_init_locals",
    EnumStr ["no"; "c23"; "c99"; "c89"],
    text "With --codegen C, give every automatic local declaration that has \
no initializer a zero initializer, as krml's -finitialize-locals does: c23 \
uses = {}; c99 uses designated struct initializers; c89 uses positional \
ones. Runs after --custard_hoist_locals, so declarations it moves are \
zero-initialized too, and their original initialization stays an assignment \
at its execution point. A variable-length array can be initialized only in \
c23 mode. Not implemented for Cherry or other code generators.");

  ( noshort,
    "custard_early_return",
    EnumStr ["no"; "return"; "goto"],
    text "With --codegen C, choose how a function returns from a conditional \
in tail position. no: every branch ends with its own return. return: when \
the then-branch returns, the else-branch follows the if instead of being \
nested in an else, as krml's -fnoreturn-else does; a void function returns \
explicitly from the then-branch. goto: as return, and in a function with an \
early return, every return assigns a result variable and jumps to one exit \
label at the end of the function, as krml's -goto_for_early_return does. In \
goto mode, a variable-length array, or a declaration with an initializer, \
at the top level of a function after its first early return is an error, \
since the jump would skip it; --custard_hoist_locals moves declarations out \
of the way. Not implemented for Cherry or other code generators.");

  ( noshort,
    "custard_line_comments",
    Const (Bool true),
    text "With --codegen C, write the comments that stand as statements in a \
function body as C line comments (// ...) framed by an empty // line above \
and below, as krml's -fline-comments does, instead of block comments. \
Comments around an expression and comments on top-level declarations stay \
block comments. A comment with a line ending in a backslash stays a block \
comment, since a line comment would continue onto the next line. Not \
implemented for Cherry or other code generators.");

  ( noshort,
    "custard_no_banner",
    Const (Bool true),
    text "Omit the \"Generated by F* Custard extraction. Do not edit.\" \
comment from the top of every file that Custard generates. Applies to every \
Custard code generator.");

  ( noshort,
    "custard_c_bool_type",
    SimpleStr "C type name",
    text "With --codegen C, spell the C type of F* booleans (Prims.bool) as \
the given C identifier instead of bool, for instance BOOLEAN, BOOL or int, \
everywhere: locals, parameters, results, fields and array elements. Unless \
it is bool, the generated files do not include <stdbool.h>, and a header the \
program includes (an extern or linked unit's header) must define the type, \
before any generated declaration, along with the --custard_c_true and \
--custard_c_false spellings. The type must be an integer type: generated \
code only stores 0 or 1 in it, and foreign code must do the same, since \
comparing two booleans compares their values. Two units must agree on all \
three spellings to be linked. Not implemented for Cherry or other code \
generators.");

  ( noshort,
    "custard_c_true",
    SimpleStr "C identifier or integer",
    text "With --codegen C, spell the F* constant true as the given C \
identifier or integer literal instead of true, for instance TRUE or 1. It \
must have the value 1. See --custard_c_bool_type.");

  ( noshort,
    "custard_c_false",
    SimpleStr "C identifier or integer",
    text "With --codegen C, spell the F* constant false as the given C \
identifier or integer literal instead of false, for instance FALSE or 0. It \
must have the value 0. See --custard_c_bool_type.");

  ( noshort,
    "custard_static_header",
    Const (Bool true),
    text "With --codegen C, emit a single header containing static function \
definitions and no source file. CInline independently requests inline. \
Foreign declarations retain extern linkage. -o must name a .h file; the \
default is Custard.h (or the --custard_unit name). Does not change roots \
or API names. Non-macro globals, runtime initialization, --custard_main, \
--custard_split and other code generators are not supported.");

  ( noshort,
    "custard_entry_module",
    Accumulated (SimpleStr "module_name"),
    text "Every top-level definition of the named module is a root of the \
extraction. May be repeated. This is how a module is compiled as a library \
rather than as the program reachable from one entry point, and it is what a \
test of a module's generated code wants: a definition added to the module is \
extracted without anyone having to name it. A definition with nothing to \
extract -- a specification, a proof, an [inline_for_extraction] -- is passed \
over rather than reported, unlike --custard_entry.");

  ( noshort,
    "target",
    SimpleStr "tag",
    text "The configuration to extract for, as a '-'-separated list of atoms \
such as s3.silicon or s2.qemu-debug (see doc/ref/targets.md). The language \
of --codegen (c, rust, ocaml or fsharp) is added to it. Each module is \
extracted from its most specific file whose tag the configuration implies.");

  ( noshort,
    "custard_main",
    SimpleStr "long_name",
    text "The definition to invoke when the extracted program starts. It is \
also a root of the extraction, so --custard_entry need not repeat it. A module \
name may be given instead, and then the program is that module's top-level \
effects, as for an OCaml executable. Omit it \
to extract a program that is meant to be driven by a hand-written wrapper.");

  ( noshort,
    "custard_dump_ir",
    Const (Bool true),
    text "Print the Custard IR of the extracted program to standard output");

  ( noshort,
    "custard_dump_specializations",
    Const (Bool true),
    text "Print, for every definition Custard specialized, how many \
specializations of it were emitted. Useful to diagnose code bloat and \
specialization fuel exhaustion.");

  ( noshort,
    "custard_dump_layouts",
    Const (Bool true),
    text "Print the layout Custard computed for every type: erased, collapsed \
to a single field, or a struct. Useful to understand why a field or argument \
disappeared from the generated code.");

  ( noshort,
    "custard_type_stats",
    Const (Bool true),
    text "Cherry: print, for every reference-counted record and variant, how \
many counted references a value holds by value, its approximate size in words, \
how many function parameters and results take it by value, and for a boxed \
type the same counts for its heap cell. Large unboxed types that are passed \
around a lot are candidates for [@@cherry_boxed].");

  ( noshort,
    "custard_warn_any",
    Const (Bool true),
    text "Report every place where Custard lost track of a value's \
representation: a type it had to leave as 'any', or a coercion it could not \
eliminate. Because a Custard program is whole and monomorphic, these should be \
rare, and each one is a place where the generated code is less checked than \
the rest.");

  ( noshort,
    "custard_cherry_stack_mb",
    IntStr "non-negative integer",
    text "With --codegen Cherry, run the program on a thread with a stack of \
this many MiB (default 0: on the process's main thread).  For programs that \
recurse as deep as their data, as OCaml 5 programs may; the environment \
variable CHERRY_STACK_MB overrides it at run time.");

  ( noshort,
    "custard_fuel",
    IntStr "positive_integer",
    text "Total number of specializations Custard may create before giving up \
(default 100000).  This is a whole-program backstop; \
--custard_max_specializations is the per-definition limit, and is the one \
that catches a definition recursing through a monomorphized binder");

  ( noshort,
    "custard_max_specializations",
    IntStr "positive_integer",
    text "Number of specializations Custard may create for any single \
definition before giving up (default 10000)");

  ( noshort,
    "custard_norm_budget",
    IntStr "positive_integer",
    text "Number of reduction steps Custard may spend normalizing any single \
term -- a specialization key, a substituted argument, or a definition's body \
-- before giving up (default 10000000).  Normalization need not terminate, so \
without this a definition that diverges under reduction would hang the \
compiler rather than report an error.  A step is a node of work, not a \
reduction: building a closure's term is charged for every node it copies \
(section 30.12), so this number is much larger than a count of beta steps");

  ( noshort,
    "custard_monomorphize_types",
    BoolStr,
    text "Monomorphize type binders too, not just type-class dictionaries and \
binders explicitly marked [@@monomorphize] (default true for --codegen C \
and --codegen Cherry, which require it, and false otherwise)");

  ( noshort,
    "custard_int128",
    BoolStr,
    text "Compile FStar.UInt128 and FStar.Int128 to C's unsigned __int128 \
and __int128, and FStar.UInt128/FStar.Int128 to .NET's System.UInt128 and \
System.Int128, rather than to their F* implementations (default true). Only \
--codegen C and --codegen FSharp are affected; the other \
backends have no 128-bit machine integer. Set to false for a target whose \
compiler lacks the extension, such as MSVC or any 32-bit target.");

  ( noshort,
    "custard_sizet_width",
    EnumStr ["native"; "32"],
    text "Width the direct-to-C and F# backends give FStar.SizeT.t: the \
target's own size_t (uint64 in F#) by default, or uint32_t (uint32 in F#).  \
Narrowing is *not* sound in general -- it is correct exactly when the \
program assumes FStar.SizeT.fits_u32, which F* does not check and this flag \
does not either -- but on a target where a 64-bit index costs a register \
it is worth a measurable amount (section 95).  Only the C and FSharp \
backends have it; karamel decides this for itself");

  ( noshort,
    "custard_split",
    Const (Bool true),
    text "Write one output file per F* source module instead of one file for \
the whole program. This is still a single whole-program run. For --codegen \
OCaml it exists because F*'s hand-written OCaml realizations reference modules \
Custard compiles, and a single output file would make those references circular; \
--odir names the directory the files are written to. For --codegen FSharp \
it does the same and additionally lists the files, in compile order, in the \
generated project. For the karamel backends it \
splits the single .krml into one karamel module per F* module, which is what \
karamel's -bundle and -no-prefix select on, and is required to reproduce a \
specified crate layout on the Rust path. For --codegen Cherry it instead \
writes the single C program as one file per F* module (FILE.M.c for the \
-o file FILE.c) plus FILE.c itself, so that a C compiler can build them in \
parallel.");

  ( noshort,
    "custard_unit",
    SimpleStr "name",
    text "Compile as a named Custard unit and write <name>.cui alongside the \
generated source. Downstream units pass that file to --custard_link to reuse \
this unit's code instead of compiling it again. Omit it to build a \
self-contained whole program.");

  ( noshort,
    "custard_init_globals",
    Const (Bool true),
    text "C and Cherry only. Always emit the unit's global initializer, \
<unit>_init_globals (custard_init_globals without --custard_unit), and \
always declare it in the generated header, even when no global of the unit \
needs initializing at run time; it is then a function that does nothing. \
The initializer is guarded, so calling it more than once is harmless. Code \
that embeds the generated C in a larger program, or loads it as a plugin, \
must call the initializer before using the unit. Without this option, a \
global whose value cannot be a C constant initializer is an error unless the \
output contains a generated main, which calls the initializer itself.");

  ( noshort,
    "custard_link",
    (* Custard section 116.  [ReverseAccumulated], because this is one of the
       few list options whose *order* is part of what it means: the generated
       [main] calls the linked units' global initializers in it, and a unit
       whose globals are computed from another's has to be initialized second.
       [Accumulated] prepends, so the order was the reverse of what the option
       documents and of what a user writing the flags in dependency order
       would expect. *)
    ReverseAccumulated (PathStr "file.cui"),
    text "Link against an already-compiled Custard unit. May be repeated. A \
definition exported by a linked unit is called rather than recompiled, and \
its layout decisions are adopted rather than re-derived.");

  ( noshort,
    "custard_extern_type",
    Accumulated (SimpleStr "Lid[=name][@header]"),
    text "Treat a type as declared by the target rather than by F*: emit no \
definition for it, spell it <name> if one is given, and include <header> in \
the generated C if one is given. May be repeated. This is for types whose \
representation is fixed outside F* and that cannot carry a [@@custard_extern] \
attribute, such as one declared in a library the program does not own.");

  ( noshort,
    "custard_krml_model",
    Accumulated (SimpleStr "Module"),
    text "Treat a module as one karamel models itself: emit neither its type declarations nor its definitions, and leave every use of them under the F* name, which is what karamel's Rust backend matches on. May be repeated. Only under --codegen KrmlRust; Pulse.Lib.Slice is registered already. See section 20 of doc/ref/custard.md.");

  ( noshort,
    "custard_no_unfold",
    Accumulated (SimpleStr "Lid"),
    text "Do not unfold this type abbreviation: emit it, and leave every use of it under its own name rather than replacing it by its body. The way to give a monomorphic instance of a polymorphic type a name of its own, which on the karamel path is the name of the emitted C struct. May be repeated. See section 77 of doc/ref/custard.md.");

  ( noshort,
    "custard_dump_cui",
    Const (Bool true),
    text "Print a readable rendering of the unit interfaces this run writes \
and reads");

  ( 'd',
    "",
    PostProcessed (
      (fun o ->
        Debug.enable ();
        o), Const (Bool true)),
    text "Enable general debugging, i.e. increase verbosity.");

  ( noshort,
    "debug",
    PostProcessed (
      (fun o ->
        let keys = as_comma_string_list o in
        Debug.enable_toggles keys;
        o), ReverseAccumulated (SimpleStr "debug toggles")),
    text "Enable specific debug toggles (comma-separated list of debug keys). You can \
          use a '-' at the beginning of a toggle to disable it instead.");

  ( noshort,
    "debug_all",
    PostProcessed (
      (fun o ->
        match o with
        | Bool true ->
          Debug.set_debug_all ();
          o
        | _ -> failwith "?"
        ), Const (Bool true)),
    text "Enable all debug toggles. WARNING: this will cause a lot of output!");

  ( noshort,
    "debug_all_modules",
    Const (Bool true),
    text "Enable to make the effect of --debug apply to every module processed by the compiler, \
          including dependencies.");

  ( noshort,
    "defensive",
    EnumStr ["no"; "warn"; "error"; "abort"],
    text "Enable several internal sanity checks, useful to track bugs and report issues."
    ^^ bulleted [
         text "if 'no', no checks are performed";
         text "if 'warn', checks are performed and raise a warning when they fail";
         text "if 'error, like 'warn', but the compiler raises a hard error instead";
         text "if 'abort, like 'warn', but the compiler immediately aborts on an error"
       ]
    ^/^ text "(default 'no')");

  ( noshort,
    "dep",
    EnumStr ["make"; "graph"; "full"; "raw"; "dune"],
    text "Output the transitive closure of the full dependency graph in several formats:"
    ^^ bulleted [
         text "'graph': a format suitable the 'dot' tool from 'GraphViz'";
         text "'full': a format suitable for 'make', including dependences for producing .ml and .krml files";
         text "'make': (deprecated) a format suitable for 'make', including only dependences among source files";
         text "'dune': a format suitable for 'dune', outputting (rule ...) stanzas";
       ]);

  ( noshort,
    "dump_ast",
    Const (Bool true),
    text "Dump the surface AST of the given file.");

  ( noshort,
    "dump_module",
    Accumulated (SimpleStr "module_name"),
    text "Print out this module as it passes through the compiler pipeline");

  ( noshort,
    "eager_subtyping",
    Const (Bool true),
    text "Try to solve subtyping constraints at each binder (loses precision but may be slightly more efficient)");

  ( noshort,
    "error_contexts",
    BoolStr,
    text "Print context information for each error or warning raised (default false)");

  ( noshort,
    "ext",
    PostProcessed (
      (fun o ->
        let parse_ext (s:string) : ML (list (string & string)) =
          let exts = Util.split s ";" in
          List.collect (fun s ->
            match Util.split s "=" with
            | [k;v] -> [(k,v)]
            | _ -> [s, "1"]) exts
        in
        as_comma_string_list o |> List.collect parse_ext |> List.iter (fun (k, v) -> Ext.set k v);
        o), ReverseAccumulated (SimpleStr "extension knobs")),
    text "These options are set in extensions option map. Keys are usually namespaces separated by \":\". \
          E.g., 'pulse:verbose=1;my:extension:option=xyz;foo:bar=baz'. \
          These options are typically interpreted by extensions. \
          Any later use of --ext over the same key overrides the old value. \
          An entry 'e' that is not of the form 'a=b' is treated as 'e=1', i.e., 'e' associated with string \"1\".");

  ( noshort,
    "expose_interfaces",
    Const (Bool true),
    text "Explicitly break the abstraction imposed by the interface of any implementation file that appears on the command line (use with care!)");

  ( noshort,
    "message_format",
    EnumStr ["human"; "json"; "github"; "auto"],
    text "Format of the messages emitted by F*. Using 'auto' will use human messages \
          unless the variable GITHUB_ACTIONS is non-empty, in which case 'github' is \
          used (default `auto`).");

  ( noshort,
    "hide_uvar_nums",
    Const (Bool true),
    text "Don't print unification variable numbers");

  ( noshort,
    "ide",
    Const (Bool true),
    text "JSON-based interactive mode for IDEs (used by VSCode, emacs, neovim, etc.)");

  ( noshort,
    "ide_id_info_off",
    Const (Bool true),
    text "Disable identifier tables in IDE mode (temporary workaround useful in Steel)");

  ( noshort,
    "include",
    ReverseAccumulated (PathStr "dir"),
    text "A directory in which to search for files included on the command line");

  ( noshort,
    "print",
    Const (Bool true),
    text "Parses and prettyprints the files included on the command line");

  ( noshort,
    "print_in_place",
    Const (Bool true),
    text "Parses and prettyprints in place the files included on the command line");

  ( 'f',
    "force",
    Const (Bool true),
    text "Force checking the files given as arguments even if they have valid checked files");

  ( noshort,
    "fuel",
    PostProcessed
        ((function | String s ->
                     let p f = Int (int_of_string f) in
                     let min, max =
                       match Util.split s "," with
                       | [f] -> f, f
                       | [f1;f2] -> f1, f2
                       | _ -> failwith "unexpected value for --fuel"
                     in
                     set_option "initial_fuel" (p min);
                     set_option "max_fuel" (p max);
                     String s
                   | _ -> failwith "impos"),
        SimpleStr "non-negative integer or pair of non-negative integers"),
    text "Set initial_fuel and max_fuel at once");

  ( noshort,
    "ifuel",
    PostProcessed
        ((function | String s ->
                     let p f = Int (int_of_string f) in
                     let min, max =
                       match Util.split s "," with
                       | [f] -> f, f
                       | [f1;f2] -> f1, f2
                       | _ -> failwith "unexpected value for --ifuel"
                     in
                     set_option "initial_ifuel" (p min);
                     set_option "max_ifuel" (p max);
                     String s
                   | _ -> failwith "impos"),
        SimpleStr "non-negative integer or pair of non-negative integers"),
    text "Set initial_ifuel and max_ifuel at once");

  ( noshort,
    "initial_fuel",
    IntStr "non-negative integer",
    text "Number of unrolling of recursive functions to try initially (default 2)");

  ( noshort,
    "initial_ifuel",
    IntStr "non-negative integer",
    text "Number of unrolling of inductive datatypes to try at first (default 1)");

  ( noshort,
    "keep_query_captions",
    BoolStr,
    text "Retain comments in the logged SMT queries (requires --log_queries or --log_failing_queries; default true)");

  ( noshort,
   "lang_extensions",
    Accumulated (SimpleStr "extension"),
    text "Automatically enable the given language extensions based on the file extension; the language extension's .cmxs must be on the include path or loaded with --load_cmxs");

  ( noshort,
    "lax",
    WithSideEffect ((fun () ->
      set_admit_smt_queries true;
      if warn_unsafe then option_warning_callback "lax"), Const (Bool true)),
    text "Run the lax-type checker only (admit all verification conditions)");

  ( noshort,
   "load",
    ReverseAccumulated (PathStr "module"),
    text "Load OCaml module, compiling it if necessary");

  ( noshort,
   "load_cmxs",
    ReverseAccumulated (PathStr "module"),
    text "Load compiled module, fails hard if the module is not already compiled");

  ( noshort,
    "log_types",
    Const (Bool true),
    text "Print types computed for data/val/let-bindings");

  ( noshort,
    "log_queries",
    Const (Bool true),
    text "Log the Z3 queries in several queries-*.smt2 files, as we go");

  ( noshort,
    "log_failing_queries",
    Const (Bool true),
    text "As --log_queries, but only save the failing queries. Each query is
    saved in its own file regardless of whether they were checked during the
    same invocation. The SMT2 file names begin with \"failedQueries\"");

  ( noshort,
    "max_fuel",
    IntStr "non-negative integer",
    text "Number of unrolling of recursive functions to try at most (default 8)");

  ( noshort,
    "max_ifuel",
    IntStr "non-negative integer",
    text "Number of unrolling of inductive datatypes to try at most (default 2)");

  ( noshort,
    "no_default_includes",
    WithSideEffect ((fun _ -> Find.set_no_default_includes true),
                    Const (Bool true)),
    text "Ignore the default module search paths");

  ( noshort,
    "no_prelude",
    Const (Bool true),
    text "Do not include the prelude module (FStar.Prelude) when checking the files \
          given in the command line. This is similar to attaching [@@\"no_prelude\"] to \
          the module.");

  ( noshort,
    "no_smt",
    Const (Bool true),
    text "Do not send any queries to the SMT solver, and fail on them instead");

  ( noshort,
    "normalize_pure_terms_for_extraction",
    Const (Bool true),
    text "Extract top-level pure terms after normalizing them. This can lead to very large code, but can result in more partial evaluation and compile-time specialization.");

  ( 'o',
    "output_to",
    PathStr "filename",
    text "Write output (checked file, depend file, extracted output, etc) to this file.");

  ( noshort,
    "odir",
    PostProcessed ((fun (Path s) ->
      (* Stateful, does not go to optionstate. *)
      Find.set_odir s;
      Unset), PathStr "dir"),
    text "Place output in directory  dir");

  ( noshort,
    "output_deps_to",
    PathStr "file",
    text "[Deprecated: use -o instead.] Output the result of --dep into this file instead of to standard output.");

  ( noshort,
    "output_ext",
    SimpleStr "ext",
    text "When used with --dep dune, controls the target file extension in generated rules. \
         The source file's extension is replaced by this value. \
         For example, --output_ext fst.checked turns Hello.fst into Hello.fst.checked. \
         The generated rules only check files, so the extension must end in \"checked\".");

  ( noshort,
    "prims",
    PathStr "file",
    text "Use a custom Prims.fst file. Do not use if you do not know exactly what you're doing.");

  ( noshort,
    "print_bound_var_types",
    Const (Bool true),
    text "Print the types of bound variables");

  ( noshort,
    "print_effect_args",
    Const (Bool true),
    text "Print inferred predicate transformers for all computation types");

  ( noshort,
    "print_expected_failures",
    Const (Bool true),
    text "Print the errors generated by declarations marked with expect_failure, \
          useful for debugging error locations");

  ( noshort,
    "print_full_names",
    Const (Bool true),
    text "Print full names of variables");

  ( noshort,
    "print_implicits",
    Const (Bool true),
    text "Print implicit arguments");

  ( noshort,
    "print_universes",
    Const (Bool true),
    text "Print universes");

  ( noshort,
    "print_z3_statistics",
    Const (Bool true),
    text "Print Z3 statistics for each SMT query (details such as relevant modules, facts, etc. for each proof)");

  ( noshort,
    "prn",
    Const (Bool true),
    text "Print full names (deprecated; use --print_full_names instead)");

  ( noshort,
    "proof_recovery",
    Const (Bool true),
    text "Proof recovery mode: before failing an SMT query, retry 3 times, increasing rlimits. \
     If the query goes through after retrying, verification will succeed, but a warning will be emitted. \
     This feature is useful to restore a project after some change to its libraries or F* upgrade. \
     Importantly, then, this option cannot be used in a pragma (#set-options, etc).");

  ( noshort,
    "quake",
    PostProcessed
        ((function | String s ->
                     let min, max, k = interp_quake_arg s in
                     set_option "quake_lo" (Int min);
                     set_option "quake_hi" (Int max);
                     set_option "quake_keep" (Bool k);
                     set_option "retry" (Bool false);
                     String s
                   | _ -> failwith "impos"),
        SimpleStr "positive integer or pair of positive integers"),
    text "Repeats SMT queries to check for robustness" ^^
    bulleted [
      text "--quake N/M repeats each query checks that it succeeds at least N out of M times, aborting early if possible";
      text "--quake N/M/k works as above, except it will unconditionally run M times";
      text "--quake N is an alias for --quake N/N";
      text "--quake N/k is an alias for --quake N/N/k";
    ] ^^
    text "Using --quake disables --retry. Queries from the smt_sync tactic are not quake-tested.");

  ( noshort,
    "query_cache",
    Const (Bool true),
    text "Keep a running cache of SMT queries to make verification faster. \
          Only available in the interactive mode. \
          NOTE: This feature is experimental and potentially unsound! Hence why
          it is not allowed in batch mode (where it is also less useful). If you
          find a query that is mistakenly accepted with the cache, please
          report a bug to the F* issue tracker on GitHub.");

  ( noshort,
    "query_stats",
    Const (Bool true),
    text "Print SMT query statistics");

  ( noshort,
    "export_docs",
    PathStr "path",
    text "Read a checked file and emit, on standard output, a versioned JSON \
          index of the documentation attached with the 'doc' attribute to the \
          public top-level declarations of that module. If the path names the \
          checked file of an implementation whose interface has also been \
          checked, the interface is used. This JSON is the supported way to \
          consume F* documentation; the checked file format is not.");

  ( noshort,
    "read_checked_file",
    PathStr "path",
    text "Read a checked file and dump it to standard output.");

  ( noshort,
    "read_krml_file",
    PathStr "path",
    text "Read a Karamel binary file (e.g. one written by --codegen KrmlC) and dump it to standard output.");

  ( noshort,
    "record_options",
    Const (Bool true),
    text "Record the state of options used to check each sigelt, useful \
          for the `check_with` attribute and metaprogramming. \
          Note that this implies a performance hit and increases the size of checked files.");

  ( noshort,
    "retry",
    PostProcessed
        ((function | Int i ->
                     set_option "quake_lo" (Int 1);
                     set_option "quake_hi" (Int i);
                     set_option "quake_keep" (Bool false);
                     set_option "retry" (Bool true);
                     Bool true
                   | _ -> failwith "impos"),
        IntStr "positive integer"),
    text "Retry each SMT query N times and succeed on the first try. Using --retry disables --quake.");

  ( noshort,
    "report_assumes",
     EnumStr ["warn"; "error"],
    text "Report every use of an escape hatch, include assume, admit, etc.");

  ( noshort,
    "silent",
    Const (Bool true),
    text "Disable all non-critical output");

  ( noshort,
    "smt",
    PathStr "path",
    text "Path to the Z3 SMT solver (we could eventually support other solvers)");

  ( noshort,
    "smtencoding.elim_box",
    BoolStr,
    text "Toggle a peephole optimization that eliminates redundant uses of boxing/unboxing in the SMT encoding (default 'false')");

  ( noshort,
    "smtencoding.nl_arith_repr",
    EnumStr ["native"; "wrapped"; "boxwrap"],
    text "Control the representation of non-linear arithmetic functions in the SMT encoding:" ^^
    bulleted [
      text "if 'boxwrap' use 'Prims.op_Star, Prims.op_Slash, Prims.op_Percent'";
      text "if 'native' use '*, div, mod'";
      text "if 'wrapped' use '_mul, _div, _mod : Int*Int -> Int'";
    ] ^^
    text "(default 'boxwrap')");

  ( noshort,
    "smtencoding.l_arith_repr",
    EnumStr ["native"; "boxwrap"],
    text "Toggle the representation of linear arithmetic functions in the SMT encoding:" ^^
    bulleted [
      text "if 'boxwrap', use 'Prims.op_Plus, Prims.op_Minus, Prims.op_Minus'";
      text "if 'native', use '+, -, -'";
    ] ^^
    text "(default 'boxwrap')");

  ( noshort,
    "stats",
    PostProcessed ((fun b ->
                      (match b with
                       | Bool true ->
                         Stats.enabled := true;
                         Stats.ever_enabled := true
                       | Bool false ->
                         Stats.enabled := false
                       | _ -> ());
                       b),
                  BoolStr),
    text "Print some statistics on the time spent in each phase of the compiler");

  ( noshort,
    "tactic_raw_binders",
    Const (Bool true),
    text "Do not use the lexical scope of tactics to improve binder names");

  ( noshort,
    "tactics_failhard",
    Const (Bool true),
    text "Do not recover from metaprogramming errors, and abort if one occurs");

  ( noshort,
    "tactics_info",
    Const (Bool true),
    text "Print some rough information on tactics, such as the time they take to run");

  ( noshort,
    "tactic_trace",
    Const (Bool true),
    text "Print a depth-indexed trace of tactic execution (Warning: very verbose)");

  ( noshort,
    "tactic_trace_d",
    IntStr "positive_integer",
    text "Trace tactics up to a certain binding depth");

  ( noshort,
    "__tactics_nbe",
    Const (Bool true),
    text "Use NBE to evaluate metaprograms (experimental)");

  ( noshort,
    "tcnorm",
    BoolStr,
    text "Attempt to normalize definitions marked as tcnorm (default 'true')");

  ( noshort,
    "timing",
    Const (Bool true),
    text "Print the time it takes to verify each top-level definition. \
          This is just an alias for an invocation of the profiler, so it may not work well if combined with --profile. \
          In particular, it implies --profile_group_by_decl.");

  ( noshort,
    "trace_error",
    Const (Bool true),
    text "Attach stack traces on errors");

  ( noshort,
    "ugly",
    Const (Bool true),
    text "Emit output formatted for debugging");

  ( noshort,
    "unthrottle_inductives",
    Const (Bool true),
    text "Let the SMT solver unfold inductive types to arbitrary depths (may affect verifier performance)");

  ( noshort,
    "unsafe_tactic_exec",
    Const (Bool true),
    text "Allow tactics to run external processes. WARNING: checking an untrusted F* file while \
          using this option can have disastrous effects.");

  ( noshort,
    "use_eq_at_higher_order",
    Const (Bool true),
    text "Use equality constraints when comparing higher-order types (Temporary)");

  ( noshort,
     "use_native_tactics",
     PathStr "path",
    text "Use compiled tactics from  path");

  ( noshort,
    "no_plugins",
    Const (Bool true),
    text "Do not run plugins natively and interpret them as usual instead");

  ( noshort,
    "no_tactics",
    Const (Bool true),
    text "Do not run the tactic engine before discharging a VC");

  ( noshort,
    "using_facts_from",
    ReverseAccumulated (SimpleStr "One or more space-separated occurrences of '[+|-]( * | namespace | fact id)'"),
    text "Prunes the context to include only the facts from the given namespace or fact id. \
          Facts can be include or excluded using the [+|-] qualifier. \
          For example --using_facts_from '* -FStarC.Reflection +FStarC.List -FStarC.List.Tot' will \
          remove all facts from FStarC.List.Tot.*, \
          retain all remaining facts from FStarC.List.*, \
          remove all facts from FStarC.Reflection.*, \
          and retain all the rest. \
          Note, the '+' is optional: --using_facts_from 'FStarC.List' is equivalent to --using_facts_from '+FStarC.List'. \
          Multiple uses of this option accumulate, e.g., --using_facts_from A --using_facts_from B is interpreted as --using_facts_from A^B.");

  ( noshort,
    "__temp_fast_implicits",
    Const (Bool true),
    text "This does nothing and will be removed");

  ( 'v',
    "version",
    WithSideEffect ((fun _ -> display_version(); exit 0),
                    (Const (Bool true))),
    text "Display version number");

  ( noshort,
    "warn_default_effects",
    Const (Bool true),
    text "Warn when (a -> b) is desugared to (a -> Tot b)");

  ( noshort,
    "z3cliopt",
    ReverseAccumulated (SimpleStr "option"),
    text "Z3 command line options");

  ( noshort,
    "z3smtopt",
    ReverseAccumulated (SimpleStr "option"),
    text "Z3 options in smt2 format");

  ( noshort,
    "z3refresh",
    Const (Bool true),
    text "Restart Z3 after each query; useful for ensuring proof robustness");

  ( noshort,
    "z3rlimit",
    IntStr "positive_integer",
    text "Set the Z3 per-query resource limit (default 5 units, taking roughtly 5s)");

  ( noshort,
    "z3rlimit_factor",
    IntStr "positive_integer",
    text "Set the Z3 per-query resource limit multiplier. (default 1)");

  ( noshort,
    "z3seed",
    IntStr "positive_integer",
    text "Set the Z3 random seed (default 0)");

  ( noshort,
    "z3version",
    SimpleStr "version",
    text "Set the version of Z3 that is to be used. Default: 5.3.0");

  ( noshort,
    "__no_positivity",
    WithSideEffect ((fun _ -> if warn_unsafe then option_warning_callback "__no_positivity"), Const (Bool true)),
    text "Don't check positivity of inductive types");

  ( noshort,
    "warn_error",
    ReverseAccumulated (SimpleStr ("")),
    text "The [-warn_error] option follows the OCaml syntax, namely:" ^^
    bulleted [
      text "[r] is a range of warnings (either a number [n], or a range [n..n])";
      text "[-r] silences range [r]";
      text "[+r] enables range [r] as warnings (NOTE: \"enabling\" an error will downgrade it to a warning)";
      text "[@r] makes range [r] fatal."
    ]);

  ( noshort,
    "use_nbe",
    BoolStr,
    text "Use normalization by evaluation as the default normalization strategy (default 'false')");

  ( noshort,
   "trivial_pre_for_unannotated_effectful_fns",
    BoolStr,
    text "Enforce trivial preconditions for unannotated effectful functions (default 'true')" );

  ( noshort,
   "with_fstarc",
    WithSideEffect ((fun _ -> Find.set_with_fstarc true),
                    Const (Bool true)),
    text "Expose compiler internal modules (FStarC namespace). Only for advanced plugins \
          you should probably not use it.");

  ( noshort,
    "__debug_embedding",
    WithSideEffect ((fun _ -> debug_embedding := true),
                   (Const (Bool true))),
    text "Debug messages for embeddings/unembeddings of natively compiled terms");

  ( noshort,
    "eager_embedding",
     WithSideEffect ((fun _ -> eager_embedding := true),
                      (Const (Bool true))),
    text "Eagerly embed and unembed terms to primitive operations and plugins: not recommended except for benchmarking");

  ( noshort,
    "profile_group_by_decl",
     Const (Bool true),
    text "Emit profiles grouped by declaration rather than by module");

  ( noshort,
    "profile_component",
    Accumulated (SimpleStr "One or more space-separated occurrences of '[+|-]( * | namespace | module | identifier)'"),
    text "Specific source locations in the compiler are instrumented with profiling counters. \
          Pass `--profile_component FStarC.TypeChecker` to enable all counters in the FStarC.TypeChecker namespace. \
          This option is a module or namespace selector, like many other options (e.g., `--using_facts_from`)");

  ( noshort,
    "profile",
    Accumulated (SimpleStr "One or more space-separated occurrences of '[+|-]( * | namespace | module)'"),
    text "Profiling can be enabled when the compiler is processing a given set of source modules. \
          Pass `--profile FStar.Pervasives` to enable profiling when the compiler is processing any module in FStar.Pervasives. \
          This option is a module or namespace selector, like many other options (e.g., `--using_facts_from`)");

  ( 'h',
    "help", Const (Bool true),
    text "Display this information");

  ( noshort,
    "list_debug_keys",
     WithSideEffect ((fun _ -> display_debug_keys(); exit 0),
                     (Const (Bool true))),
    text "List all debug keys and exit");

  ( noshort,
    "expand_include",
    SimpleStr "directory",
    text "Print all directories that would be transitively included (due to fstar.include files) \
          by including the given directory.");

  (* FIXME: all of these should really be modes, not a boolean option *)
  ( noshort,
    "list_plugins",
     Const (Bool true),
    text "List all registered plugins and exit");
  ( noshort,
    "locate",
     Const (Bool true),
    text "Print the root of the F* installation and exit");
  ( noshort,
    "locate_lib",
    Const (Bool true),
    text "Print the root of the F* library and exit");
  ( noshort,
    "locate_ocaml",
    Const (Bool true),
    text "Print the root of the built OCaml F* library and exit");
  ( noshort,
    "locate_file",
    SimpleStr "basename",
    text "Find a file in F*'s include path and print its absolute path, then exit");
  ( noshort,
    "locate_z3",
    SimpleStr "version",
    text "Locate the executable for a given Z3 version, then exit. \
          The output is either an absolute path, or a name that was found in the PATH. \
          Note: this is the Z3 executable that F* will attempt to call for the given version, \
          but the version check is not performed at this point.");
  ( noshort,
    "ocamlenv",
    WithSideEffect ((fun _ -> Format.print_error "--ocamlenv must be the first argument, see fstar.exe --help for details\n"; exit 1),
                     (Const (Bool true))),
    text "With no arguments: print shell code to set up an environment with the OCaml libraries in scope (similar to 'opam env'). \
          With arguments: run a command in that environment. \
          NOTE: this must be the FIRST argument passed to F* and other options are NOT processed.");
  ( noshort,
    "ocamlc",
    WithSideEffect ((fun _ -> Format.print_error "--ocamlc must be the first argument, see fstar.exe --help for details\n"; exit 1),
                     (Const (Bool true))),
    text "A helper. This runs 'ocamlc' in the environment set up by --ocamlenv, for building an F* application bytecode executable.");
  ( noshort,
    "ocamlopt",
    WithSideEffect ((fun _ -> Format.print_error "--ocamlopt must be the first argument, see fstar.exe --help for details\n"; exit 1),
                     (Const (Bool true))),
    text "A helper. This runs 'ocamlopt' in the environment set up by --ocamlenv, for building an F* application native executable.");
  ( noshort,
    "ocamlopt_plugin",
    WithSideEffect ((fun _ -> Format.print_error "--ocamlopt_plugin must be the first argument, see fstar.exe --help for details\n"; exit 1),
                     (Const (Bool true))),
    text "A helper. This runs 'ocamlopt' in the environment set up by --ocamlenv, for building an F* plugin.");
  ( noshort,
    "cc_plugin",
    WithSideEffect ((fun _ -> Format.print_error "--cc_plugin must be the first argument, see fstar.exe --help for details\n"; exit 1),
                     (Const (Bool true))),
    text "A helper. This runs the C compiler ($FSTAR_CC, or the one this compiler was built with) with the flags and include paths for building an F* plugin for a Cherry-built compiler from --codegen Plugin's C output.");
  ]

let specs (warn_unsafe:bool) : ML (list (FStarC.Getopt.opt & Pprint.document)) =
  List.map (fun (short, long, typ, doc) ->
            mk_spec (short, long, arg_spec_of_opt_type long typ), doc)
           (specs_with_types warn_unsafe)

// Several options can only be set at the time the process is created,
// and not controlled interactively via pragmas.
// Additionaly, the --smt option is a security concern.
let settable = function
    | "__temp_fast_implicits"
    | "abort_on"
    | "admit_except"
    | "admit_smt_queries"
    | "compat_pre_typed_indexed_effects"
    | "disallow_unification_guards"
    | "debug"
    | "debug_all"
    | "debug_all_modules"
    | "defensive"
    | "eager_subtyping"
    | "error_contexts"
    | "hide_uvar_nums"
    | "fuel"
    | "ext"
    | "ifuel"
    | "initial_fuel"
    | "initial_ifuel"
    | "ide_id_info_off"
    | "keep_query_captions"
    | "lang_extensions"
    | "lax"
    | "load"
    | "load_cmxs"
    | "log_queries"
    | "log_failing_queries"
    | "log_types"
    | "max_fuel"
    | "max_ifuel"
    | "no_plugins"
    | "__no_positivity"
    | "normalize_pure_terms_for_extraction"
    | "no_smt"
    | "no_tactics"
    | "print_bound_var_types"
    | "print_effect_args"
    | "print_expected_failures"
    | "print_full_names"
    | "print_implicits"
    | "print_universes"
    | "print_z3_statistics"
    | "prn"
    | "quake_lo"
    | "quake_hi"
    | "quake_keep"
    | "quake"
    | "query_cache"
    | "query_stats"
    | "record_options"
    | "retry"
    | "report_assumes"
    | "silent"
    | "smtencoding.elim_box"
    | "smtencoding.l_arith_repr"
    | "smtencoding.nl_arith_repr"
    | "stats"
    | "tactic_raw_binders"
    | "tactics_failhard"
    | "tactics_info"
    | "__tactics_nbe"
    | "tactic_trace"
    | "tactic_trace_d"
    | "tcnorm"
    | "timing"
    | "trace_error"
    | "ugly"
    | "unthrottle_inductives"
    | "use_eq_at_higher_order"
    | "using_facts_from"
    | "warn_error"
    | "z3cliopt"
    | "z3smtopt"
    | "z3refresh"
    | "z3rlimit"
    | "z3rlimit_factor"
    | "z3seed"
    | "z3version"
    | "trivial_pre_for_unannotated_effectful_fns"
    | "profile_group_by_decl"
    | "profile_component"
    | "profile" -> true
    | _ -> false

let all_specs = specs true
let all_specs_getopt = List.map fst all_specs

let all_specs_with_types = specs_with_types true
let settable_specs =
  all_specs |>
  List.map (fun spec ->
    let ((c, x, h), doc) = spec in
    if settable x
    then spec
    else
      let h' = match h with
               | ZeroArgs _ -> ZeroArgs (fun () -> raise (NotSettable x))
               | OneArg (_, k) -> OneArg ((fun s -> raise (NotSettable x)), k)
      in
      ((c, x, h'), doc)
  )

let help_for_option (s:string) : ML (option Pprint.document) =
  match all_specs |> List.filter (fun ((_, x, _), _) -> x = s) with
  | [] -> None
  | o::_ -> Some (usage_for o) // NB: there should be only one

/////////////////////////////////////////////////////////////////////////////////////////////////////////
//PUBLIC API
/////////////////////////////////////////////////////////////////////////////////////////////////////////
let set_error_flags_callback_aux,
    set_error_flags =
    let callback : ref (option (unit -> ML parse_cmdline_res)) = mk_ref None in
    let set f = callback := Some f in
    let call () =
      match !callback with
      | None -> failwith "Error flags callback not yet set"
      | Some f -> f ()
    in
    set, call

let set_error_flags_callback = set_error_flags_callback_aux
let display_usage () = display_usage_aux all_specs

let fstar_bin_directory = Util.get_exec_dir ()

let file_list_ : ref (list string) = mk_ref []

(* In `parse_filename_arg specs arg`:

   * `arg` is a filename argument to be parsed. If `arg` is of the
     form `@file`, then `file` is a response file, from which further
     arguments (including further options) are read. Nested response
     files (@ response file arguments within response files) are
     supported.

   * `specs` is the list of option specifications (- and --)

   * `enable_filenames` is a boolean, true if non-response file
   * filenames should be handled.

*)


let rec parse_filename_arg specs enable_filenames arg : ML parse_cmdline_res =
  if Util.starts_with arg "@"
  then begin
    // read and parse a response file
    let filename = Util.substring_from arg 1 in
    let lines = Util.file_get_lines filename in
    Getopt.parse_list specs (parse_filename_arg specs enable_filenames) lines
  end else begin
    if enable_filenames
    then file_list_ := !file_list_ @ [arg];
    Success
  end

(* A copy of the optionstate right after parsing the command line,
so we can reset back to it. *)
let parsed_args_state : ref (option history1) = mk_ref None

(* Section 13.6.  [--codegen Plugin] is an OCaml extraction set up as a plugin
   (a Cherry one under a Cherry compiler, section 13.8).

   A plugin is OCaml that is dynlinked into this very compiler, so it has to
   agree with the compiler's own extraction about every name and every data
   layout it shares.  A Custard-extracted compiler makes those decisions for
   the program it compiled, and records them in its unit interface; an
   independently extracted plugin would make different ones and the two
   would disagree silently.  So the plugin is compiled as a Custard unit
   linked against [fstarc.cui]: a definition the compiler already emitted is
   called, and anything else -- a library module the compiler never reached,
   for instance -- is compiled into the plugin itself, on demand.  That is the
   whole point of the unit mechanism (section 13), and it is why the compiler
   no longer has to carry the entire library's plugin flavour just in case.

   The plugin's own modules are the roots, twice over: as [--custard_entry],
   which is what makes their [@@plugin] definitions get registrations
   (section 13.3), and as [--custard_entry_module], which emits the rest of
   what they define, since a hand-written fixup or another plugin may call
   any of it.

   The unit is named after the first file, in the mangled spelling
   [Foo_Bar] (dots replaced by underscores), so that a Makefile saying [-o Foo.cmxs
   Foo.ml] keeps working.  A user who passes [--custard_unit] is taken at
   their word.

   Without an installed [fstarc.cui] -- a compiler that was not extracted by
   Custard -- there is nothing to link against and the plugin is compiled
   whole.  It will not load into such a compiler, but that is a property of
   the compiler, not something to fail here: [--codegen Plugin --dep] and the
   like still have to work. *)
let desugar_plugin_codegen () : ML unit =
  if get_codegen () = Some "Plugin" then begin
    let module_name_of_file (f:string) : ML string =
      let drop (suffix:string) (s:string) : ML string =
        if ends_with s suffix
        then substring s 0 (String.length s - String.length suffix)
        else s
      in
      (* A checked file is as good a command-line argument as a source file,
         and [tests/semiring] and [tests/tactics] both pass one: the extraction
         step has the checking step's output in hand and says so.  Stripping
         only the source extension left the module called
         [CanonCommSemiring.fst.checked]. *)
      Filepath.basename f |> drop ".checked" |> drop ".fsti" |> drop ".fst"
      |> Target.split_target |> fst
    in
    let mods = !file_list_ |> List.map module_name_of_file in
    (* The plugin's code is the compiler's own kind: OCaml for a .cmxs, or
       Cherry C for a shared object (section 13.8). *)
    set_option' ("codegen", String FStarC.Plugins.Base.plugin_codegen);
    if None? (get_custard_unit ()) then
      (match mods with
       | m :: _ -> set_option' ("custard_unit", String (Util.replace_chars m '.' "_"))
       | [] -> ());
    (* A Cherry plugin is a shared object, and the loader (cherry_dynlink in
       ulib/c/cherry.c) registers what it provides by calling the unit's
       initializer, which therefore has to exist whether or not any global
       needs one.  The OCaml backend ignores the option. *)
    set_option' ("custard_init_globals", Bool true);
    let add k xs =
      set_option' (k, List (as_list' (get_option k) @ List.map String xs))
    in
    add "custard_entry" mods;
    add "custard_entry_module" mods;
    (match Find.locate_fstarc_cui () with
     | Some cui -> add "custard_link" [cui]
     | None -> ());
    (* Generating a registration reaches the compiler's own modules -- the
       interpretation functions the normalizer calls, and the embeddings the
       plugin's argument types need -- so they have to be in this invocation's
       dependency graph, which is what --with_fstarc does.  Pulse's build says
       the same thing by hand (pulse/mk/checker.mk).

       --with_fstarc also puts the compiler's *prelude* on the path, and its
       bundle hashes are not the ones the plugin's own checked file was
       written against.  The library's checked files therefore go last, where
       they win, and --already_cached says that the rest of the graph is to be
       taken from its checked files rather than rechecked against a prelude it
       does not match.  The module on the command line is exempt from
       --already_cached by construction (see should_be_already_cached), so a
       plugin whose source changed is still the thing that gets extracted. *)
    Find.set_with_fstarc true;
    (match Find.lib_root () with
     | Some lib ->
       let checked = lib ^ "/ulib.checked" in
       if Filepath.file_exists checked then
         Find.set_include_path (Find.get_include_path () @ [checked])
     | None -> ());
    (* [parse_settings] reverses, so the *last* entry is consulted first: the
       catch-all goes in front, where a caller's own --already_cached still
       overrides it.  It cannot be conditional on the caller not having one --
       [mk/test.mk] passes [--already_cached Prims,FStar], and without the
       catch-all the compiler's own modules are rechecked against a prelude
       they do not match. *)
    let cached =
      match get_already_cached () with
      | None -> []
      | Some xs -> xs
    in
    set_option' ("already_cached", List (String "*" :: List.map String cached))
  end

let parse_cmd_line () =
  let res = Getopt.parse_cmdline all_specs_getopt (parse_filename_arg all_specs_getopt true) in
  let res =
    if res = Success
    then set_error_flags()
    else res
  in
  (* Set the include path, and check that they exist. We do the existence check
  here, and not in the handler for --include, to respect a --warn_error ignoring
  this warning. *)
  let () =
    let paths = as_list as_string (get_option "include") in
    paths |> List.iter (fun p -> !check_include_dir p);
    Find.set_include_path (Find.get_include_path () @ paths);
    (* Preserve command-line spelling for diagnostics; Find derives parent roots. *)
    Find.set_file_list !file_list_;
    ()
  in
  let () = desugar_plugin_codegen () in
  parsed_args_state := Some (snapshot_all ());
  res, !file_list_

let file_list () =
  !file_list_

let restore_cmd_line_options should_clear =
    (* Some options must be preserved because they can't be reset via #pragrams.
     * Add them here as needed. *)
    let old_verify_module = get_verify_module() in

    if should_clear then clear () else init ();
    match !parsed_args_state with
    | None -> failwith "impossible: restore_cmd_line_options before initial parsing"
    | Some h -> restore_all h;

    set_option' ("verify_module", List (List.map String old_verify_module));
    Success

let with_restored_cmd_line_options (f:unit -> ML 'a) : ML 'a =
  let snap = snapshot_all () in
  let h = !history in
  let _ = restore_cmd_line_options true in
  finally (fun _ -> history := h; restore_all snap) f

(* Basically returns true when the module is in the command line *)
let should_check m =
  let l = get_verify_module () in
  List.contains (String.lowercase m) l

let should_verify m =
  not (get_admit_smt_queries ()) && not (get_lax ()) && should_check m

(* Whether a checked file should be written for [fn].
  This is about the *file*, not the module: running
   [fstar.exe A.fst] verifies A.fsti too, but it must not write A.fsti.checked.
   Otherwise the contents of the interface's checked file would depend on which
   of the two files happened to be checked --- checking A.fst reveals the
   implementations of the modules A befriends. Only [fstar.exe A.fsti] writes
   A.fsti.checked. See #4399. *)
let should_write_checked_file fn =
  let base f = String.lowercase (Filepath.basename f) in
  file_list () |> List.existsb (fun f -> base f = base fn)

let module_name_eq m1 m2 = String.lowercase m1 = String.lowercase m2

let should_print_message m =
    if should_verify m
    then m <> "Prims"
    else false


let custom_prims () = get_prims()

//Used to parse the options of
//   --using_facts_from
//   --already_cached
let path_of_text text = String.split ['.'] text

let parse_settings ns : ML (list (list string & bool)) =
    let cache = HashTable.create 31 in
    let with_cache (f: string -> ML (list (list string & bool))) s : ML (list (list string & bool)) =
      match HashTable.try_find cache s with
      | Some s -> s
      | None ->
        let res = f s in
        HashTable.add cache s res;
        res
    in
    let parse_one_setting s =
        if s = "*" then ([], true)
        else if s = "-*" then ([], false)
        else if Util.starts_with s "-"
        then let path = path_of_text (Util.substring_from s 1) in
             (path, false)
        else let s = if Util.starts_with s "+"
                     then Util.substring_from s 1
                     else s in
             (path_of_text s, true)
    in
    ns |> List.collect (fun s ->
      let s = Util.trim_string s in
      if s = "" then []
      else with_cache (fun s ->
             let s = Util.replace_char s ' ' ',' in
             Util.splitlines s
             |> List.concatMap (fun s -> Util.split s ",")
             |> List.filter (fun s -> s <> "")
             |> List.map parse_one_setting) s)
             |> List.rev

let admit_smt_queries            () = get_admit_smt_queries           ()
let admit_except                 () = get_admit_except                ()

let compat_pre_typed_indexed_effects () = get_compat_pre_typed_indexed_effects ()

let disallow_unification_guards  () = get_disallow_unification_guards    ()
let cache_checked_modules        () = get_cache_checked_modules       ()
let cache_off                    () = get_cache_off                   ()
let print_cache_version          () = get_print_cache_version         ()

let parse_codegen =
  function
  | "OCaml" -> Some OCaml
  | "FSharp" -> Some FSharp
  | "KrmlC" -> Some KrmlC
  | "KrmlRust" -> Some KrmlRust
  | "C" -> Some C
  | "Cherry" -> Some Cherry
  (* Desugared to OCaml by [desugar_plugin_codegen]. *)
  | "Plugin" -> Some OCaml
  | _ -> None

let print_codegen =
  function
  | OCaml -> "OCaml"
  | FSharp -> "FSharp"
  | KrmlC -> "KrmlC"
  | KrmlRust -> "KrmlRust"
  | C -> "C"
  | Cherry -> "Cherry"

let codegen                      () =
    Option.map (fun s -> parse_codegen s |> Some?.v)
               (get_codegen())

let codegen_krml                 () =
  match codegen () with
  | Some KrmlC | Some KrmlRust -> true
  | _ -> false

let codegen_name                 () =
  match codegen () with
  | Some c -> print_codegen c
  | None -> ""

let codegen_target               () =
  let lang =
    match codegen () with
    | Some C | Some KrmlC -> Some "c"
    (* Cherry extends C, so it falls back to the C files. *)
    | Some Cherry -> Some "c.cherry"
    | Some KrmlRust -> Some "rust"
    | Some OCaml -> Some "ocaml"
    | Some FSharp -> Some "fsharp"
    | None -> None
  in
  let user =
    match get_target () with
    | None -> None
    | Some s ->
      match Target.parse_tag s with
      | Some t -> t
      | None -> failwith ("--target: not a valid tag: " ^ s)
  in
  Target.join user lang

let custard_entries              () = get_custard_entry ()
let custard_entrypoint_files     () = get_custard_entrypoints ()
let custard_entry_modules        () = get_custard_entry_module ()
let custard_c_no_prefix          () = get_custard_c_no_prefix ()
let custard_static_header        () = get_custard_static_header ()
let custard_hoist_locals         () = get_custard_hoist_locals ()
let custard_init_locals          () = get_custard_init_locals ()
let custard_early_return         () = get_custard_early_return ()
let custard_line_comments        () = get_custard_line_comments ()
let custard_no_banner            () = get_custard_no_banner ()
let custard_c_bool_type          () = get_custard_c_bool_type ()
let custard_c_true               () = get_custard_c_true ()
let custard_c_false              () = get_custard_c_false ()
let custard_main                 () = get_custard_main ()
let custard_dump_ir              () = get_custard_dump_ir ()
let custard_dump_specializations () = get_custard_dump_specializations ()
let custard_dump_layouts ()         = get_custard_dump_layouts ()
let custard_type_stats ()           = get_custard_type_stats ()
let custard_warn_any ()             = get_custard_warn_any ()
let custard_cherry_stack_mb      () = get_custard_cherry_stack_mb ()
let custard_fuel                 () = get_custard_fuel ()
let custard_max_specializations  () = get_custard_max_specializations ()
let custard_norm_budget          () = get_custard_norm_budget ()
let custard_monomorphize_types   () =
  match get_custard_monomorphize_types () with
  | Some b -> b
  | None -> (match codegen () with Some C | Some Cherry -> true | _ -> false)
let custard_int128               () = get_custard_int128 ()
let custard_sizet_32             () = get_custard_sizet_width () = "32"
let codegen_c                    () = match codegen () with
                                      | Some C | Some Cherry -> true
                                      | _ -> false
let custard_cherry               () = codegen () = Some Cherry
let custard_split                () = get_custard_split ()
let custard_unit                 () = get_custard_unit ()
let custard_init_globals         () = get_custard_init_globals ()
let custard_links                () = get_custard_link ()
let custard_extern_types         () = get_custard_extern_type ()
let custard_krml_models          () = get_custard_krml_model ()
let custard_no_unfolds           () = get_custard_no_unfold ()
let custard_dump_cui             () = get_custard_dump_cui ()

let profile_group_by_decl        () = get_profile_group_by_decl ()
let defensive                    () = get_defensive () <> "no"
let defensive_error              () = get_defensive () = "error"
let defensive_abort              () = get_defensive () = "abort"
let dep                          () = get_dep                         ()
let any_dump_module              () = Cons? (get_dump_module())
let dump_ast                     () = get_dump_ast()
let dump_module                  s  = get_dump_module() |> List.existsb (module_name_eq s)
let eager_subtyping              () = get_eager_subtyping()
let error_contexts               () = get_error_contexts              ()
let expose_interfaces            () = get_expose_interfaces          ()
let interactive                  () = get_ide ()
let message_format               () =
  match get_message_format () with
  | "auto" -> (
    if interactive () then Human
    else
    match Util.expand_environment_variable "GITHUB_ACTIONS" with
    | None
    | Some "" -> Human
    | Some _ -> Github
  )
  | "human" -> Human
  | "json" -> Json
  | "github" -> Github
  | illegal -> failwith ("print_issue: option `message_format` was expected to be `human` or `json`, not `" ^ illegal ^ "`. This should be impossible: `message_format` was supposed to be validated.")

let force                        () = get_force ()
let help                         () = get_help                        ()
let hide_uvar_nums               () = get_hide_uvar_nums              ()
let ide                          () = get_ide                         ()
let ide_id_info_off              () = get_ide_id_info_off             ()
let ide_file_name_st =
  let v = mk_ref (None #string) in
  let set f =
    match !v with
    | None -> v := Some f
    | Some _ -> failwith "ide_file_name_st already set" in
  let get () = !v in
  set, get
let set_ide_filename = fst ide_file_name_st
let ide_filename = snd ide_file_name_st
let print                        () = get_print                       ()
let print_in_place               () = get_print_in_place              ()
let initial_fuel                 () = min (get_initial_fuel ()) (get_max_fuel ())
let initial_ifuel                () = min (get_initial_ifuel ()) (get_max_ifuel ())
let lang_extensions              () = get_lang_extensions             ()
let load                         () = get_load                        ()
let load_cmxs                    () = get_load_cmxs                   ()
let log_queries                  () = get_log_queries                 ()
let log_failing_queries          () = get_log_failing_queries         ()
let keep_query_captions          () =
    get_keep_query_captions ()
    && (log_queries () || log_failing_queries ())

let log_types                    () = get_log_types                   ()
let max_fuel                     () = get_max_fuel                    ()
let max_ifuel                    () = get_max_ifuel                   ()
let normalize_pure_terms_for_extraction
                                 () = get_normalize_pure_terms_for_extraction ()
let no_prelude                   () = get_no_prelude                  ()
let no_plugins                   () = get_no_plugins                  ()
let no_smt                       () = get_no_smt                      ()

let ( ||| ) o x =
  match o with
  | None -> x
  | Some _ -> o

let output_to                    () = get_output_to                   ()
let output_deps_to               () = get_output_deps_to              () ||| output_to ()
let output_ext                   () = get_output_ext                  ()

let overload_mode                () =
  match String.lowercase (Ext.get "fstar:overload") with
  (* The empty string is what Ext.get returns for an unset key, so the
     default is `compat`: among the candidates for a name, discard those
     whose types cannot fit the use site, then apply ordinary scope order
     to what is left. `off` skips the discarding, recovering scope order
     alone, and `strict` reports the leftover ambiguities instead of
     resolving them. *)
  | "" | "compat" | "on" | "true" | "1" -> Overload_compat
  | "off" | "false" | "0" -> Overload_off
  | "strict" -> Overload_strict
  | illegal ->
    failwith ("Option `--ext fstar:overload` expects one of `off`, `compat` or \
               `strict`, but got `" ^ illegal ^ "`")

let ugly                         () = get_ugly                        ()
let print_bound_var_types        () = get_print_bound_var_types       ()
let print_effect_args            () = get_print_effect_args           ()
let print_expected_failures      () = get_print_expected_failures     ()
let print_implicits              () = get_print_implicits             ()
let print_real_names             () = get_prn () || get_print_full_names()
let print_universes              () = get_print_universes             ()
let print_z3_statistics          () = get_print_z3_statistics         ()
let proof_recovery               () = get_proof_recovery              ()
let quake_lo                     () = get_quake_lo                    ()
let quake_hi                     () = get_quake_hi                    ()
let quake_keep                   () = get_quake_keep                  ()
let query_cache                  () = get_query_cache                 ()
let query_stats                  () = get_query_stats                 ()
let export_docs                  () = get_export_docs                 ()
let read_checked_file            () = get_read_checked_file           ()
let read_krml_file               () = get_read_krml_file              ()
let list_plugins                 () = get_list_plugins                ()
let expand_include               () = get_expand_include              ()
let locate                       () = get_locate                      ()
let locate_lib                   () = get_locate_lib                  ()
let locate_ocaml                 () = get_locate_ocaml                ()
let locate_file                  () = get_locate_file                 ()
let locate_z3                    () = get_locate_z3                   ()
let record_options               () = get_record_options              ()
let retry                        () = get_retry                       ()
let report_assumes               () = get_report_assumes              ()
let silent                       () = get_silent                      ()
let smt                          () = get_smt                         ()
let smtencoding_elim_box         () = get_smtencoding_elim_box        ()
let smtencoding_nl_arith_native  () = get_smtencoding_nl_arith_repr () = "native"
let smtencoding_nl_arith_wrapped () = get_smtencoding_nl_arith_repr () = "wrapped"
let smtencoding_nl_arith_default () = get_smtencoding_nl_arith_repr () = "boxwrap"
let smtencoding_l_arith_native   () = get_smtencoding_l_arith_repr () = "native"
let smtencoding_l_arith_default  () = get_smtencoding_l_arith_repr () = "boxwrap"

let stats                        () = get_stats ()
let tactic_raw_binders           () = get_tactic_raw_binders          ()
let tactics_failhard             () = get_tactics_failhard            ()
let tactics_info                 () = get_tactics_info                ()
let tactic_trace                 () = get_tactic_trace                ()
let tactic_trace_d               () = get_tactic_trace_d              ()
let tactics_nbe                  () = get_tactics_nbe                 ()
let tcnorm                       () = get_tcnorm                      ()
let timing                       () = get_timing                      ()
let trace_error                  () = get_trace_error                 ()
let unthrottle_inductives        () = get_unthrottle_inductives       ()
let unsafe_tactic_exec           () = get_unsafe_tactic_exec          ()
let use_eq_at_higher_order       () = get_use_eq_at_higher_order      ()
let use_native_tactics           () = get_use_native_tactics          ()
let use_tactics                  () = not (get_no_tactics             ())
let using_facts_from             () =
    match get_using_facts_from () with
    | None -> [ [], true ] //if not set, then retain all facts
    | Some ns -> parse_settings ns
let warn_default_effects         () = get_warn_default_effects        ()
let warn_error                   () = String.concat " " (get_warn_error())
let z3_cliopt                    () = get_z3cliopt                    ()
let z3_smtopt                    () = get_z3smtopt                    ()
let z3_refresh                   () = get_z3refresh                   ()
let z3_rlimit                    () = get_z3rlimit                    ()
let z3_rlimit_factor             () = get_z3rlimit_factor             ()
let z3_seed                      () = get_z3seed                      ()
let z3_version                   () = get_z3version                   ()
let no_positivity                () = get_no_positivity               ()
let use_nbe                      () = get_use_nbe                     ()
let trivial_pre_for_unannotated_effectful_fns
                                 () = get_trivial_pre_for_unannotated_effectful_fns ()

let debug_keys                   () = lookup_opt "debug" as_comma_string_list
let debug_all                    () = lookup_opt "debug_all" as_bool
let debug_all_modules            () = lookup_opt "debug_all_modules" as_bool

let with_saved_options (f: unit -> ML 'a) : ML 'a =
  // take some care to not mess up the stack on errors
  // (unless we're trying to track down an error)
  // TODO: This assumes `f` does not mess with the stack!
  if not (trace_error ()) then begin
      push ();
      let r = try Inr (f ()) with | ex -> Inl ex in
      pop ();
      match r with
      | Inr v  -> v
      | Inl ex -> raise ex
  end else begin
      push ();
      let retv = f () in
      pop ();
      retv
  end

let module_matches_namespace_filter m filter =
    let m = String.lowercase m in
    let setting = parse_settings filter in
    let m_components = path_of_text m in
    let rec matches_path m_components path =
        match m_components, path with
        | _, [] -> true
        | m::ms, p::ps -> m=String.lowercase p && matches_path ms ps
        | _ -> false
    in
    match setting
          |> Util.try_find
              (fun (path, _) -> matches_path m_components path)
    with
    | None -> false
    | Some (_, flag) -> flag

let matches_namespace_filter_opt m =
  function
  | None -> false
  | Some filter -> module_matches_namespace_filter m filter

let should_be_already_cached m =
  (* should_check is true for files in the command line,
  we exclude those from this check since they were explicitly
  requested. *)
  not (should_check m) && (
    match get_already_cached() with
    | None -> false
    | Some already_cached_setting ->
      module_matches_namespace_filter m already_cached_setting
  )


let profile_enabled modul_opt phase =
  match modul_opt with
  | None -> //the phase is not associated with a module
    matches_namespace_filter_opt phase (get_profile_component())

  | Some modul ->
    (matches_namespace_filter_opt modul (get_profile())
     && matches_namespace_filter_opt phase (get_profile_component()))

    // A special case for --timing: this option should print the time
    // taken for each top-level decl, so we enable the profiler only for
    // the FStarC.TypeChecker.process_one_decl phase, and only for those
    // modules given in the command line.
    || (timing ()
        && phase = "FStarC.TypeChecker.Tc.process_one_decl"
        && should_check modul)

exception File_argument of string

let set_options s =
    try
        if s = ""
        then Success
        else let settable_specs = List.map fst settable_specs in
             let res = Getopt.parse_string settable_specs (fun s -> raise (File_argument s); Error ("set_options with file argument", "")) s in
             if res=Success
             then set_error_flags()
             else res
    with
    | File_argument s -> Getopt.Error (Format.fmt1 "File %s is not a valid option" s, "")

let with_options s f =
  with_saved_options (fun () ->
    ignore (set_options s);
    f ())

let get_vconfig () =
  let vcfg = {
    initial_fuel                              = get_initial_fuel ();
    max_fuel                                  = get_max_fuel ();
    initial_ifuel                             = get_initial_ifuel ();
    max_ifuel                                 = get_max_ifuel ();
    no_smt                                    = get_no_smt ();
    quake_lo                                  = get_quake_lo ();
    quake_hi                                  = get_quake_hi ();
    quake_keep                                = get_quake_keep ();
    retry                                     = get_retry ();
    smtencoding_elim_box                      = get_smtencoding_elim_box ();
    smtencoding_nl_arith_repr                 = get_smtencoding_nl_arith_repr ();
    smtencoding_l_arith_repr                  = get_smtencoding_l_arith_repr ();
    tcnorm                                    = get_tcnorm ();
    no_plugins                                = get_no_plugins ();
    no_tactics                                = get_no_tactics ();
    z3cliopt                                  = get_z3cliopt ();
    z3smtopt                                  = get_z3smtopt ();
    z3refresh                                 = get_z3refresh ();
    z3rlimit                                  = get_z3rlimit ();
    z3rlimit_factor                           = get_z3rlimit_factor ();
    z3seed                                    = get_z3seed ();
    z3version                                 = get_z3version ();
    trivial_pre_for_unannotated_effectful_fns = get_trivial_pre_for_unannotated_effectful_fns ();
  }
  in
  vcfg

let set_vconfig (vcfg:vconfig) : ML unit =
  let option_as (tag : 'a -> option_val) (o : option 'a) : option_val =
    match o with
    | None -> Unset
    | Some s -> tag s
  in
  set_option "initial_fuel"                              (Int vcfg.initial_fuel);
  set_option "max_fuel"                                  (Int vcfg.max_fuel);
  set_option "initial_ifuel"                             (Int vcfg.initial_ifuel);
  set_option "max_ifuel"                                 (Int vcfg.max_ifuel);
  set_option "no_smt"                                    (Bool vcfg.no_smt);
  set_option "quake_lo"                                  (Int vcfg.quake_lo);
  set_option "quake_hi"                                  (Int vcfg.quake_hi);
  set_option "quake_keep"                                (Bool vcfg.quake_keep);
  set_option "retry"                                     (Bool vcfg.retry);
  set_option "smtencoding.elim_box"                      (Bool vcfg.smtencoding_elim_box);
  set_option "smtencoding.nl_arith_repr"                 (String vcfg.smtencoding_nl_arith_repr);
  set_option "smtencoding.l_arith_repr"                  (String vcfg.smtencoding_l_arith_repr);
  set_option "tcnorm"                                    (Bool vcfg.tcnorm);
  set_option "no_plugins"                                (Bool vcfg.no_plugins);
  set_option "no_tactics"                                (Bool vcfg.no_tactics);
  set_option "z3cliopt"                                  (List (List.map String vcfg.z3cliopt));
  set_option "z3smtopt"                                  (List (List.map String vcfg.z3smtopt));
  set_option "z3refresh"                                 (Bool vcfg.z3refresh);
  set_option "z3rlimit"                                  (Int vcfg.z3rlimit);
  set_option "z3rlimit_factor"                           (Int vcfg.z3rlimit_factor);
  set_option "z3seed"                                    (Int vcfg.z3seed);
  set_option "z3version"                                 (String vcfg.z3version);
  set_option "trivial_pre_for_unannotated_effectful_fns" (Bool vcfg.trivial_pre_for_unannotated_effectful_fns);
  ()

instance showable_codegen_t : showable codegen_t = {
  show = print_codegen;
}
