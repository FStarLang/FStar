module FStarC.TypeChecker.Cfg

open FStarC.Syntax.Util
open FStar.String
open FStarC.Errors
open FStarC.Syntax.Subst
open FStarC.TypeChecker.Primops
open FStarC.Class.Deq
open FStar.Char
open FStarC
open FStarC.Effect
open FStarC.List
open FStarC.String
open FStarC.Const
open FStarC.Syntax
open FStarC.Syntax.Syntax
open FStarC.TypeChecker
open FStarC.TypeChecker.Env

open FStarC.Class.Show

module BU  = FStarC.Util
module PC  = FStarC.Parser.Const
module U   = FStarC.Syntax.Util
module I   = FStarC.Ident

let steps_to_string f : ML string =
  let format_opt (f:'a -> string) (o:option 'a) =
    match o with
    | None -> "None"
    | Some x -> "Some ("^ f x ^ ")"
  in
  let b = string_of_bool in
  Format.fmt
  "{\n\
    beta = %s;\n\
    iota = %s;\n\
    zeta = %s;\n\
    zeta_full = %s;\n\
    weak = %s;\n\
    hnf  = %s;\n\
    primops = %s;\n\
    unrepresentable_primops = %s;\n\
    do_not_unfold_pure_lets = %s;\n\
    unfold_until = %s;\n\
    unfold_only = %s;\n\
    unfold_once = %s;\n\
    unfold_fully = %s;\n\
    unfold_attr = %s;\n\
    unfold_qual = %s;\n\
    unfold_namespace = %s;\n\
    dont_unfold_attr = %s;\n\
    pure_subterms_within_computations = %s;\n\
    simplify = %s;\n\
    erase_universes = %s;\n\
    allow_unbound_universes = %s;\n\
    reify_ = %s;\n\
    compress_uvars = %s;\n\
    no_full_norm = %s;\n\
    check_no_uvars = %s;\n\
    unmeta = %s;\n\
    unascribe = %s;\n\
    in_full_norm_request = %s;\n\
    weakly_reduce_scrutinee = %s;\n\
    for_extraction = %s;\n\
    unrefine = %s;\n\
    default_univs_to_zero = %s;\n\
    tactics = %s;\n\
    reduce_projections = %s;\n\
  }"
  [ f.beta |> show;
    f.iota |> show;
    f.zeta |> show;
    f.zeta_full |> show;
    f.weak |> show;
    f.hnf  |> show;
    f.primops |> show;
    f.unrepresentable_primops |> show;
    f.do_not_unfold_pure_lets |> show;
    f.unfold_until |> show;
    f.unfold_only |> show;
    f.unfold_once |> show;
    f.unfold_fully |> show;
    f.unfold_attr |> show;
    f.unfold_qual |> show;
    f.unfold_namespace |> show;
    f.dont_unfold_attr |> show;
    f.pure_subterms_within_computations |> show;
    f.simplify |> show;
    f.erase_universes |> show;
    f.allow_unbound_universes |> show;
    f.reify_ |> show;
    f.compress_uvars |> show;
    f.no_full_norm |> show;
    f.check_no_uvars |> show;
    f.unmeta |> show;
    f.unascribe |> show;
    f.in_full_norm_request |> show;
    f.weakly_reduce_scrutinee |> show;
    f.for_extraction |> show;
    f.unrefine |> show;
    f.default_univs_to_zero |> show;
    f.tactics |> show;
    f.reduce_projections |> show;
   ]

instance deq_fsteps : deq fsteps = {
  (=?) = (fun f1 f2 ->
            f1.beta =? f2.beta &&
            f1.iota =? f2.iota &&
            f1.zeta =? f2.zeta &&
            f1.zeta_full =? f2.zeta_full &&
            f1.weak =? f2.weak &&
            f1.hnf =? f2.hnf &&
            f1.primops =? f2.primops &&
            f1.unrepresentable_primops =? f2.unrepresentable_primops &&
            f1.do_not_unfold_pure_lets =? f2.do_not_unfold_pure_lets &&
            f1.unfold_until =? f2.unfold_until &&
            f1.unfold_only =? f2.unfold_only &&
            f1.unfold_fully =? f2.unfold_fully &&
            f1.unfold_attr =? f2.unfold_attr &&
            f1.unfold_qual =? f2.unfold_qual &&
            f1.unfold_namespace =? f2.unfold_namespace &&
            f1.dont_unfold_attr =? f2.dont_unfold_attr &&
            f1.pure_subterms_within_computations =? f2.pure_subterms_within_computations &&
            f1.simplify =? f2.simplify &&
            f1.erase_universes =? f2.erase_universes &&
            f1.allow_unbound_universes =? f2.allow_unbound_universes &&
            f1.reify_ =? f2.reify_ &&
            f1.compress_uvars =? f2.compress_uvars &&
            f1.no_full_norm =? f2.no_full_norm &&
            f1.check_no_uvars =? f2.check_no_uvars &&
            f1.unmeta =? f2.unmeta &&
            f1.unascribe =? f2.unascribe &&
            f1.in_full_norm_request =? f2.in_full_norm_request &&
            f1.weakly_reduce_scrutinee =? f2.weakly_reduce_scrutinee &&
            f1.nbe_step =? f2.nbe_step &&
            f1.for_extraction =? f2.for_extraction &&
            f1.unrefine =? f2.unrefine &&
            f1.default_univs_to_zero =? f2.default_univs_to_zero &&
            f1.tactics =? f2.tactics &&
            f1.reduce_projections =? f2.reduce_projections
            );
}

let default_steps : fsteps = {
    beta = true;
    iota = true;
    zeta = true;
    zeta_full = false;
    weak = false;
    hnf  = false;
    primops = false;
    unrepresentable_primops = true;
    do_not_unfold_pure_lets = false;
    unfold_until = None;
    unfold_only = None;
    unfold_once = None;
    unfold_fully = None;
    unfold_attr = None;
    unfold_qual = None;
    unfold_namespace = None;
    dont_unfold_attr = None;
    pure_subterms_within_computations = false;
    simplify = false;
    erase_universes = false;
    allow_unbound_universes = false;
    reify_ = false;
    compress_uvars = false;
    no_full_norm = false;
    check_no_uvars = false;
    unmeta = false;
    unascribe = false;
    in_full_norm_request = false;
    weakly_reduce_scrutinee = true;
    nbe_step = false;
    for_extraction = false;
    unrefine = false;
    default_univs_to_zero = false;
    tactics = false;
    reduce_projections = false;
}

let fstep_add_one s fs : ML fsteps =
  let optlist = function None -> [] | Some xs -> xs in
    match s with
    | Beta -> { fs with beta = true }
    | Iota -> { fs with iota = true }
    | Zeta -> { fs with zeta = true }
    | ZetaFull -> { fs with zeta_full = true }
    | Exclude Beta -> { fs with beta = false }
    | Exclude Iota -> { fs with iota = false }
    | Exclude Zeta -> { fs with zeta = false }
    | Exclude _ -> failwith "Bad exclude"
    | Weak -> { fs with weak = true }
    | HNF -> { fs with hnf = true }
    | Primops -> { fs with primops = true }
    | SafePrimops -> { fs with primops = true; unrepresentable_primops = false }
    | Eager_unfolding -> fs // eager_unfolding is not a step
    | Inlining -> fs // not a step // ZP : Adding qualification because of name clash
    | DoNotUnfoldPureLets ->  { fs with do_not_unfold_pure_lets = true }
    | UnfoldUntil d -> { fs with unfold_until = Some d }
    | UnfoldOnly  lids ->    { fs with unfold_only      = Some <| optlist fs.unfold_only      @ lids }
    | UnfoldOnce  lids ->    { fs with unfold_once      = Some <| optlist fs.unfold_once      @ lids }
    | UnfoldFully lids ->    { fs with unfold_fully     = Some <| optlist fs.unfold_fully     @ lids }
    | UnfoldAttr  lids ->    { fs with unfold_attr      = Some <| optlist fs.unfold_attr      @ lids }
    | DontUnfoldAttr lids -> { fs with dont_unfold_attr = Some <| optlist fs.dont_unfold_attr @ lids }
    | UnfoldQual  strs ->
      let fs = { fs with unfold_qual  = Some strs } in
      if List.contains "pure_subterms_within_computations" strs
      then {fs with pure_subterms_within_computations = true}
      else fs
    | UnfoldNamespace strs ->
     { fs with unfold_namespace =
         Some (List.map (fun s -> (Ident.path_of_text s, true)) strs, false) }
    | PureSubtermsWithinComputations ->  { fs with pure_subterms_within_computations = true }
    | Simplify ->  { fs with simplify = true }
    | EraseUniverses ->  { fs with erase_universes = true }
    | AllowUnboundUniverses ->  { fs with allow_unbound_universes = true }
    | Reify ->  { fs with reify_ = true }
    | CompressUvars ->  { fs with compress_uvars = true }
    | NoFullNorm ->  { fs with no_full_norm = true }
    | CheckNoUvars ->  { fs with check_no_uvars = true }
    | Unmeta ->  { fs with unmeta = true }
    | Unascribe ->  { fs with unascribe = true }
    | NBE -> {fs with nbe_step = true }
    | ForExtraction -> {fs with for_extraction = true }
    | Unrefine -> {fs with unrefine = true }
    | NormDebug -> fs // handled above, affects only dbg flags
    | DefaultUnivsToZero -> {fs with default_univs_to_zero = true}
    | Tactics -> { fs with tactics = true }
    | ReduceProjections -> {fs with reduce_projections = true}

let to_fsteps (s : list step) : ML fsteps =
    List.fold_right fstep_add_one s default_steps

let no_debug_switches = {
    gen              = false;
    top              = false;
    cfg              = false;
    primop           = false;
    unfolding        = false;
    b380             = false;
    wpe              = false;
    norm_delayed     = false;
    print_normalized = false;
    debug_nbe        = false;
    erase_erasable_args = false;
}

(* Primitive step sets, keyed by the hash of the name: most lookups are of
   names that have no step, which then cost no string comparison. *)
let empty_prim_steps () : ML prim_step_set =
    HashMap.empty

let add_step (s : primitive_step) (ss : prim_step_set) : ML prim_step_set =
    HashMap.add s.name s ss

(* The steps of both, those of [s1] taking precedence. *)
let merge_steps (s1 : prim_step_set) (s2 : prim_step_set) : ML prim_step_set =
    HashMap.fold (fun k v m -> HashMap.add k v m) s1 s2

(* In decreasing order of name. *)
let prim_step_values (s : prim_step_set) : ML (list primitive_step) =
    BU.sort_with (fun p1 p2 -> String.compare (I.string_of_lid p2.Primops.Base.name) (I.string_of_lid p1.Primops.Base.name))
      (HashMap.fold (fun _ v a -> v::a) s [])

let add_steps (m : prim_step_set) (l : list primitive_step) : ML prim_step_set =
    List.fold_right add_step l m

let prim_from_list (l : list primitive_step) : ML prim_step_set =
    add_steps (empty_prim_steps ()) l
(* / Primitive step sets *)

(* Turn the lists into psmap sets, for efficiency of lookup *)
let built_in_primitive_steps = prim_from_list built_in_primitive_steps_list
let simplification_steps = prim_from_list simplification_ops_list

instance showable_cfg : showable cfg = {
  show = (fun cfg ->
             String.concat "\n"
                 ["{";
                 Format.fmt1 "  steps = %s;" (steps_to_string cfg.steps);
                 Format.fmt1 "  delta_level = %s;" (show cfg.delta_level);
                 "}" ]);
}

let cfg_env cfg = cfg.tcenv

let find_prim_step cfg fv : ML (option primitive_step) =
    let r =
      match HashMap.lookup fv.fv_name cfg.primitive_steps with
      | None -> cfg.env_dependent_steps cfg.tcenv fv.fv_name
      | r -> r
    in
    match r with
    | Some ps when ps.unrepresentable_result && not cfg.steps.unrepresentable_primops -> None
    | r -> r

let is_prim_step cfg fv : ML bool =
    Some? (find_prim_step cfg fv)

let is_built_in_primop fv : ML bool =
    HashMap.mem fv.fv_name built_in_primitive_steps

[@@FStar.Attributes.custard_inline]
let log cfg (f: unit -> ML unit) : ML unit =
    if cfg.debug.gen then f () else ()

[@@FStar.Attributes.custard_inline]
let log_top cfg (f: unit -> ML unit) : ML unit =
    if cfg.debug.top then f () else ()

[@@FStar.Attributes.custard_inline]
let log_cfg cfg (f: unit -> ML unit) : ML unit =
    if cfg.debug.cfg then f () else ()

[@@FStar.Attributes.custard_inline]
let log_primops cfg (f: unit -> ML unit) : ML unit =
    if cfg.debug.primop then f () else ()

let dbg_unfolding = Debug.get_toggle "Unfolding"
[@@FStar.Attributes.custard_inline]
let log_unfolding cfg (f: unit -> ML unit) : ML unit =
  if !dbg_unfolding then f () else ()

[@@FStar.Attributes.custard_inline]
let log_nbe cfg (f: unit -> ML unit) : ML unit =
    if cfg.debug.debug_nbe then f ()

(* Profiling the time each different primitive step consumes *)
let primop_time_map : HashTable.t string int = HashTable.create 50

let primop_time_reset () : ML unit =
    HashTable.clear primop_time_map

let primop_time_count (nm : string) (ns : int) : ML unit =
    match HashTable.try_find primop_time_map nm with
    | None     -> HashTable.add primop_time_map nm ns
    | Some ns0 -> HashTable.add primop_time_map nm (ns0 + ns)

let fixto n s : ML string =
    if String.length s < n
    then (make (n - String.length s) ' ') ^ s
    else s

let primop_time_report () : ML string =
    let pairs = HashTable.fold primop_time_map (fun nm ns rest -> (nm, ns)::rest) [] in
    let pairs = BU.sort_with (fun (_, t1) (_, t2) -> t1 - t2) pairs in
    List.fold_right (fun (nm, ns) rest -> (Format.fmt2 "%sms --- %s\n" (fixto 10 (show (ns / 1000000))) nm) ^ rest) pairs ""

let extendable_primops_dirty : ref bool = mk_ref true

(* Bumped whenever a registered primitive step changes, so that caches
   built on top of [cached_steps] know to rebuild. *)
let prim_steps_generation : ref int = mk_ref 0

let invalidate_prim_steps () : ML unit =
    extendable_primops_dirty := true;
    prim_steps_generation := !prim_steps_generation + 1

type register_prim_step_t = primitive_step -> ML unit
type retrieve_prim_step_t = unit -> ML prim_step_set
let mk_extendable_primop_set ()
  : ML (register_prim_step_t
      & retrieve_prim_step_t) =
  let steps = mk_ref (empty_prim_steps ()) in
  let register (p:primitive_step) =
      invalidate_prim_steps ();
      steps := add_step p !steps
  in
  let retrieve () = !steps
  in
  register, retrieve

let plugins = mk_extendable_primop_set ()
let extra_steps = mk_extendable_primop_set ()

let register_plugin (p:primitive_step) : ML unit = fst plugins p
let retrieve_plugins () : ML prim_step_set =
    if Options.no_plugins ()
    then empty_prim_steps ()
    else snd plugins ()

let register_extra_step  p : ML unit = fst extra_steps p
let retrieve_extra_steps () : ML prim_step_set = snd extra_steps ()

let list_plugins () : ML (list primitive_step) =
    prim_step_values (retrieve_plugins ())

let list_extra_steps () : ML (list primitive_step) =
    prim_step_values (retrieve_extra_steps ())

let cached_steps : unit -> ML prim_step_set =
    let memo : ref prim_step_set = mk_ref (empty_prim_steps ()) in
    fun () ->
      if !extendable_primops_dirty
      then
        let steps =
          merge_steps built_in_primitive_steps
            (merge_steps (retrieve_plugins ())
                (retrieve_extra_steps ()))
        in
        (* The env-dependent steps take precedence over these; leave
           them out so [find_prim_step] falls through to them. *)
        let steps = List.fold_left (fun m l -> HashMap.remove l m)
                      steps Primops.env_dependent_op_lids in
        memo := steps;
        extendable_primops_dirty := false;
        steps
      else
      !memo

(* The env-dependent steps are looked up lazily, see [find_prim_step]. *)
let prim_steps_with (psteps : list primitive_step) : ML prim_step_set =
    add_steps (cached_steps ()) psteps

let mk_cached_prim_steps (f : unit -> ML (list primitive_step))
  : ML (unit -> ML prim_step_set) =
    let memo : ref (option (int & bool & prim_step_set)) = mk_ref None in
    fun () ->
      let gen = !prim_steps_generation in
      let no_plugins = Options.no_plugins () in
      match !memo with
      | Some (g, np, s) when g = gen && np = no_plugins -> s
      | _ ->
        let s = prim_steps_with (f ()) in
        memo := Some (gen, no_plugins, s);
        s

let add_nbe s : ML fsteps = // ZP : Turns nbe flag on, to be used as the default norm strategy
    if Options.use_nbe ()
    then { s with nbe_step = true }
    else s

let dbg_Norm = Debug.get_toggle "Norm"
let dbg_NormTop = Debug.get_toggle "NormTop"
let dbg_NormCfg = Debug.get_toggle "NormCfg"
let dbg_Primops = Debug.get_toggle "Primops"
let dbg_Unfolding = Debug.get_toggle "Unfolding"
let dbg_380 = Debug.get_toggle "380"
let dbg_WPE = Debug.get_toggle "WPE"
let dbg_NormDelayed = Debug.get_toggle "NormDelayed"
let dbg_print_normalized = Debug.get_toggle "print_normalized_terms"
let dbg_NBE = Debug.get_toggle "NBE"
let dbg_UNSOUND_EraseErasableArgs = Debug.get_toggle "UNSOUND_EraseErasableArgs"

(* What [config_with_prim_step_set] derives from the steps alone: the delta
   levels, the flags, whether [NormDebug] is set, and [normalize_pure_lets]. *)
let translate_steps (s : list step) : ML (list delta_level & fsteps & bool & bool) =
    let d = s |> List.collect (function
        | UnfoldUntil k -> [Env.Unfold k]
        | Eager_unfolding -> [Env.Eager_unfolding_only]
        | UnfoldQual l when List.contains "unfold" l ->
          [Env.Eager_unfolding_only]
        | Inlining -> [Env.InliningDelta]
        | UnfoldQual l when List.contains "inline_for_extraction" l ->
          [Env.InliningDelta]
        | _ -> []) |> List.unique in
    let d = match d with
        | [] -> [Env.NoDelta]
        | _ -> d in
    let steps = to_fsteps s |> add_nbe in
    let dbg_flag = List.contains NormDebug s in
    let normalize_pure_lets = (not steps.pure_subterms_within_computations) || Options.normalize_pure_terms_for_extraction() in
    d, steps, dbg_flag, normalize_pure_lets

let rec eq_steps (s1 s2 : list step) : ML bool =
    match s1, s2 with
    | [], [] -> true
    | a :: s1, b :: s2 -> a =? b && eq_steps s1 s2
    | _ -> false

(* The normalizer is called very often, with few distinct lists of steps, so
   [translate_steps] is memoized for the most recent ones, along with the
   [compat:normalizer_memo_ignore_cfg] knob. The cache depends on the options
   and the extension knobs, so it is dropped when either changes; writing a
   knob replaces the [Ext] state, so comparing it physically suffices. *)
type translated = list delta_level & fsteps & bool & bool & bool

let translated_steps_cache : ref (int & option Options.Ext.ext_state & list (list step & translated)) =
    mk_ref (-1, None, [])

let cached_translate_steps (s : list step) : ML translated =
    let gen = Options.options_generation () in
    let ext = Options.Ext.save () in
    let g, ext', entries = !translated_steps_cache in
    let entries =
      match ext' with
      | Some ext' when g = gen && BU.physical_equality ext ext' -> entries
      | _ -> []
    in
    (* Most callers pass a list bound at the top level, so try a cheap
       physical match against every entry before comparing structurally. *)
    let hit =
      match List.tryFind (fun (s', _) -> BU.physical_equality s s') entries with
      | Some e -> Some e
      | None -> List.tryFind (fun (s', _) -> eq_steps s s') entries
    in
    match hit with
    | Some (_, r) -> r
    | None ->
      let d, steps, dbg_flag, normalize_pure_lets = translate_steps s in
      let r = d, steps, dbg_flag, normalize_pure_lets, Options.Ext.enabled "compat:normalizer_memo_ignore_cfg" in
      translated_steps_cache := (gen, Some ext, (s, r) :: (if List.length entries >= 16 then fst (List.splitAt 15 entries) else entries));
      r

(* Whether a policy can unfold any top-level definition at all, see
   Normalize.Unfolding.should_unfold. *)
let may_unfold (d : list delta_level) (steps : fsteps) : ML bool =
  List.existsb (function NoDelta -> false | _ -> true) d ||
  Some? steps.unfold_only ||
  Some? steps.unfold_once ||
  Some? steps.unfold_fully ||
  Some? steps.unfold_attr ||
  Some? steps.unfold_qual ||
  Some? steps.unfold_namespace ||
  steps.for_extraction ||
  steps.reify_

let config_with_prim_step_set psteps s e : ML cfg =
    let d, steps, dbg_flag, normalize_pure_lets, compat_memo_ignore_cfg = cached_translate_steps s in
    {
      tcenv = e;
      debug = {
        gen = !dbg_Norm || dbg_flag;
        top = !dbg_NormTop || dbg_flag;
        cfg = !dbg_NormCfg;
        primop = !dbg_Primops;
        unfolding = !dbg_Unfolding;
        b380 = !dbg_380;
        wpe = !dbg_WPE;
        norm_delayed = !dbg_NormDelayed;
        print_normalized = !dbg_print_normalized;
        debug_nbe = !dbg_NBE;
        erase_erasable_args = (
         if !dbg_UNSOUND_EraseErasableArgs then
           Errors.log_issue e Errors.Warning_WarnOnUse
             "The 'UNSOUND_EraseErasableArgs' setting is for debugging only; it is not sound";
         !dbg_UNSOUND_EraseErasableArgs);
      };
      steps = steps;
      delta_level = d;
      primitive_steps = psteps;
      env_dependent_steps = Primops.env_dependent_op;
      strong = false;
      memoize_lazy = true;
      normalize_pure_lets = normalize_pure_lets;
      reifying = false;
      compat_memo_ignore_cfg = compat_memo_ignore_cfg;
      global_values = if may_unfold d steps then Some (mk_ref None) else None;
   }

let config' psteps s e : ML cfg =
    config_with_prim_step_set (prim_steps_with psteps) s e

let config s e : ML cfg = config' [] s e

let should_reduce_local_let cfg lb : ML bool =
  if cfg.steps.do_not_unfold_pure_lets
  then false //we're not allowed to do any local delta steps
  else if cfg.steps.pure_subterms_within_computations &&
          U.has_attribute lb.lbattrs PC.inline_let_attr
  then true //1. we're extracting, and it's marked @inline_let
  else if U.has_attribute lb.lbattrs PC.no_inline_let_attr
  then false //Or, 2. do not unfold as it's explicitly marked as @no_inline_let
  else
    let n = lb.lbeff in
    if U.is_pure_effect n &&
       (cfg.normalize_pure_lets
        || U.has_attribute lb.lbattrs PC.inline_let_attr)
    then true //Or, 3. it's pure and we are either not extracting, or it's marked @inline_let
    else U.is_ghost_effect n && //Or, 4. it's ghost and we're not extracting
         not (cfg.steps.pure_subterms_within_computations)

let translate_norm_step s : ML (list Env.step) = match s with
    | NormSteps.Zeta ->    [Zeta]
    | NormSteps.ZetaFull -> [ZetaFull]
    | NormSteps.Iota ->    [Iota]
    | NormSteps.Delta ->   [UnfoldUntil delta_constant]
    | NormSteps.Simpl ->   [Simplify]
    | NormSteps.Weak ->    [Weak]
    | NormSteps.HNF  ->    [HNF]
    | NormSteps.Primops -> [Primops]
    | NormSteps.Reify ->   [Reify]
    | NormSteps.NormDebug -> [NormDebug]
    | NormSteps.UnfoldOnly names ->
        [UnfoldUntil delta_constant; UnfoldOnly (List.map I.lid_of_str names)]
    | NormSteps.UnfoldOnce names ->
        [UnfoldUntil delta_constant; UnfoldOnce (List.map I.lid_of_str names)]
    | NormSteps.UnfoldFully names ->
        [UnfoldUntil delta_constant; UnfoldFully (List.map I.lid_of_str names)]
    | NormSteps.UnfoldAttr names ->
        [UnfoldUntil delta_constant; UnfoldAttr (List.map I.lid_of_str names)]
    | NormSteps.UnfoldQual names ->
        [UnfoldUntil delta_constant; UnfoldQual names]
    | NormSteps.UnfoldNamespace names ->
        [UnfoldUntil delta_constant; UnfoldNamespace names]
    | NormSteps.Unascribe -> [Unascribe]
    | NormSteps.NBE -> [NBE]
    | NormSteps.Unmeta -> [Unmeta]
    | NormSteps.ReduceProjections -> [ReduceProjections]

let translate_norm_steps s : ML (list Env.step) =
    let s = List.concatMap translate_norm_step s in
    let add_exclude s z = if BU.for_some ((=?) z) s then s else Exclude z :: s in
    let s = Beta::s in
    let s = add_exclude s Zeta in
    let s = add_exclude s Iota in
    s

let maybe_erase_erasable_args (cfg:cfg) (head:term) (xs:args) : ML args =
  let env = cfg_env cfg in
  if env.erase_erasable_args ||
     cfg.steps.for_extraction ||
     cfg.debug.erase_erasable_args
  then Env.erase_erasable_args env head xs
  else xs
