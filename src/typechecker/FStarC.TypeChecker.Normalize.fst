(*
   Copyright 2008-2016 Nikhil Swamy and Microsoft Research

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

module FStarC.TypeChecker.Normalize
open FStarC.Effect
open FStar.Custard
open FStarC.List
open FStarC
open FStarC.Defensive
open FStarC.Util
open FStar.String
open FStarC.Const
open FStar.Char
open FStarC.Errors
open FStarC.Syntax
open FStarC.Syntax.Syntax
open FStarC.Syntax.Subst
open FStarC.Syntax.Util
open FStarC.TypeChecker
open FStarC.TypeChecker.Common
open FStarC.TypeChecker.Env
open FStarC.TypeChecker.Cfg

open FStarC.Class.Show
open FStarC.Class.Tagged
open FStarC.Class.Deq

module S  = FStarC.Syntax.Syntax
module SS = FStarC.Syntax.Subst
module BU = FStarC.Util
module FC = FStarC.Const
module PC = FStarC.Parser.Const
module U  = FStarC.Syntax.Util
module EMB = FStarC.Syntax.Embeddings
module TcComm = FStarC.TypeChecker.Common
module Free = FStarC.Syntax.Free
module HashTable = FStarC.HashTable
module Setlike = FStarC.Class.Setlike
module PO = FStarC.TypeChecker.Primops
module Print = FStarC.Syntax.Print //bring into scope for show instances
open FStarC.TypeChecker.Normalize.Unfolding

(* Max number of warnings to print in a single run.
Initialized in Normalize.normalize *)
let plugin_unfold_warn_ctr : ref int = mk_ref 0

let dbg_univ_norm = Debug.get_toggle "univ_norm"
let dbg_NormRebuild = Debug.get_toggle "NormRebuild"

(* Computing the universe of a type encountered *during* normalization.

   The normalizer does not extend [cfg.tcenv] as it descends under binders: it
   tracks the local scope in its own closure environment instead.  So a type
   read off a residual comp or a monadic-lift annotation may mention variables
   that [cfg.tcenv] has never heard of.  That is harmless for the universe
   itself -- a universe is determined by sorts, not by any logical content --
   but [Env.universe_of] checks its argument is well-scoped.  Reintroduce the
   free variables from the sorts they carry, so the check sees what the
   normalizer already knows. *)
let universe_of_ln (env:Env.env) (t:typ) : ML universe =
  let bvs = Free.names t |> FStarC.Class.Setlike.elems in
  let env = if Nil? bvs then env else Env.push_bvs env bvs in
  env.universe_of env t

(**********************************************************************************************
 * Reduction of types via the Krivine Abstract Machine (KN), with lazy
 * reduction and strong reduction (under binders), as described in:
 *
 * Strongly reducing variants of the Krivine abstract machine
 * Pierre Crégut
 * Higher-Order Symb Comput (2007) 20: 209–230
 **********************************************************************************************)

let maybe_debug (cfg:Cfg.cfg) (t:term) (dbg:option (term & Timing.time_ns)) =
  if cfg.debug.print_normalized
  then match dbg with
       | Some (tm, time_then) ->
         let time_now = Timing.now_ns () in
                    // Format.print1 "Normalizer result timing (%s ms)\n"
                    //              (show (snd (BU.time_diff time_then time_now)))
         Format.print4 "Normalizer result timing (%s ms){\nOn term {\n%s\n}\nwith steps {%s}\nresult is{\n\n%s\n}\n}\n"
                       (show (Timing.diff_ms time_then time_now))
                       (show tm)
                       (show cfg)
                       (show t)
       | _ -> ()

let cases f d = function
  | Some x -> f x
  | None -> d

(* For strict_on_arguments *)
let head_of_term_is_evaluated env (t : term) : ML bool =
  let h, _ = U.head_and_args_full t in
  let h = h |> unlazy |> unmeta |> un_uinst in
  match (SS.compress h).n with
  | Tm_constant _ -> true
  | Tm_fvar fv -> Env.is_datacon env fv.fv_name
  (* TODO: consider machine integer literals evaluated? *)
  | _ -> false

let guard (b : bool) : option unit =
  if b
  then Some ()
  else None

(* Is this a saturated and valid strict_on_arguments application? If so, return the deconstructed
app + qninfo. *)
let check_strict_app (cfg : Cfg.cfg) (hua : fv & universes & args) : ML bool =
  let open FStarC.Class.Monad in
  let (h, u, a) = hua in
  match Env.fv_has_strict_args cfg.tcenv h with
  | None -> false
  | Some strict_indices ->
    log cfg (fun () -> Format.print3 "Checking strict application for %s, head=%s, strict_indices=%s\n"
                                  (show hua) (show h) (show strict_indices));
    let len_a = List.length a in
    let all_ok = strict_indices |> List.for_all (fun i ->
                  if i >= len_a then false else head_of_term_is_evaluated cfg.tcenv (fst (List.nth a i))) in
    all_ok

(* If it is a projector, consider it strict if it's applied to a constructor on
   its first explicit argument. *)
let check_strict_projector (cfg : Cfg.cfg) (hua : fv & universes & args) : ML bool =
  let open FStarC.Class.Monad in
  let (h, u, a) = hua in
  if not (Env.is_projector cfg.tcenv h.fv_name) then
    false
  else
    (* Check that
      1) Last argument is explicit
      2) Last argument is evaluated (head is a constrctor)
      3) All previous args are implicit.
      In one pass. *)
    let rec check (args : S.args) : ML bool =
      match args with
      | [] -> false
      | [last, last_q] -> Q_Explicit? last_q && head_of_term_is_evaluated cfg.tcenv last
      | a::args' -> Q_Implicit? (snd a) && check args'
    in
    check a

(* Reduce a projector or discriminator applied to a constructor, structurally.

   Projectors and discriminators are declared (Sig_declare_typ carrying a
   Projector/Discriminator qualifier) rather than defined; see
   TcInductive.mk_discriminator_and_indexed_projectors.  The SMT encoder
   already axiomatizes them directly against its theory of datatypes
   (Encode.mk_disc_proj_axioms), and this is the corresponding rule for the
   normalizer.

   Doing it here rather than by unfolding a definition into a [match] avoids
   materializing that match at all: it is large (one branch per field, plus a
   catch-all), it is re-traversed by every subsequent normalization, and its
   binders are a recurring source of higher-order unification problems.

   This is an iota rule --- it reduces a destructor applied to a constructor ---
   so it is gated on cfg.steps.iota only, just like the reduction of a match on
   a constructor.  In particular the delta level does not apply: there is no
   longer a definition whose visibility it could control. *)

(* [Env.disc_proj_info] does four uncached [lookup_qname]s, and this is called
   on every attempted projector or discriminator reduction.  A program that is
   nothing but nested matches on projected fields -- EverParse's CDDL is
   exactly that -- spends a measurable fraction of extraction in it; round 31
   sampled it as one of three hot spots.

   The answer depends only on the name -- but only for as long as the name
   means one thing.  Custard section 115: this cache was a *global* one, and a
   global one outlives the environment it was computed against.  An IDE pops
   [type r = { x:int; y:int }] and pushes [type r = { y:int; x:int }], and the
   entry recorded for [Mkr?.x] still says "field 0": the projection computes
   to 2 where a fresh process gives 1, silently and in ordinary F*
   normalization, with no extraction involved.

   So it lives in the environment instead, as [env.disc_proj_tab], next to the
   two name-keyed caches that already do.  [push_stack] copies it, [rollback]
   restores that copy, and [add_sigelt] flushes the names a new declaration
   binds -- which for a record includes its projectors.  The hit rate is
   unchanged within a module, which is where it was measured. *)
let disc_proj_info_cached env (l:Ident.lident)
  : ML (option (qualifier & int & option int)) =
  match HashTable.try_find env.disc_proj_tab l with
  | Some r -> r
  | None ->
    let r = Env.disc_proj_info env l in
    HashTable.add env.disc_proj_tab l r;
    r

(* [disc_proj_head] for the head [h], without checking that iota is enabled. *)
let disc_proj_fv (cfg : Cfg.cfg) (h : fv) : ML (option (Ident.lident & bool & int & option int)) =
  match disc_proj_info_cached cfg.tcenv h.fv_name with
  | None -> None
  | Some (q, n_indexed, idx) ->
    match q with
    | Projector (d, _) -> Some (d, false, n_indexed, idx)
    | Discriminator d -> Some (d, true, n_indexed, idx)
    | _ -> failwith "disc_proj_head: impossible"

(* Is [head] a projector or discriminator whose reduction is currently enabled?
   If so, return the data constructor it belongs to, whether it is a
   discriminator, the number of arguments preceding the scrutinee, and (for a
   projector) the position of the field among the constructor's arguments. *)
let disc_proj_head (cfg : Cfg.cfg) (head : term) : ML (option (Ident.lident & bool & int & option int)) =
  if not cfg.steps.iota then None else
  match (U.un_uinst head).n with
  | Tm_fvar h -> disc_proj_fv cfg h
  | _ -> None

(* Given the scrutinee's weak head normal form, select the projected field (or
   compute the discriminator's value).  [None] means the projection is stuck. *)
let reduce_disc_proj (cfg : Cfg.cfg)
                     (d : Ident.lident) (is_disc : bool) (idx : option int)
                     (scrutinee : term)
  : ML (option term) =
  (* The scrutinee may be a lazily embedded value (tactics pass those around);
     force it, exactly as matches_pat does. *)
  match U.hua (U.unlazy (U.unmeta scrutinee)) with
  | None -> None
  | Some (c, _, cargs) ->
    if not (Env.is_datacon cfg.tcenv c.fv_name) then None else
    let same = Ident.lid_equals c.fv_name d in
    if is_disc
    then
      (* Well-typedness guarantees c and d belong to the same inductive, so a
         mismatch really does mean the discriminator is false. *)
      Some (if same then U.exp_true_bool else U.exp_false_bool)
    else
      (* Projecting out of a different constructor is stuck, not false. *)
      if not same then None else
      match idx with
      | None -> None
      | Some i ->
        if List.length cargs <= i then None
        else Some (fst (List.nth cargs i))


(* Projectors and discriminators are declaration-only (see
   TcInductive.mk_discriminator_and_indexed_projectors): the typechecker gives
   them a primitive iota rule and the SMT encoder axiomatizes them directly.
   Extraction, though, needs real code, both for the projector's own definition
   (Extraction.ML.Modul) and to inline it at call sites (see
   unfold_disc_proj_for_extraction below).  Rather than emitting ML syntax by
   hand, rebuild here exactly the F* definition that TcInductive used to
   generate and let the regular extraction path handle it, so that types,
   records, erasure and every backend keep working. *)
let disc_proj_lb (tcenv:Env.env) (lid:Ident.lident) (us:univ_names) (t:typ) (q:qualifier)
  : ML (option letbinding) =
    let d = match q with
            | Projector (d, _) -> d
            | Discriminator d -> d
            | _ -> failwith "disc_proj_lb: impossible" in
    match Env.datacon_decl tcenv d with
    | None -> None
    | Some (fvq, ntps, (dus, dt)) ->
      let us, t' = SS.open_univ_vars us t in
      let binders, _ = U.arrow_formals t' in
      (* The data constructor is universe-polymorphic in the same universes as
         the inductive, hence as the projector; instantiate it at those so the
         field types below are well scoped. *)
      let dt =
        if List.length dus = List.length us
        then snd (Env.inst_tscheme_with (dus, dt) (us |> List.map U_name))
        else snd (SS.open_univ_vars dus dt)
      in
      let cbs, dres = U.arrow_formals dt in
      (* The projector's type is [params -> indices -> projectee:_ -> field_ty].
         U.arrow_formals flattens through field_ty when the field is itself a
         function, so recover the arity from the data constructor's result type
         [tc params indices] and truncate. *)
      let n_imp = List.length (snd (U.head_and_args_full dres)) in
      if List.length binders <= n_imp || List.length cbs < ntps || n_imp < ntps then None else
      let binders, _ = BU.first_N (n_imp + 1) binders in
      let arg_exp = S.bv_to_name (List.last binders).binder_bv in
      let cparams, cfields = BU.first_N ntps cbs in
      let ty_params, _ = BU.first_N ntps binders in
      (* The inductive's j-th parameter is the projector's j-th binder. *)
      let subst =
        List.map2 (fun (cb:binder) (b:binder) -> NT (cb.binder_bv, S.bv_to_name b.binder_bv))
                  cparams ty_params
      in
      let _, field_bvs =
        List.fold_left
          (fun (subst, out) (cb:binder) ->
            let x = S.gen_bv (Ident.string_of_id cb.binder_bv.ppname) None
                             (SS.subst subst cb.binder_bv.sort) in
            NT (cb.binder_bv, S.bv_to_name x) :: subst, x :: out)
          (subst, [])
          cfields
      in
      let field_bvs = List.rev field_bvs in
      (* Mirrors the patterns TcInductive built (and the typechecker then
         elaborated): the inductive's parameters become dot patterns carrying
         the projector's own binders — extraction reads them to instantiate the
         data constructor's ML type scheme — and the fields become pattern
         variables at their real types. *)
      let arg_pats =
        (ty_params |> List.map (fun (b:binder) ->
           withinfo (Pat_dot_term (Some (S.bv_to_name b.binder_bv))) Range.dummyRange, true)) @
        (List.map2 (fun (cb:binder) x ->
           withinfo (Pat_var x) Range.dummyRange, S.is_bqual_implicit_or_meta cb.binder_qual)
           cfields field_bvs)
      in
      let pat_cons = withinfo (Pat_cons (S.lid_as_fv d (Some fvq), None, arg_pats)) Range.dummyRange in
      let body_opt =
        match q with
        | Discriminator _ ->
          (* With at most one constructor there is nothing to discriminate;
             TcInductive used to emit [true] here too.  Not so for [exn],
             which is not an inductive, as in [TcTerm.tc_eqn] (#1535). *)
          let is_induc, datacons = Env.datacons_of_typ tcenv (Env.typ_of_datacon tcenv d) in
          if is_induc && List.length datacons <= 1
          then Some U.exp_true_bool
          else
          let wild = S.new_bv None (List.last binders).binder_bv.sort in
          Some (S.mk (Tm_match {scrutinee=arg_exp;
                                ret_opt=None;
                                brs=[U.branch (pat_cons, None, U.exp_true_bool);
                                     U.branch (withinfo (Pat_var wild) Range.dummyRange,
                                               None, U.exp_false_bool)];
                                rc_opt=None}) Range.dummyRange)
        | _ ->
          (* Recover the field index the same way TcInductive named the
             projector, so that unnamed fields work too. *)
          let idx =
            cfields |> List.mapi (fun j b -> (j, b))
                    |> List.tryPick (fun (j, ({binder_bv=x})) ->
                         if Ident.lid_equals (U.mk_field_projector_name d x j) lid
                         then Some j else None)
          in
          match idx with
          | None -> None
          | Some i ->
            Some (S.mk (Tm_match {scrutinee=arg_exp;
                                  ret_opt=None;
                                  brs=[U.branch (pat_cons, None,
                                                 S.bv_to_name (List.nth field_bvs i))];
                                  rc_opt=None}) Range.dummyRange)
      in
      match body_opt with
      | None -> None
      | Some body ->
        let imp = U.abs binders body None in
        Some (U.mk_letbinding (Inr (S.lid_and_dd_as_fv lid None))
                              us
                              t
                              PC.effect_Tot_lid
                              (SS.close_univ_vars us imp)
                              []
                              Range.dummyRange)

(* When extracting, a projector or discriminator that cannot be reduced (its
   scrutinee is not a constructor application) is unfolded into the [match] it
   stands for, exactly as when it was an ordinary definition.  The backends
   compile that match to a field access or a tag test, whereas a residual
   application would be compiled to a call of the projector function, which is
   both slower and much less readable --- especially in C.

   Returns the definition as a universe-closed type scheme; the caller
   instantiates it, exactly as do_unfold_fv does for ordinary definitions. *)
let unfold_disc_proj_for_extraction (cfg : Cfg.cfg) (head : term) : ML (option tscheme) =
  if not cfg.steps.for_extraction then None else
  match (SS.compress head).n with
  | Tm_fvar fv
  | Tm_uinst ({n=Tm_fvar fv}, _) -> (
    (* A field projection written with dot notation carries a Record_projector
       qualifier, and extraction turns it into an ML record projection, which is
       better than the match we would produce here. *)
    if Record_projector? (Option.dflt Data_ctor fv.fv_qual) then None else
    let lid = fv.fv_name in
    match Env.disc_proj_qual cfg.tcenv lid with
    | None -> None
    | Some q ->
      match Env.lookup_qname cfg.tcenv lid with
      | Some (Inr ({ sigel = Sig_declare_typ {us=dus; t} }, _), _) -> (
        match disc_proj_lb cfg.tcenv lid dus t q with
        | None -> None
        | Some lb -> Some (lb.lbunivs, lb.lbdef))
      | _ -> None)
  | _ -> None

let check_strict (cfg : Cfg.cfg) (hua : fv & universes & args) : ML (option bool) =
  let open FStarC.Class.Monad in
  if check_strict_app cfg hua then (
    log cfg (fun () -> Format.print1 "Strict application detected for %s\n" (show hua));
    Some false
  ) else if cfg.steps.reduce_projections && cfg.steps.iota && check_strict_projector cfg hua then (
    log cfg (fun () -> Format.print1 "Strict projector detected for %s\n" (show hua));
    Some true
  ) else
    None

(* We memoize the normal form of variables in the environment, in
 * order to implement call-by-need and avoid an exponential explosion,
 * but we take care to only reuse memoized values when the cfg has not
 * changed. The main reason is normalization requests, which can "grow"
 * the set of allowed computations steps, and hence we may memoize
 * something during the request that is used outside of it. This will
 * essentially make it invalid. See issue #2155 in Github.
 *
 * We compare the cfg with physical equality, so it has to be the
 * exact same object in memory. See read_memo and set_memo below.
 *
 * The normalizer constantly alternates between weak and strong
 * normalization (e.g. match scrutinees are first weakly reduced, and
 * then strongly reduced), and the results of these two modes are not
 * interchangeable. To avoid each mode invalidating the memo of the
 * other one (causing repeated recomputation, see issue #4394), we keep
 * independent memo cells, one per mode. There are three modes: strong
 * normalization, weak normalization, and weak head normalization (the
 * last one is used to reduce the scrutinee of a projector or
 * discriminator; see whnf_cfg and issue #4463). *)
type cfg_memo 'a = {
  weak_memo   : memo (Cfg.cfg & 'a);
  whnf_memo   : memo (Cfg.cfg & 'a);
  strong_memo : memo (Cfg.cfg & 'a);
}

let fresh_memo (#a:Type) () : ML (memo a) = mk_ref None

let fresh_cfg_memo (#a:Type) () : ML (cfg_memo a) = {
  weak_memo   = mk_ref None;
  whnf_memo   = mk_ref None;
  strong_memo = mk_ref None;
}

(* Select the memo cell corresponding to the normalization mode of cfg. *)
let memo_cell (cfg:Cfg.cfg) (r:cfg_memo 'a) : memo (Cfg.cfg & 'a) =
  if not cfg.steps.weak then r.strong_memo
  else if cfg.steps.hnf then r.whnf_memo
  else r.weak_memo

(* The cells for the *other* normalization modes. *)
let other_memo_cells (cfg:Cfg.cfg) (r:cfg_memo 'a) : list (memo (Cfg.cfg & 'a)) =
  if not cfg.steps.weak then [r.weak_memo; r.whnf_memo]
  else if cfg.steps.hnf then [r.weak_memo; r.strong_memo]
  else [r.whnf_memo; r.strong_memo]

type closure =
  | Clos of env & term & cfg_memo (env & term) & bool //memo for lazy evaluation; bool marks whether or not this is a fixpoint
  | Univ of universe                               //universe terms do not have free variables
  | Dummy                                          //Dummy is a placeholder for a binder when doing strong reduction
and env = list (option binder & closure & memo subst_t)

type closure_memo = cfg_memo (env & term)

instance showable_memo (a:Type) (_ : showable a) : Tot (showable (memo a)) = {
  show = (fun m -> match !m with
                   | None -> "no_memo"
                   | Some x -> "memo=" ^ show x)
}

let empty_env : env = []

let dummy () : ML (option binder & closure & memo subst_t) = (None, Dummy, fresh_memo ())

type branches = list (pat & option term & term)

type stack_elt =
 | Arg      of closure & aqual & Range.t
 | UnivArgs of list universe & Range.t // NB: universes must be values already, no bvars allowed
 | MemoLazy of cfg_memo (env & term)
 | Projector of
    cfg & env & //cfg and env at the site of the projector/discriminator application
    term & //the head term of the application, i.e., the projector or discriminator itself
    args & //all the arguments at the application site
    int & //the position of the scrutinee among the arguments (< length args)
    Ident.lident & //the identifier of the *constructor* that the projector/discriminator applies to
    bool & //true iff this is a discriminator
    option int & //the position of the projected argument in a constructed term, if it is a projector
    Range.t //the source range of the projector/discriminator application
 | Match    of env & option match_returns_ascription & branches & option residual_comp & cfg & Range.t
 | Abs      of env & binders & env & option residual_comp & Range.t //the second env is the first one extended with the binders, for reducing the option comp
 | App      of env & term & aqual & Range.t
 | CBVApp   of env & term & aqual & Range.t
 | Meta     of env & S.metadata & Range.t
 | Let      of env & binders & letbinding & Range.t
type stack = list stack_elt

let push_arg (cfg:cfg) (r:Range.t) (env:env) (arg:arg) (st:stack) : ML stack =
  let a, aq = arg in
  let env =
    match (Subst.compress a).n with
    | Tm_name _
    | Tm_constant _
    | Tm_lazy _
    | Tm_fvar _ -> empty_env
    | _ -> env
  in
  Arg (Clos (env, a, fresh_cfg_memo (), false), aq, r) :: st

(* Direct recursion rather than a fold with a closure over [cfg] and [r]:
   this runs for every application the normalizer meets. *)
let rec push_args_env (cfg:cfg) (r:Range.t)
                  (args:list (arg & env)) (st:stack) : ML stack =
  match args with
  | [] -> st
  | (a, env) :: args -> push_arg cfg r env a (push_args_env cfg r args st)

let rec push_args (cfg:cfg) (r:Range.t) (env:env)
              (args:args) (st:stack) : ML stack =
  match args with
  | [] -> st
  | a :: args -> push_arg cfg r env a (push_args cfg r env args st)

let head_of t = let hd, _ = U.head_and_args_full t in hd

(* Decides whether a memo taken in config c1 is valid when reducing in config c2. *)
let cfg_equivalent (c1 c2 : Cfg.cfg) : ML bool =
  c1.steps.weak = c2.steps.weak &&
  c1.steps =? c2.steps &&
  c1.delta_level =? c2.delta_level &&
  c1.normalize_pure_lets =? c2.normalize_pure_lets

(* The cfg used to weakly reduce the scrutinee of a match (see the Tm_match
   case of norm). We cache the last one so that, besides saving the allocation,
   the same cfg object is reused across calls: memo lookups then succeed on the
   cheap physical equality test instead of a structural comparison of the whole
   fsteps record. *)
let weak_cfg_cache : ref (option (Cfg.cfg & Cfg.cfg)) = mk_ref None

let weak_cfg (cfg:Cfg.cfg) : ML Cfg.cfg =
  if cfg.steps.weak then cfg
  else
    match !weak_cfg_cache with
    | Some (cfg0, cfg0') when BU.physical_equality cfg cfg0 -> cfg0'
    | _ ->
      let cfg' = { cfg with steps = { cfg.steps with weak = true } } in
      weak_cfg_cache := Some (cfg, cfg');
      cfg'

(* The cfg used to reduce the scrutinee of a projector or discriminator to
   weak head normal form (see the Tm_app case of norm). Like weak_cfg it is
   cached, so that the same object is reused across calls and memo lookups
   succeed on physical equality (issue #4463).

   It sets [weak], not just [hnf]: otherwise the result would land in the memo
   cell of the enclosing strong normalization and the two modes would evict
   each other's memos, which is exactly the pathology of issue #4394. *)
let whnf_cfg_cache : ref (option (Cfg.cfg & Cfg.cfg)) = mk_ref None

let whnf_cfg (cfg:Cfg.cfg) : ML Cfg.cfg =
  if cfg.steps.weak && cfg.steps.hnf then cfg
  else
    match !whnf_cfg_cache with
    | Some (cfg0, cfg0') when BU.physical_equality cfg cfg0 -> cfg0'
    | _ ->
      let cfg' = { cfg with steps = { cfg.steps with weak = true; hnf = true } } in
      whnf_cfg_cache := Some (cfg, cfg');
      cfg'

let read_memo cfg (r:cfg_memo 'a) : ML (option 'a) =
  let read (c:memo (Cfg.cfg & 'a)) : ML (option 'a) =
    match !c with
    (* We only take this memoized value if the cfg matches the current
    one, or if we are running in compatibility mode for it. *)
    | Some (cfg', a) when cfg.compat_memo_ignore_cfg || BU.physical_equality cfg cfg' || cfg_equivalent cfg' cfg ->
      Some a
    | _ -> None
  in
  match read (memo_cell cfg r) with
  | Some a -> Some a
  | None ->
    (* In compatibility mode, any memoized value is accepted, including one
    computed in another normalization mode. *)
    if cfg.compat_memo_ignore_cfg
    then other_memo_cells cfg r |> List.tryPick read
    else None

let set_memo cfg (r:cfg_memo 'a) (t:'a) : ML unit =
  if cfg.memoize_lazy then begin
    (* We do this only as a sanity check. The only situation where we
     * should set a memo again is when the cfg has changed. *)
    if Some? (read_memo cfg r) then
      failwith "Unexpected set_memo: thunk already evaluated";
    (memo_cell cfg r) := Some (cfg, t)
  end

let closure_to_string = function
    | Clos (env, t, _, _) -> Format.fmt2 "(env=%s elts; %s)" (List.length env |> show) (show t)
    | Univ u -> "Univ " ^ show u
    | Dummy -> "dummy"

instance showable_closure : showable closure = {
  show = closure_to_string;
}

instance showable_stack_elt : showable stack_elt = {
  show = (function
          | Arg (c, _, _) -> Format.fmt1 "Arg %s" (show c)
          | MemoLazy _ -> "MemoLazy"
          | Projector _ -> "Projector"
          | Abs (_, bs, _, _, _) -> Format.fmt1 "Abs %s" (show <| List.length bs)
          | UnivArgs us -> "UnivArgs " ^ show us
          | Match   _ -> "Match"
          | App (_, t,_,_) -> Format.fmt1 "App %s" (show t)
          | CBVApp (_, t,_,_) -> Format.fmt1 "CBVApp %s" (show t)
          | Meta (_, m,_) -> "Meta"
          | Let  _ -> "Let");
}

let is_empty = function
    | [] -> true
    | _ -> false

let lookup_bvar (env : env) x =
    match FStarC.Common.nth_opt env x.index with
    | Some (_, c, _) -> c
    | None -> failwith (Format.fmt2 "Failed to find %s\nEnv is %s\n" (show x) (show env))

(* The pure counterpart of one of the built-in spellings of the ghost effect.
   [None] for anything else -- in particular for a user-defined abbreviation of
   [GTot], whose caller must unfold it first. *)
let downgrade_ghost_effect_name l =
    if PC.is_ghost_effect_lid l
    then Some PC.primitive_pure_lid
    else None

(********************************************************************************************************************)
(* Normal form of a universe u is                                                                                   *)
(*  either u, where u <> U_max *)
(*  or     U_max [k;                         --constant *)
(*                S^n1 u1 ; ...; S^nm um;    --offsets of distinct names, in order of the names                      *)
(*                S^p1 ?v1; ...; S^pq ?vq]   --offsets of distinct unification variables, in order of the variables  *)
(*          where the size of the list is at least 2                                                                *)
(********************************************************************************************************************)
let norm_universe cfg (env:env) u : ML universe =
    let norm_univs_for_max us =
        let us = BU.sort_with U.compare_univs us in
        (* us is in sorted order;                                                               *)
        (* so, for each sub-sequence in us with a common kernel, just retain the largest one    *)
        (* e.g., normalize [Z; S Z; S S Z; u1; S u1; u2; S u2; S S u2; ?v1; S ?v1; ?v2]         *)
        (*            to   [        S S Z;     S u1;           S S u2;      S ?v1; ?v2]         *)
        let _, u, out =
            List.fold_left (fun (cur_kernel, cur_max, out) u ->
                let k_u, n = U.univ_kernel u in
                if U.eq_univs cur_kernel k_u //streak continues
                then (cur_kernel, u, out)    //take u as the current max of the streak
                else (k_u, u, cur_max::out)) //streak ends; include cur_max in the output and start a new streak
            (U_zero, U_zero, []) us in
        List.rev (u::out) in

    (* normalize u by                                                  *)
    (*   1. flattening all max nodes                                   *)
    (*   2. pushing all S nodes under a single top-level max node      *)
    (*   3. sorting the terms in a max node, and partially evaluate it *)
    let rec aux (u:universe) : ML (list universe) =
        let u = Subst.compress_univ u in
        match u with
          | U_bvar x ->
            begin
              let vo = match FStarC.Common.nth_opt env x with
                       | Some (_, c, _) -> Some c
                       | None -> None in
              match vo with
              | Some (Univ u) ->
                if !dbg_univ_norm then
                    Format.print1 "Univ (in norm_universe): %s\n" (show u);
                aux u
              | Some Dummy ->
                [u]
              | Some _ ->
                if cfg.steps.allow_unbound_universes
                then [U_unknown]
                else failwith (Format.fmt1 "Impossible: universe variable u@%s bound to a term" (show x))
              | None ->
                if cfg.steps.allow_unbound_universes
                then [U_unknown]
                else failwith ("Universe variable not found: u@" ^ show x)
            end
          | U_unif _ when cfg.steps.default_univs_to_zero ->
            [U_zero]

          | U_unif _ when cfg.steps.check_no_uvars ->
            failwith (Format.fmt2 "(%s) CheckNoUvars: unexpected universes variable remains: %s"
                                       (Range.string_of_range (Env.get_range cfg.tcenv))
                                       (show u))

          | U_zero
          | U_unif _
          | U_name _
          | U_unknown -> [u]
          | U_max []  -> [U_zero]
          | U_max us ->
            let us = List.collect aux us |> norm_univs_for_max in
            begin match us with
            | u_k::hd::rest ->
              let rest = hd::rest in
              begin match U.univ_kernel u_k with
                | U_zero, n -> //if the constant term n
                  if rest |> List.for_all (fun u ->
                    let _, m = U.univ_kernel u in
                    n <= m) //is smaller than or equal to all the other terms in the max
                  then rest //then just exclude it
                  else us
                | _ -> us
              end
            | _ -> us
            end
          | U_succ u ->  List.map U_succ (aux u) in

    if cfg.steps.erase_universes
    then U_unknown
    else match aux u with
        | []
        | [U_zero] -> U_zero
        | [U_zero; u] -> u
        | U_zero::us -> U_max us
        | [u] -> u
        | us -> U_max us

let memo_or (m : memo 'a) (f : unit -> ML 'a) : ML 'a =
  match !m with
  | Some v -> v
  | None ->
    let v = f () in
    m := Some v;
    v

let rec env_subst (env:env) : ML subst_t =
  let compute () =
    let (s, _) =
      List.fold_left (fun (s, i) (_, c, _) ->
          match c with
          | Clos (e, t, memo, (* closed_memo, *) fix) ->
              // let es = memo_or closed_memo (fun () -> env_subst e) in
              let es = env_subst e in
              let t = SS.subst es t |> SS.compress in
              (DT (i, t) :: s, i+1)
          | Univ u -> (UN (i, u) :: s, i+1)
          | Dummy -> (s,i+1)
      ) ([], 0) env
    in
    (* NB: The order of the list does not matter, we are building
      a parallel substitution. *)
    s
  in
  match env with
  | [] -> []
  | (_, _, memo) :: _ ->
    match !memo with
    | Some s -> s
    | None ->
      let s = compute () in
      memo := Some s;
      s

let default_univ_uvars_to_zero (t:term) : ML term =
  Visit.visit_term_univs false (fun t -> t) (fun u ->
    match u with
    | U_unif _ -> U_zero
    | _ -> u) t

(* See the interface.  [budget] is the number of reduction steps still
   allowed; negative means unbounded, which is the default. *)
let budget : ref int = mk_ref (-1)



(* Charged once per call to [norm], the reduction machine's single entry
   point, and once per node of the terms that are copied wholesale rather than
   reduced (see [_erase_universes]).  Both are needed for the count to be
   proportional to the work actually done: a step that rebuilds a closure
   traverses and copies the entire term, so charging it as one would let an
   arbitrarily large amount of work through an arbitrarily small budget. *)
let charge_step () : ML unit =
  let b = !budget in
  if b >= 0 then
    if b = 0 then raise Budget_exceeded
    else budget := b - 1

(* Charged per node.  [closure_as_term] calls this on every rebuild of an
   irreducible term, and it is a full deep copy of that term, so under a
   budget it is the dominant cost and has to be visible to it.  Round 31
   profiled a CDDL extraction that ran for ten minutes and 200 GB inside a
   *single* charged step, entirely in this traversal; no budget bounded it,
   because from the budget's point of view nothing was happening. *)
let _erase_universes (t:term) : ML term =
  Visit.visit_term_univs false (fun t -> charge_step (); t) (fun u -> U_unknown) t

let closure_as_term cfg (env:env) (t:term) : ML term =
  log cfg (fun () -> Format.print3 ">>> %s (env=%s)\nClosure_as_term %s\n" (tag_of t) (show env) (show t));
  let es = env_subst env in
  let t = SS.subst es t in
  let t =
     if cfg.steps.erase_universes
     then _erase_universes t
     else if cfg.steps.default_univs_to_zero
     then default_univ_uvars_to_zero t
     else t
  in
  (* Compress the top only since clients expect a compressed term *)
  let t = SS.compress t in
  log cfg (fun () -> Format.print3 ">>> %s (env=%s)\nClosure_as_term RESULT %s\n" (tag_of t) (show env) (show t));
  t

(* A hacky knot, set by FStarC.Main *)
let unembed_binder_knot : ref (option (EMB.embedding binder)) = mk_ref None
let unembed_binder (t : term) : ML (option S.binder) =
    match !unembed_binder_knot with
    (* [dyn]: the embedding comes out of a ref set at run time, so it cannot be
       specialized on and is passed instead.  See doc/ref/custard.md 3.2c1. *)
    | Some e -> EMB.try_unembed #_ #(dyn e) t EMB.id_norm_cb
    | None ->
        Errors.log_issue t Errors.Warning_UnembedBinderKnot "unembed_binder_knot is unset!";
        None

let mk_psc_subst cfg (env:env) =
    List.fold_right
        (fun (binder_opt, closure, _) subst ->
            match binder_opt, closure with
            | Some b, Clos(env, term, _, _) ->
                // Format.print1 "++++++++++++Name in environment is %s" (show b);
                let bv = b.binder_bv in
                if not (U.is_constructed_typ bv.sort PC.binder_lid)
                then subst
                else let term = closure_as_term cfg env term in
                     begin match unembed_binder term with
                     | None -> subst
                     | Some x ->
                         let b = S.freshen_bv ({bv with sort=SS.subst subst x.binder_bv.sort}) in
                         let b_for_x = S.NT(x.binder_bv, S.bv_to_name b) in
                         //remove names shadowed by b
                         let subst = List.filter (function NT(_, {n=Tm_name b'}) ->
                                                                  not (Ident.ident_equals b.ppname b'.ppname)
                                                          | _ -> true) subst in
                         b_for_x :: subst
                     end
            | _ -> subst)
        env []

(* See the use site in [reduce_primops]: is [reduced] the degenerate
   application that a plugin builds when it fails to unembed its arguments? *)
let is_shadow_app (fv:fv) (prim_step:PO.primitive_step) (reduced:term) : ML bool =
  let head, args = U.head_and_args_full reduced in
  List.length args < prim_step.arity &&
  (match (SS.compress (U.unmeta head)).n with
   | Tm_fvar fv'
   | Tm_uinst ({n=Tm_fvar fv'}, _) -> S.fv_eq fv fv'
   | _ -> false)

(* Boolean indicates whether further normalization of the result is
required. It is usually false, unless we call into a 'renorm' primitive
step. *)
(* [norm_cb cb_cfg] is the callback a primitive step gets.  It is built
   only when a step runs: most terms have none. *)
let reduce_primops (norm_cb:cfg -> EMB.norm_cb) (cb_cfg:cfg) cfg (env:env) tm : ML (term & bool) =
    if not cfg.steps.primops
    then tm, false
    else begin
         let head, args = U.head_and_args_full tm in
         let head_term, universes = 
           let head = SS.compress (U.unmeta head) in
           match head.n with
           | Tm_uinst(fv, us) -> fv, us
           | _ -> head, []
         in
         match head_term.n with
         | Tm_fvar fv -> begin
           match find_prim_step cfg fv with
           | Some prim_step when prim_step.strong_reduction_ok || not cfg.strong ->
             let l = List.length args in
             if l < prim_step.arity
             then begin log_primops cfg (fun () -> Format.print3 "primop: found partially applied %s (%s/%s args)\n"
                                                     (show prim_step.name)
                                                     (show l)
                                                     (show prim_step.arity));
                        tm, false //partial application; can't step
                  end
             else begin
                  let args_1, args_2 = if l = prim_step.arity
                                       then args, []
                                       else List.splitAt prim_step.arity args
                  in
                  log_primops cfg (fun () -> Format.print1 "primop: trying to reduce <%s>\n" (show tm));
                  let psc : PO.psc = {
                      psc_range = head.pos;
                      psc_subst = fun () -> if prim_step.requires_binder_substitution
                                            then mk_psc_subst cfg env
                                            else []
                  } in
                  let r =
                      if false
                      then begin let (r, ns) = Timing.record_ns (fun () -> prim_step.interpretation psc (norm_cb cb_cfg) universes args_1) in
                                 primop_time_count (show fv.fv_name) ns;
                                 r
                           end
                      else prim_step.interpretation psc (norm_cb cb_cfg) universes args_1
                  in
                  match r with
                  | None ->
                      log_primops cfg (fun () -> Format.print1 "primop: <%s> did not reduce\n" (show tm));
                      tm, false
                  | Some reduced when is_shadow_app fv prim_step reduced ->
                      (* A plugin that cannot unembed its arguments falls back to
                         a "shadow" application which it rebuilds from just the
                         arguments its generated wrapper handed it -- without the
                         universes, and without the leading type arguments the
                         wrapper stripped off (see [arrow_as_prim_step_N] in
                         [Syntax.Embeddings]).  That term is a strictly partial
                         application of the same head, so it can never reach this
                         primitive step again: taking it would silently disable
                         the plugin for every later occurrence, even once the
                         arguments have become concrete.  Report it as a failure
                         to reduce and keep the original term instead. *)
                      log_primops cfg (fun () -> Format.print1 "primop: <%s> did not reduce (shadow app)\n" (show tm));
                      tm, false
                  | Some reduced ->
                      log_primops cfg (fun () -> Format.print2 "primop: <%s> reduced to  %s\n"
                                              (show tm) (show reduced));
                      (* If prim_step.renorm_after is step, we will later
                      keep reducing this term. Otherwise we will just
                      rebuild. *)
                      U.mk_app reduced args_2, prim_step.renorm_after
                 end
           | Some _ ->
               log_primops cfg (fun () -> Format.print1 "primop: not reducing <%s> since we're doing strong reduction\n"
                                            (show tm));
               tm, false
           | None -> tm, false
           end

         | Tm_constant Const_range_of when not cfg.strong ->
           log_primops cfg (fun () -> Format.print1 "primop: reducing <%s>\n" (show tm));
           begin match args with
           | [(a1, _)] -> PO.embed_simple a1.pos tm.pos, false
           | _ -> tm, false
           end

         | Tm_constant Const_set_range_of when not cfg.strong ->
           log_primops cfg (fun () -> Format.print1 "primop: reducing <%s>\n" (show tm));
           begin match args with
           | [(t, _); (r, _)] ->
                begin match PO.try_unembed_simple r with
                | Some rng -> Subst.set_use_range rng t, false
                | None -> tm, false
                end
           | _ -> tm, false
           end

         | _ -> tm, false
   end

let reduce_equality norm_cb cfg tm =
    reduce_primops norm_cb cfg ({cfg with steps = { default_steps with primops = true };
                              primitive_steps=simplification_steps;
                              env_dependent_steps=PO.simplification_env_op}) tm

(********************************************************************************************************************)
(* Main normalization function of the abstract machine                                                              *)
(********************************************************************************************************************)

let should_consider_norm_requests cfg =
  not (cfg.steps.no_full_norm) &&
  not (Ident.lid_equals cfg.tcenv.curmodule PC.prims_lid)

let is_nbe_request s = BU.for_some ((=?) NBE) s

let nbe_eval (cfg:cfg) (s:steps) (tm:term) : ML term =
    let delta_level =
      if s |> BU.for_some (function UnfoldUntil _ | UnfoldOnly _ | UnfoldFully _ -> true | _ -> false)
      then [Unfold delta_constant]
      else [NoDelta] in
    log_nbe cfg (fun () -> Format.print1 "Invoking NBE with  %s\n" (show tm));
    let tm_norm = (cfg_env cfg).nbe s cfg.tcenv tm in
    log_nbe cfg (fun () -> Format.print1 "Result of NBE is  %s\n" (show tm_norm));
    tm_norm

let firstn k l = if List.length l < k then l,[] else first_N k l
let should_reify cfg stack =
    let rec drop_irrel = function
        | MemoLazy _ :: s
        | UnivArgs _ :: s ->
            drop_irrel s
        | s -> s
    in
    match drop_irrel stack with
    | App (_, {n=Tm_constant (FC.Const_reify _)}, _, _) :: _ ->
        // Format.print1 "Found a reify on the stack. %s" "" ;
        cfg.steps.reify_
    | _ -> false

// GM: What is this meant to decide?
let rec maybe_weakly_reduced tm :  ML bool =
    let aux_comp c =
        match c.n with
        | Comp ct ->
          maybe_weakly_reduced ct.result_typ
    in
    let t = Subst.compress tm in
    match t.n with
      | Tm_delayed _ -> failwith "Impossible"

      | Tm_name _
      | Tm_uvar _
      | Tm_type _
      | Tm_bvar _
      | Tm_fvar _
      | Tm_constant _
      | Tm_lazy _
      | Tm_unknown
      | Tm_uinst _
      | Tm_quoted _ -> false

      | Tm_let _
      | Tm_abs _
      | Tm_arrow _
      | Tm_refine _
      | Tm_match _ ->
        true

      | Tm_app _ ->
        let hd, args = U.head_and_args_full t in
        maybe_weakly_reduced hd
        || (args |> BU.for_some (fun (a, _) -> maybe_weakly_reduced a))

      | Tm_ascribed {tm=t1; asc} ->
        maybe_weakly_reduced t1
        || (let asc_tc, asc_tac, _ = asc in
           (match asc_tc with
            | Inl t2 -> maybe_weakly_reduced t2
            | Inr c2 -> aux_comp c2)
           ||
           (match asc_tac with
            | None -> false
            | Some tac -> maybe_weakly_reduced tac))

      | Tm_meta {tm=t; meta=m} ->
        maybe_weakly_reduced t
        || (match m with
           | Meta_pattern (_, args) ->
             BU.for_some (BU.for_some (fun (a, _) -> maybe_weakly_reduced a)) args

           | Meta_monadic_lift(_, _, t')
           | Meta_monadic(_, t') ->
             maybe_weakly_reduced t'

           | Meta_labeled _
           | Meta_desugared _
           | Meta_named _ -> false)

val decide_unfolding : cfg -> stack -> fv -> qninfo -> ML (option (option cfg & stack))
let decide_unfolding cfg stack fv qninfo =
    let res =
        should_unfold false cfg (fun cfg -> should_reify cfg stack) fv qninfo
    in
    match res with
    | Should_unfold_no ->
        // No unfolding
        None

    | Should_unfold_yes ->
        // Usual unfolding, no change to cfg or stack
        Some (None, stack)

    | Should_unfold_once ->
        let Some once = cfg.steps.unfold_once in
        let cfg' = { cfg with steps = {
                     cfg.steps with unfold_once =
                     Some <| List.filter (fun lid -> not (S.fv_eq_lid fv lid)) once } } in
        // Unfold only once. Keep the stack, but remove the lid from the step.
        Some (Some cfg', stack)

    | Should_unfold_fully ->
        // Unfolding fully, use new cfg with more steps and keep old one in stack
        let cfg' =
            { cfg with steps = { cfg.steps with
                       unfold_only  = None
                     ; unfold_fully = None
                     ; unfold_attr  = None
                     ; unfold_qual  = None
                     ; unfold_namespace = None
                     ; unfold_until = Some delta_constant } } in

        (* Take care to not change the stack's head if there's a universe
         * instantiation, but we do need to keep the old cfg. *)
        (* This is ugly, and a recurring problem, but I'm working around it for now *)
        Some (Some cfg', stack)

    | Should_unfold_reify ->
        // Reifying, adding a reflect on the stack to cancel the reify
        // NB: The fv in the Const_reflect is bogus, it'll be ignored anyway
        let rec push e s =
            match s with
            | [] -> [e]
            | UnivArgs (us, r) :: t -> UnivArgs (us, r) :: (push e t)
            | h :: t -> e :: h :: t
        in
        let ref = S.mk (Tm_constant (Const_reflect (S.lid_of_fv fv)))
                       Range.dummyRange in
        let stack = push (App (empty_env, ref, Q_Explicit, Range.dummyRange)) stack in
        Some (None, stack)

(* on_domain_lids are constant, so compute them once *)
let on_domain_lids = [ PC.fext_on_domain_lid; PC.fext_on_dom_lid; PC.fext_on_domain_g_lid; PC.fext_on_dom_g_lid ]

let is_fext_on_domain (t:term) : ML (option term) =
  let is_on_dom fv = on_domain_lids |> List.existsb (fun l -> S.fv_eq_lid fv l) in

  let hd, args = U.head_and_args_full t in
  match (U.un_uinst hd).n with
  | Tm_fvar fv when is_on_dom fv && List.length args = 3 ->  //first two are type arguments, third is the function
    let f = args |> List.tl |> List.tl |> List.hd |> fst in  //get f
    Some f
  | _ -> None

(* Set below. Used by the simplifier. *)
let __get_n_binders : ref ((env:Env.env) -> list step -> (n:int) -> (t:term) -> ML (list binder & comp)) =
  mk_ref (fun e s n t -> failwith "Impossible: __get_n_binders unset")

(* Returns `true` iff the head of `t` is a primop, and
it not applied or only partially applied. *)
let is_partial_primop_app (cfg:Cfg.cfg) (t:term) : ML bool =
  let hd, args = U.head_and_args_full t in
  match (U.un_uinst hd).n with
  | Tm_fvar fv ->
    begin match find_prim_step cfg fv with
    | Some prim_step -> prim_step.arity > List.length args
    | None -> false
    end
  | _ -> false

let maybe_drop_rc_typ cfg (rc:residual_comp) : ML residual_comp =
  if cfg.steps.for_extraction
  then {rc with residual_typ = None}
  else rc

let get_extraction_mode env (m:Ident.lident) =
  let norm_m = m in
  (Env.get_effect_decl env norm_m).extraction_mode

let can_reify_for_extraction env (m:Ident.lident) = false

(* Checks if a list of arguments matches some binders exactly *)
let rec args_are_binders args bs : ML bool =
    match args, bs with
    | (t, _)::args, b::bs ->
        begin match (SS.compress t).n with
        | Tm_name bv' -> S.bv_eq b.binder_bv bv' && args_are_binders args bs
        | _ -> false
        end
    | [], [] -> true
    | _, _ -> false

(* Is t a variable applied to exactly bs? If so return it. *)
let is_applied cfg (bs:binders) (t : term) : ML (option bv) =
    if cfg.debug.wpe then
        Format.print2 "WPE> is_applied %s -- %s\n"  (show t) (tag_of t);
    let hd, args = U.head_and_args_full t in
    match (SS.compress hd).n with
    | Tm_name bv when args_are_binders args bs ->
        if cfg.debug.wpe then
            Format.print3 "WPE> got it\n>>>>top = %s\n>>>>b = %s\n>>>>hd = %s\n"
                        (show t)
                        (show bv)
                        (show hd);
        Some bv
    | _ -> None

let is_quantified_const cfg (bv:bv) (phi : term) : ML (option term) =
    let open FStarC.Syntax.Formula in
    let open FStarC.Class.Monad in
    let guard (b:bool) : option unit = if b then Some () else None in

    let phi0 = phi in
    let types_match bs =
      (* We need to make sure that the forall above is over the same types
      as those in the domain of `f`. See bug #3213. *)
      let bs_q, _ = !__get_n_binders cfg.tcenv [AllowUnboundUniverses] (List.length bs) bv.sort in
      let rec unrefine_true (t:term) : ML term =
        (* Discard trivial refinements. *)
        match (SS.compress t).n with
        | Tm_refine {b; phi} when U.term_eq phi U.t_true -> unrefine_true b.sort
        | _ -> t
      in
      List.length bs = List.length bs_q &&
      List.forall2 (fun b1 b2 ->
        let s1 = b1.binder_bv.sort |> unrefine_true in
        let s2 = b2.binder_bv.sort |> unrefine_true in
        U.term_eq s1 s2)
        bs bs_q
    in
    let is_bv (bv:S.bv) (t:term) =
      match (SS.compress t).n with
      | Tm_name bv' -> S.bv_eq bv bv'
      | _ -> false
    in
    let replace_full_applications_with (bv:S.bv) (arity:int) (s:term) (t:term) : ML (term & bool) =
      let chgd = mk_ref false in
      let t' = t |> Syntax.Visit.visit_term false (fun t ->
                      let hd, args = U.head_and_args_full t in
                      if List.length args = arity && is_bv bv hd then (
                        chgd := true;
                        s
                      ) else
                        t)
      in
      t', !chgd
    in
    let! form = destruct_typ_as_formula phi in
    match form with
    | BaseConn (lid, [(p, _); (q, _)]) when Ident.lid_equals lid PC.imp_lid ->
        if cfg.debug.wpe then
            Format.print2 "WPE> p = (%s); q = (%s)\n"
                    (show p)
                    (show q);
        let! q' =
          begin match destruct_typ_as_formula p with
          (* Case 1 *)
          | None -> begin match (SS.compress p).n with
                    | Tm_bvar bv' when S.bv_eq bv bv' ->
                          if cfg.debug.wpe then
                              Format.print_string "WPE> Case 1\n";
                          let q' = SS.subst [NT (bv, U.t_true)] q in
                          Some q'
                    | _ -> None
                    end
          (* Case 2 *)
          | Some (BaseConn (lid, [(p, _)])) when Ident.lid_equals lid PC.not_lid ->
              begin match (SS.compress p).n with
              | Tm_bvar bv' when S.bv_eq bv bv' ->
                      if cfg.debug.wpe then
                          Format.print_string "WPE> Case 2\n";
                      let q' = SS.subst [NT (bv, U.t_false)] q in
                      Some q'
              | _ -> None
              end
          | Some (QAll (bs, pats, phi)) when types_match bs ->
              begin match destruct_typ_as_formula phi with
              | None ->
                  let! bv' = is_applied cfg bs phi in
                  guard (S.bv_eq bv bv');!
                  (* Case 3 *)
                  if cfg.debug.wpe then
                      Format.print_string "WPE> Case 3\n";
                  let q', chgd = replace_full_applications_with bv (List.length bs) U.t_true q in
                  guard chgd;! (* If nothing triggered, do not rewrite to itself to avoid infinite loops *)
                  Some q'
              | Some (BaseConn (lid, [(p, _)])) when Ident.lid_equals lid PC.not_lid ->
                  let! bv' = is_applied cfg bs p in
                  guard (S.bv_eq bv bv');!
                  if cfg.debug.wpe then
                    Format.print_string "WPE> Case 4\n";
                  let q', chgd = replace_full_applications_with bv (List.length bs) U.t_false q in
                  guard chgd;!
                  Some q'
              | _ ->
                  None
              end
          | _ -> None
          end
        in
        let phi' = U.mk_app (S.fvar PC.imp_lid None) [S.as_arg p; S.as_arg q'] in
        Some phi'
    | _ -> None

// A very F*-specific optimization:
//  1)  forall f.                       (f ==> E[f])     ~>     E[True]
//  2)  forall f.                      (~f ==> E[f])     ~>     E[False]
//
//  3)  forall f. (forall j1 ... jn. f j1 ... jn)    ==> E
//  ~>  forall f. (forall j1 ... jn. f j1 ... jn)    ==> E', where every full application of `f` to `n` binders is rewritten to true
//
//  4)  forall f. (forall j1 ... jn. ~(f j1 ... jn)) ==> E
//  ~>  forall f. (forall j1 ... jn. ~(f j1 ... jn)) ==> E', idem rewriting to false
// reurns the rewritten formula.
let is_forall_const cfg (phi : term) : ML (option term) =
  let open FStarC.Syntax.Formula in
    match Syntax.Formula.destruct_typ_as_formula phi with
    | Some (QAll ([b], _, phi')) ->
        let open FStarC.Class.Monad in
        if cfg.debug.wpe then
            Format.print2 "WPE> QAll [%s] %s\n" (show b.binder_bv) (show phi');
        let! phi' = is_quantified_const cfg b.binder_bv phi' in
        Some (U.mk_forall (cfg.tcenv.universe_of cfg.tcenv b.binder_bv.sort) b.binder_bv phi')

    | _ -> None

(* The one-point rule:
     exists x. (... /\ x == v /\ ...)          ~>   (... /\ ...)[v/x]
   where [x] does not occur in [v].  Sequencing computations introduces one
   quantifier per intermediate value, each pinned down by such an equation;
   without this rule postconditions become unreadable and, more importantly,
   very hard for the SMT solver.

   The dual rule for [forall x. (... /\ x == v /\ ...) ==> q] is deliberately
   *not* applied: substituting a definition into a verification condition is
   what makes VCs blow up exponentially (see issue #3800), and the SMT encoding
   emits a universally quantified hypothesis as a [declare-fun]/[assert] pair,
   which is exactly the shape we want.  Write [let unfold] to ask for
   substitution. *)
let is_one_point cfg (phi : term) : ML (option term) =
  let rec conjuncts (t:term) : ML (list term) =
    let hd, args = U.head_and_args_full t in
    match (U.un_uinst hd).n, args with
    | Tm_fvar fv, [(a, _); (b, _)] when S.fv_eq_lid fv PC.and_lid ->
      conjuncts a @ conjuncts b
    | _ -> [t] in
  let mk_conjs (ts:list term) : ML term =
    List.fold_right U.mk_conj_simp ts U.t_true in
  (* [Some v] if [t] is [x == v] or [v == x], with [x] not free in [v]. *)
  let as_defn (x:bv) (t:term) : ML (option term) =
    let is_x (t:term) =
      match (SS.compress t).n with
      | Tm_name y -> S.bv_eq x y
      | _ -> false in
    let hd, args = U.head_and_args_full t in
    match (U.un_uinst hd).n, args with
    | Tm_fvar fv, [_; (lhs, _); (rhs, _)] when S.fv_eq_lid fv PC.eq2_lid ->
      if is_x lhs && not (FStarC.Class.Setlike.mem x (Free.names rhs)) then Some rhs
      else if is_x rhs && not (FStarC.Class.Setlike.mem x (Free.names lhs)) then Some lhs
      else None
    | _ -> None in
  (* Split the conjuncts of [t] into a defining equation for [x] and the rest. *)
  let split (x:bv) (t:term) : ML (option (term & term)) =
    let cs = conjuncts t in
    let rec go (pre:list term) (cs:list term) : ML (option (term & term)) =
      match cs with
      | [] -> None
      | c::cs ->
        match as_defn x c with
        | Some v -> Some (v, mk_conjs (List.rev pre @ cs))
        | None -> go (c::pre) cs in
    go [] cs in
  let quant =
    let hd, args = U.head_and_args_full phi in
    match (U.un_uinst hd).n, args with
    | Tm_fvar fv, [(t, _)]
    | Tm_fvar fv, [_; (t, _)] ->
      if S.fv_eq_lid fv PC.forall_lid then Some (true, t)
      else if S.fv_eq_lid fv PC.exists_lid then Some (false, t)
      else None
    | _ -> None in
  (* Eliminating [x] also discards the typing hypothesis [x : sort] that the
     binder carried, so it has to be restated for [v]. *)
  let typing (x:bv) (v:term) : ML term = U.refinement_hypothesis x.sort v in
  (* Substituting duplicates [v] once per occurrence of the binder.  When [v]
     is large that blows the verification condition up (nested
     [indefinite_description]s, say), which is far worse than keeping the
     quantifier.  Bail out in that case. *)
  let keep_if_small (res:term) : ML (option term) =
    if U.sizeof res > U.sizeof phi + 100 then None else Some res in
  match quant with
  | Some (is_forall, t) ->
    (match (SS.compress t).n with
     | Tm_abs {b; body} ->
       let bs, body = SS.open_term [b] body in
       let x = (List.hd bs).binder_bv in
       (* Do not disturb SMT patterns. *)
       (match (SS.compress body).n with
        | Tm_meta {meta=Meta_pattern _} -> None
        | _ ->
          if is_forall then None
          else
            match split x body with
            | Some (v, rest) ->
              keep_if_small (SS.subst [NT (x, v)] (U.mk_conj_simp (typing x v) rest))
            | None -> None)
     | _ -> None)
  | None -> None

(* For each of the norm requests in pervasives. *)
type norm_request_kind =
  | NormalizeTerm
  | Normalize
  | Norm

let is_norm_request_head (fv : S.fv) : ML (option norm_request_kind) =
  match () with
  | _ when S.fv_eq_lid fv PC.normalize_term -> Some NormalizeTerm
  | _ when S.fv_eq_lid fv PC.normalize -> Some Normalize
  | _ when S.fv_eq_lid fv PC.norm -> Some Norm
  | _ -> None

(* GM: Please consider this function private outside of this recursive
 * group, and call `normalize` instead. `normalize` will print timing
 * information when --debug NormTop is given, which makes it a
 * whole lot easier to find normalization calls that are taking a long
 * time. *)
let with_budget (n:int) (f: unit -> ML 'a) : ML 'a =
  let saved = !budget in
  budget := n;
  let r = try f () with e -> (budget := saved; raise e) in
  budget := saved;
  r

(* The configuration in which [spec_arg_replacements] and [arg_uses] look at
   types.  It erases nothing itself: what to erase is what they are computing. *)
let spec_arg_cfg (env:Env.env) : ML Cfg.cfg =
  Cfg.config [UnfoldUntil delta_constant;
              AllowUnboundUniverses; EraseUniverses;
              Beta; Iota; HNF; Unascribe]
             ({ env with erase_erasable_args = false })

let rec is_arity (t:term) : ML bool =
  match (U.unrefine (U.unascribe t)).n with
  | Tm_type _ -> true
  | Tm_arrow _ ->
    let _, c = U.arrow_formals_comp t in
    is_arity (U.comp_result c)
  | _ -> false

(* Whether a value of the non-informative type [t] can be matched on or
   revealed; see [spec_arg_replacements]. *)
let rec eliminable (env:Env.env) (t:term) : ML bool =
  let t = U.unrefine (U.unascribe t) in
  match t.n with
  | Tm_arrow _ ->
    let _, c = U.arrow_formals_comp t in
    eliminable env (U.comp_result c)
  | _ ->
    let hd, _ = U.head_and_args_full t in
    match (U.un_uinst (SS.compress hd)).n with
    | Tm_fvar fv ->
      fv_eq_lid fv PC.erased_lid
      || (not (fv_eq_lid fv PC.unit_lid)
          && (match Env.lookup_qname env (S.lid_of_fv fv) with
              | Some (Inr ({sigel = Sig_inductive_typ _}, _), _) -> true
              | _ -> false))
    | _ -> false

(* Issue #4828.  When normalizing for extraction, an argument of an
   application whose binder is computationally irrelevant is erased by every
   backend, so normalizing it is wasted work -- and it can be a great deal of
   work, since such arguments are typically specifications (an implicit [prop]
   or [slprop]) built from many [unfold] definitions.  [spec_arg_tab] caches,
   per top-level name, the replacement to use at each binder position (see
   [spec_arg_replacements]).  The cache lives in the environment
   ([env.spec_arg_tab]), which flushes it whenever a declaration is added. *)

let rec norm : cfg -> env -> stack -> term -> ML term =
    fun cfg env stack t ->
        charge_step ();
        let rec collapse_metas st =
          match st with
          (* Keep only the outermost Meta_monadic *)
          | Meta (_, Meta_monadic _, _) :: Meta(e, Meta_monadic m, r) :: st' ->
            collapse_metas (Meta (e, Meta_monadic m, r) :: st')
          | _ -> st
        in
        let stack = collapse_metas stack in
        let t =
            if cfg.debug.norm_delayed
            then (match t.n with
                  | Tm_delayed _ ->
                    Format.print1 "NORM delayed: %s\n" (show t)
                  | _ -> ());
            compress t
        in
        log cfg (fun () ->
          Format.print5 ">>> %s (no_full_norm=%s)\nNorm %s with %s env elements; top of the stack = %s\n"
                                        (tag_of t)
                                        (show cfg.steps.no_full_norm)
                                        (show t)
                                        (show (List.length env))
                                        (show (fst <| firstn 4 stack)));
        log_cfg cfg (fun () -> Format.print1 ">>> cfg = %s\n" (show cfg));
        match t.n with
          // Values
          | Tm_unknown
          | Tm_constant _
          | Tm_name _
          | Tm_lazy _ ->
            rebuild cfg empty_env stack t

          // These three are just constructors; no delta steps can apply.
          // Note: we drop the environment, no free indices here
          | Tm_fvar({ fv_qual = Some Data_ctor })
          | Tm_fvar({ fv_qual = Some (Record_ctor _) }) ->
            log_unfolding cfg (fun () -> Format.print1 " >> This is a constructor: %s\n" (show t));
            rebuild cfg empty_env stack t

          // Normalization requests
          | Tm_fvar fv when
              should_consider_norm_requests cfg &&
              Some? (is_norm_request_head fv) ->
            handle_norm_request cfg env stack (Some?.v (is_norm_request_head fv)) t

          // A top-level name, possibly unfold it.
          // In either case, also drop the environment, no free indices here.
          | Tm_fvar fv ->
            let lid = S.lid_of_fv fv in
            let qninfo = Env.lookup_qname cfg.tcenv lid in
            begin
            match Env.delta_depth_of_qninfo cfg.tcenv fv qninfo with
            | Delta_constant_at_level 0 ->
              log_unfolding cfg (fun () -> Format.print1 " >> This is a constant: %s\n" (show t));
              rebuild cfg empty_env stack t
            | _ ->
              match decide_unfolding cfg stack fv qninfo with
              | Some (None, stack) -> do_unfold_fv cfg stack t qninfo fv
              | Some (Some cfg, stack) ->
                do_unfold_fv cfg stack t qninfo fv
              | None -> rebuild cfg empty_env stack t
            end

          | Tm_quoted (qt, qi) ->
            let qi = S.on_antiquoted (norm cfg env []) qi in
            let t = mk (Tm_quoted (qt, qi)) t.pos in
            rebuild cfg env stack (closure_as_term cfg env t)

          | Tm_type u ->
            let u = norm_universe cfg env u in
            rebuild cfg env stack (mk (Tm_type u) t.pos)

          | Tm_uinst(t', us) ->
            if cfg.steps.erase_universes
            then norm cfg env stack t'
            else let us = UnivArgs(List.map (norm_universe cfg env) us, t.pos) in
                 let stack = us::stack in
                 norm cfg env stack t'

          | Tm_bvar x ->
            begin match lookup_bvar env x with
                | Univ _ -> failwith "Impossible: term variable is bound to a universe"
                | Dummy -> failwith "Term variable not found"
                | Clos(env, t0, r, fix) ->
                   if not fix
                   || cfg.steps.zeta
                   || cfg.steps.zeta_full
                   then match read_memo cfg r with
                        | Some (env, t') ->
                            log cfg  (fun () -> Format.print2 "Lazy hit: %s cached to %s\n" (show t) (show t'));
                            if Cons? env
                            then norm cfg env stack t'
                            else if maybe_weakly_reduced t'
                            then match stack with
                                 | [] when cfg.steps.weak || cfg.steps.compress_uvars ->
                                   rebuild cfg env stack t'
                                 | _ -> norm cfg env stack t'
                            else rebuild cfg env stack t'
                        | None -> norm cfg env (MemoLazy r::stack) t0
                   else norm cfg env stack t0 //Fixpoint steps are excluded; so don't take the recursive knot
            end

          | Tm_abs {b; body; rc_opt=rc_opt} ->
            //
            //AR/NS: 04/26/2022:
            //       In the case of metaprograms, we reduce DIV computations in the
            //       normalizer. As a result, it could be that an abs node is
            //       wrapped in a Meta_monadic (lift or just DIV)
            //       The following code ensures that such meta wrappers do not
            //       block reduction
            //       Specifically, if the stack looks like (from top):
            //         [Meta; Meta; ..; Meta; Arg; ...]
            //       Then we remove the meta nodes so that the following argument
            //       can be applied to the lambda
            //       We only remove DIV/NDET and PURE/NDET ~> NDET/DIV lifts
            //

            //
            // Precondition for calling: top of stack should be a Meta
            //
            // Returns Some st, when st is some meta nodes stripped off from stack
            //         None,    when the stack does not have the shape noted above
            //
            let rec maybe_strip_meta_divs stack =
              let open FStarC.Ident in
              match stack with
              | [] -> None
              | Meta (_, Meta_monadic (m, _), _)::tl
                when PC.is_div_effect_lid m || PC.is_ndet_effect_lid m ->
                maybe_strip_meta_divs tl
              | Meta (_, Meta_monadic_lift (src, tgt, _), _)::tl
                when (PC.is_pure_effect_lid src || PC.is_ndet_effect_lid src) &&
                     (PC.is_div_effect_lid tgt || PC.is_ndet_effect_lid tgt) ->
                maybe_strip_meta_divs tl
              | Arg _::_ -> Some stack  //due to the precondition, this case doesn't arise in the top-level call
              | _ -> None
            in

            //
            // Reducing lambda body if strong reduction,
            //   rebuild otherwise
            //
            let fallback () =
              if cfg.steps.weak
              then let t = closure_as_term cfg env t in
                   rebuild cfg env stack t
              else let bs, body, opening = open_term' [b] body in
                   let env' = bs |> List.fold_left (fun env _ -> dummy () ::env) env in
                   let rc_opt =
                     let open FStarC.Class.Monad in
                     let! rc = rc_opt in
                     let rc = maybe_drop_rc_typ cfg rc in
                     Some {rc with residual_typ = Option.map (SS.subst opening) rc.residual_typ}
                   in
                   log cfg  (fun () -> Format.print1 "\tShifted %s dummies\n" (show <| List.length bs));
                   let cfg' = { cfg with strong = true } in
                   let body_norm = norm cfg env' (Abs(env, bs, env', rc_opt, t.pos) :: []) body in
                   rebuild cfg env stack body_norm
            in
            begin match stack with
            | UnivArgs _::_ ->
              failwith "Ill-typed term: universes cannot be applied to term abstraction"

            | Arg (Univ u, _, _)::stack_rest ->
              norm cfg ((None, Univ u, fresh_memo ()) :: env) stack_rest t
              // universe variables do not have explicit binders

            | Arg (c, _, _)::stack_rest ->
              (* Each abstraction node now binds exactly one binder, so we peel
                 off a single application here and continue with the body. *)
              log cfg  (fun () -> Format.print1 "\tShifted %s\n" (show c));
              norm cfg ((Some b, c, fresh_memo()) :: env) stack_rest body

            | MemoLazy r :: stack ->
              set_memo cfg r (env, t); //We intentionally do not memoize the strong normal form; only the WHNF
              log cfg  (fun () -> Format.print1 "\tSet memo %s\n" (show t));
              norm cfg env stack t

            | Meta _::_ ->
              //
              //Top of the stack is a meta, try stripping meta DIV nodes that
              //  may be blocking reduction
              //
              (match maybe_strip_meta_divs stack with
               | None -> fallback ()
               | Some stack -> norm cfg env stack t)
            | Match _::_
            | Projector _::_
            | Let _ :: _
            | App _ :: _
            | CBVApp _ :: _
            | Abs _ :: _
            | [] ->
              fallback ()
            end

          | Tm_app _ ->
            (* Recover the whole application spine (head and all arguments); the
               node is now unary, holding a single argument. *)
            let head, args = U.head_and_args_full t in
            let args = erase_spec_args' cfg head args in
            let args = maybe_erase_erasable_args cfg head args in
            (* Each argument is pushed together with the environment it lives
               in: they are usually all under [env], but a scrutinee that we
               have already reduced (see below) is closed. *)
            let push_args_env args stack =
              push_args_env cfg t.pos args stack
            in
            let push_args env args stack =
              push_args cfg t.pos env args stack
            in
            let fallback args =
              let stack = push_args_env args stack in
              log cfg (fun () -> Format.print1 "\tPushed %s arguments\n" (show <| List.length args));
              norm cfg env stack head
            in
            (* Projections and discriminators are reduced here, on the way down,
               rather than in [rebuild].  All that is needed of the scrutinee is
               its head constructor, so reducing it to weak head normal form is
               enough and the selected field is then normalized exactly once.
               Reducing in [rebuild] instead would normalize the whole scrutinee
               first and then normalize the selected field again, which is
               exponential in the nesting depth of the projections.

               That weak head normalization is however *speculative*: when the
               projection turns out to be stuck, the enclosing normalization
               walks the very same subterm all over again.  For a chain of
               stuck projections that is quadratic in the length of the chain
               (issue #4463), so instead of throwing the reduced scrutinee away
               we put it back into the application: the enclosing pass then
               only has to normalize what is left. *)
            let unfold_fallback args =
              (* Only when extracting; see unfold_disc_proj_for_extraction. *)
              match unfold_disc_proj_for_extraction cfg head with
              | None -> fallback args
              | Some (us_names, def) ->
                (* The universes of the head may be bound in [env] (that is how
                   do_unfold_fv passes them along), so normalize them before
                   substituting; the definition itself is closed, hence the
                   empty environment below. *)
                let us =
                  match (SS.compress head).n with
                  | Tm_uinst (_, us) -> us |> List.map (norm_universe cfg env)
                  | _ -> []
                in
                let us =
                  if List.length us = List.length us_names then Some us
                  else if cfg.steps.erase_universes || cfg.steps.allow_unbound_universes
                  then Some (us_names |> List.map (fun _ -> U_unknown))
                  else None
                in
                match us with
                | None -> fallback args
                | Some us ->
                  let def = snd (Env.inst_tscheme_with (us_names, def) us) in
                  let stack = push_args_env args stack in
                  norm cfg empty_env stack def
            in
            (match disc_proj_head cfg head with
             | Some (d, is_disc, n_indexed, idx) when List.length args > n_indexed ->
               let scrutinee0, aq = List.nth args n_indexed in
               let cfg' = whnf_cfg cfg in
               if not cfg.steps.for_extraction
               then
                 (* Keep the scrutinee inside the abstract machine.  When it
                    exposes a constructor, [rebuild] can select the constructor
                    argument closure itself instead of first closing every
                    argument with [closure_as_term]. *)
                 norm cfg' env
                   (Projector (cfg, env, head, args, n_indexed,
                               d, is_disc, idx, t.pos) :: stack)
                   scrutinee0
               else
                 (* Extraction may have to unfold a stuck declaration-only
                    projector into executable code, so retain its old fallback. *)
                 let scrutinee = norm cfg' env [] scrutinee0 in
                 (match reduce_disc_proj cfg d is_disc idx scrutinee with
                  | None ->
                    let args =
                      args |> List.mapi (fun i a ->
                        if i = n_indexed then ((scrutinee, aq), empty_env) else (a, env))
                    in
                    unfold_fallback args
                  | Some field ->
                    log cfg (fun () -> Format.print2 "Reduced projector/discriminator %s to %s\n"
                                                     (show t) (show field));
                    let _, rest = BU.first_N (n_indexed + 1) args in
                    let stack = push_args env rest stack in
                    norm cfg empty_env stack field)
             | _ ->
               let stack = push_args env args stack in
               log cfg (fun () -> Format.print1 "\tPushed %s arguments\n" (show <| List.length args));
               norm cfg env stack head)

          | Tm_refine {b=x}
              when cfg.steps.for_extraction
                 || cfg.steps.unrefine ->
            norm cfg env stack x.sort

          | Tm_refine {b=x; phi=f} -> //non tail-recursive; the alternative is to keep marks on the stack to rebuild the term ... but that's very heavy
            if cfg.steps.weak
            then match env, stack with
                    | [], [] -> //TODO: Make this work in general!
                      let t_x = norm cfg env [] x.sort in
                      let t = mk (Tm_refine {b={x with sort=t_x}; phi=f}) t.pos in
                      rebuild cfg env stack t
                    | _ -> rebuild cfg env stack (closure_as_term cfg env t)
            else let t_x = norm cfg env [] x.sort in
                 let closing, f = open_term [mk_binder x] f in
                 let f = norm cfg (dummy () ::env) [] f in
                 let t = mk (Tm_refine {b={x with sort=t_x}; phi=close closing f}) t.pos in
                 rebuild cfg env stack t

          | Tm_arrow _ ->
            if cfg.steps.weak
            then rebuild cfg env stack (closure_as_term cfg env t)
            else let bs, c = U.arrow_formals_comp_ln_strict t in
                 let bs, c = open_comp bs c in
                 let c = norm_comp cfg (bs |> List.fold_left (fun env _ -> dummy () ::env) env) c in
                 let close_binders env (bs:binders) : ML binders =
                   SS.subst_binders (env_subst env) bs
                 in
                 let bs = if cfg.steps.hnf then close_binders env bs else norm_binders cfg env bs in
                 let t = arrow bs c in
                 rebuild cfg env stack t

          | Tm_ascribed {tm=t1; eff_opt=l} when cfg.steps.unascribe ->
            norm cfg env stack t1

          | Tm_ascribed {tm=t1; asc; eff_opt=l} ->
            let rec stack_may_reduce s =
              (* Decides if the ascription would block a reduction that would
              otherwise happen. For instance if the stack begins with Arg it's
              possible that t1 reduces to a lambda, so we should beta reduce.
              Q: This may be better done in the rebuild phase, once we know the normal
              form of t1? *)
              match s with
              | Match _ :: _
              | Arg _ :: _
              | Projector _ :: _
              | App (_, {n=Tm_constant (FC.Const_reify _)}, _, _) :: _
              | MemoLazy _ :: _ when cfg.steps.beta ->
                true
              | _ ->
                false
            in
            if stack_may_reduce stack then (
                log cfg  (fun () -> Format.print_string "+++ Dropping ascription \n");
                norm cfg env stack t1 // Ascriptions should not block reduction
            ) else (
                (* Drops stack *)
                log cfg  (fun () -> Format.print_string "+++ Keeping ascription \n");
                let t1 = norm cfg env [] t1 in
                log cfg  (fun () -> Format.print_string "+++ Normalizing ascription \n");
                let asc = norm_ascription cfg env asc in
                rebuild cfg env stack (mk (Tm_ascribed {tm=U.unascribe t1; asc; eff_opt=l}) t.pos)
            )

          | Tm_match {scrutinee=head; ret_opt=asc_opt; brs=branches; rc_opt=lopt} ->
            let lopt = Option.map (maybe_drop_rc_typ cfg) lopt in
            let stack = Match(env, asc_opt, branches, lopt, cfg, t.pos)::stack in
            if cfg.steps.iota
                && cfg.steps.weakly_reduce_scrutinee
                && not cfg.steps.weak
            then let cfg' = weak_cfg cfg in
                 let head_norm = norm cfg' env [] head in
                 rebuild cfg env stack head_norm
            else norm cfg env stack head

          | Tm_let {lbs=(b, lbs); body=lbody} when is_top_level lbs && cfg.steps.compress_uvars ->
            let lbs = lbs |> List.map (fun lb ->
              let openings, lbunivs = Subst.univ_var_opening lb.lbunivs in
              let cfg = { cfg with tcenv = Env.push_univ_vars cfg.tcenv lbunivs } in
              let norm t = Subst.close_univ_vars lbunivs (norm cfg env [] (Subst.subst openings t)) in
              let lbtyp = norm lb.lbtyp in
              let lbdef = norm lb.lbdef in
              { lb with lbunivs = lbunivs; lbtyp = lbtyp; lbdef = lbdef }
            ) in

            rebuild cfg env stack (mk (Tm_let {lbs=(b, lbs); body=lbody}) t.pos)

          | Tm_let {lbs=(_, {lbname=Inr _}::_)} -> //this is a top-level let binding; nothing to normalize
            rebuild cfg env stack t

          | Tm_let {lbs=(false, [lb]); body} ->
            if Cfg.should_reduce_local_let cfg lb
            then let binder = S.mk_binder (Inl?.v lb.lbname) in
                 (* If this let is effectful, and marked with @inline_let
                  * (and it passed the typechecker), then its definition
                  * must be pure. But, it will be lifted into an effectful
                  * computation. We need to remove it to maintain a proper
                  * term structure. See the discussion in PR #2024. *)
                 let def = U.unmeta_lift lb.lbdef in
                 let env = (Some binder, Clos(env, def, fresh_cfg_memo(), false), fresh_memo ())::env in
                 log cfg (fun () -> Format.print_string "+++ Reducing Tm_let\n");
                 norm cfg env stack body

            (* If we are reifying, we reduce Div lets faithfully, i.e. in CBV *)
            (* This is important for tactics, see issue #1594 *)
            (* [lbeff] is already a root effect (ToSyntax resolves effect
               abbreviations away), so there is nothing to normalize here. *)
            else if cfg.steps.tactics
                    && (U.is_div_effect lb.lbeff || U.is_ndet_effect lb.lbeff)
            then let ffun = S.mk_Tm_abs [S.mk_binder (lb.lbname |> Inl?.v)] body None t.pos in
                 let stack = (CBVApp (env, ffun, Q_Explicit, t.pos)) :: stack in
                 log cfg (fun () -> Format.print_string "+++ Evaluating DIV Tm_let\n");
                 norm cfg env stack lb.lbdef

            else if cfg.steps.weak
            then (log cfg (fun () -> Format.print_string "+++ Not touching Tm_let\n");
                  rebuild cfg env stack (closure_as_term cfg env t))

            else let bs, body = Subst.open_term [lb.lbname |> Inl?.v |> S.mk_binder] body in
                 log cfg (fun () -> Format.print_string "+++ Normalizing Tm_let -- type");
                 let ty = norm cfg env [] lb.lbtyp in
                 let lbname =
                    let x = (List.hd bs).binder_bv in
                    Inl ({x with sort=ty}) in
                 log cfg (fun () -> Format.print_string "+++ Normalizing Tm_let -- definiens\n");
                 let lb = {lb with lbname=lbname;
                                   lbtyp=ty;
                                   lbdef=norm cfg env [] lb.lbdef;
                                   lbattrs=List.map (norm cfg env []) lb.lbattrs} in
                 let env' = bs |> List.fold_left (fun env _ -> dummy () ::env) env in
                 log cfg (fun () -> Format.print_string "+++ Normalizing Tm_let -- body\n");
                 let cfg' = { cfg with strong = true } in
                 let body_norm = norm cfg' env' (Let (env, bs, lb, t.pos) :: []) body in
                 rebuild cfg env stack body_norm

          | Tm_let {lbs=(true, lbs); body} when should_reify cfg stack ->
            (* [reify (let rec f = .. in e)] ~> [let rec f = .. in reify e].
               The definitions of a recursive let are always total, only its
               body can be effectful, so the reification simply commutes with
               it.  Without this the reify would get stuck on the let rec (we
               do not unfold fixpoints while reifying) and extraction would
               later trip over the monadic nodes left inside the body. *)
            let rec strip_reify (s:list stack_elt) : ML (option Ident.lid & list stack_elt) =
              match s with
              | App (_, {n=Tm_constant (FC.Const_reify lopt)}, _, _) :: s -> lopt, s
              | MemoLazy _ :: s' ->
                let lopt, s' = strip_reify s' in
                lopt, List.hd s :: s'
              | UnivArgs _ :: s' ->
                let lopt, s' = strip_reify s' in
                lopt, List.hd s :: s'
              | _ -> failwith "impossible: should_reify but no reify on the stack"
            in
            let lopt, stack = strip_reify stack in
            norm cfg env stack (S.mk (Tm_let {lbs=(true, lbs); body=U.mk_reify body lopt}) t.pos)

          | Tm_let {lbs=(true, lbs); body}
                when cfg.steps.compress_uvars
                  || (not cfg.steps.zeta &&
                     not cfg.steps.zeta_full &&
                     cfg.steps.pure_subterms_within_computations) -> //no fixpoint reduction allowed
            let lbs, body = Subst.open_let_rec lbs body in
            let lbs = List.map (fun lb ->
                let ty = norm cfg env [] lb.lbtyp in
                let lbname = Inl ({Inl?.v lb.lbname with sort=ty}) in
                let xs, def_body, lopt = U.abs_formals lb.lbdef in
                (* A definiens lives under the recursively bound names, and the
                   binders' *sorts* are part of the definiens: opening replaces
                   the recursive occurrences but does not renumber anything
                   around them, so the slots are still there and the sorts
                   still count them.  Normalizing [xs] in the outer [env]
                   therefore looks an outer variable up one slot too shallow --
                   a "Failed to find" failure on any inner [let rec] whose
                   arguments mention an outer type variable. *)
                let rec_env = List.map (fun _ -> dummy ()) lbs @ env in
                let xs = norm_binders cfg rec_env xs in
                let env = List.map (fun _ -> dummy ()) xs //first the bound vars for the arguments
                        @ rec_env in                      //then the recursively bound names
                let def_body = norm cfg env [] def_body in
                let lopt =
                  match lopt with
                  | Some rc -> Some ({rc with residual_typ = Option.map (norm cfg env []) rc.residual_typ })
                  | _ -> lopt in
                let def = U.abs xs def_body lopt in
                { lb with lbname = lbname;
                          lbtyp = ty;
                          lbdef = def}) lbs in
            let env' = List.map (fun _ -> dummy ()) lbs @ env in
            let body = norm cfg env' [] body in
            let lbs, body = Subst.close_let_rec lbs body in
            let t = S.mk (Tm_let {lbs=(true, lbs); body}) t.pos in
            rebuild cfg env stack t

          | Tm_let {lbs; body} when not cfg.steps.zeta && not cfg.steps.zeta_full -> //no fixpoint reduction allowed
            rebuild cfg env stack (closure_as_term cfg env t)

          | Tm_let {lbs; body} ->
            //let rec: The basic idea is to reduce the body in an environment that includes recursive bindings for the lbs
            //Consider reducing (let rec f x = f x in f 0) in initial environment env
            //We build two environments, rec_env and body_env and reduce (f 0) in body_env
            //rec_env = Clos(env, let rec f x = f x in f, memo)::env
            //body_env = Clos(rec_env, \x. f x, _)::env
            //i.e., in body, the bound variable is bound to definition, \x. f x
            //Within the definition \x.f x, f is bound to the recursive binding (let rec f x = f x in f), aka, fix f. \x. f x
            //Finally, we add one optimization for laziness by tying a knot in rec_env
            //i.e., we set memo := Some (rec_env, \x. f x)

            let env_elts, memos, _ = List.fold_right (fun lb (env_elts, memos, i) ->
                    let bv = {Inl?.v lb.lbname with index=i} in
                    let f_i = Syntax.bv_to_tm bv in
                    let fix_f_i = mk (Tm_let {lbs; body=f_i}) t.pos in
                    let memo = fresh_cfg_memo () in
                    let env_elts = (None, Clos(env, fix_f_i, memo, true), fresh_memo ())::env_elts in
                    env_elts, memo::memos, i + 1) (snd lbs) ([], [], 0) in
            let rec_env = List.rev env_elts @ env in
            let _ = List.map2 (fun lb memo -> (memo_cell cfg memo) := Some (cfg, (rec_env, lb.lbdef))) (snd lbs) memos in //tying the knot
            // NB: fold_left, since the binding structure of lbs is that righmost is closer, while in the env leftmost
            // is closer. In other words, the last element of lbs is index 0 for body, hence needs to be pushed last.
            let body_env = List.fold_left (fun env lb -> (None, Clos(rec_env, lb.lbdef, fresh_cfg_memo(), false), fresh_memo())::env)
                               env (snd lbs) in
            log cfg (fun () -> Format.print1 "reducing with knot %s\n" "");
            norm cfg body_env stack body

          | Tm_meta {tm=head; meta=m} ->
            log cfg (fun () -> Format.print1 ">> metadata = %s\n" (show m));
            begin match m with
              | Meta_monadic (m_from, ty) ->
                if cfg.steps.for_extraction
                then (
                  //In Extraction, we want to erase sub-terms with erasable effect
                  //Or pure terms with non-informative return types
                  if Env.is_erasable_effect cfg.tcenv m_from
                  || (U.is_pure_effect m_from && Env.non_informative cfg.tcenv ty)
                  then (
                    rebuild cfg env stack (S.mk (Tm_meta {tm=U.exp_unit; meta=m}) t.pos)
                  )
                  else (
                    reduce_impure_comp cfg env stack head (Inl m_from) ty
                  )
                )
                else 
                  reduce_impure_comp cfg env stack head (Inl m_from) ty

              | Meta_monadic_lift (m_from, m_to, ty) ->
                if cfg.steps.for_extraction
                then (
                  //In Extraction, we want to erase sub-terms with erasable effect
                  //Or pure terms with non-informative return types
                  if Env.is_erasable_effect cfg.tcenv m_from
                  ||  Env.is_erasable_effect cfg.tcenv m_to
                  || (U.is_pure_effect m_from && Env.non_informative cfg.tcenv ty)
                  then (
                    rebuild cfg env stack (S.mk (Tm_meta {tm=U.exp_unit; meta=m}) t.pos)
                  )
                  else (
                    reduce_impure_comp cfg env stack head (Inr (m_from, m_to)) ty
                  )
                )
                else reduce_impure_comp cfg env stack head (Inr (m_from, m_to)) ty

              | _ ->
                if cfg.steps.unmeta
                then norm cfg env stack head
                else begin match stack with
                  | _::_ ->
                    begin match m with
                      | Meta_labeled(l, r, _) ->
                        (* meta doesn't block reduction, but we need to put the label back *)
                        norm cfg env (Meta(env,m,r)::stack) head

                      | Meta_pattern (names, args) ->
                          let args = norm_pattern_args cfg env args in
                          let names =  names |> List.map (norm cfg env []) in
                          norm cfg env (Meta(env, Meta_pattern(names, args), t.pos)::stack) head
                          //meta doesn't block reduction, but we need to put the label back

                      (* Try to retain Sequence nodes when not normalizing letbindings. *)
                      | Meta_desugared Sequence when cfg.steps.do_not_unfold_pure_lets ->
                        norm cfg env (Meta(env,m,t.pos)::stack) head

                      | Meta_desugared (Machine_integer (_,_)) ->
                        (* meta doesn't block reduction,
                           but we need to put the label back *)
                        norm cfg env (Meta(env,m,t.pos)::stack) head

                      | _ ->
                          norm cfg env stack head //meta doesn't block reduction
                    end
                  | [] ->
                    let head = norm cfg env [] head in
                    let m = match m with
                        | Meta_pattern (names, args) ->
                          let names =  names |> List.map (norm cfg env []) in
                          Meta_pattern (names, norm_pattern_args cfg env args)
                        | _ -> m in
                    let t = mk (Tm_meta {tm=head; meta=m}) t.pos in
                    rebuild cfg env stack t
                end
        end //Tm_meta

        | Tm_delayed _ ->
          failwith "impossible: Tm_delayed on norm"

        | Tm_uvar _ ->
          if cfg.steps.check_no_uvars then
            failwith (Format.fmt2 "(%s) CheckNoUvars: Unexpected unification variable remains: %s"
                                  (show t.pos) (show t));
          let t = Errors.with_ctx "inlining" (fun () -> closure_as_term cfg env t) in
          rebuild cfg env stack t

(* NOTE: we do not need any environment here, since an fv does not
 * have any free indices. Hence, we use empty_env as environment when needed. *)
and do_unfold_fv (cfg:Cfg.cfg) stack (t0:term) (qninfo : qninfo) (f:fv) : ML term =
    // Second, try to unfold to the definition itself.
    let defn () = Env.lookup_definition_qninfo cfg.delta_level f.fv_name qninfo in
    let is_plugin () =
      match qninfo with
      | Some (Inr (se, None), _) -> BU.for_some (U.is_fvar PC.plugin_attr) se.sigattrs  // it is a plugin
      | _ -> false
    in
    let maybe_warn_if_unfolding_plugin () =
     if Some? cfg.steps.dont_unfold_attr                 // If we are running a tactic (probably..),
         && not (Options.no_plugins ())                   // haven't explicitly disabled plugins
         && !plugin_unfold_warn_ctr > 0                   // we haven't raised too many warnings
         && is_plugin ()                                  // and it is in fact a plugin
     then begin
       // then warn about it
       let msg = Format.fmt1 "Unfolding name which is marked as a plugin: %s" (show f) in
       Errors.log_issue f Errors.Warning_UnfoldPlugin msg;
       plugin_unfold_warn_ctr := !plugin_unfold_warn_ctr - 1
     end
    in
    // First, try to unfold to the implementation specified in the extract_as attribute (when doing extraction)
    let defn () =
      if cfg.steps.for_extraction then
        match qninfo with
        | Some (Inr (se, None), _) when Env.visible_with cfg.delta_level se.sigquals ->
          (match find_map se.sigattrs Parser.Const.ExtractAs.is_extract_as_attr with
          | Some impl -> Some ([], impl)
          | None -> defn ())
        | _ -> defn ()
      else
        defn () in
    match defn () with
       | None ->
         log_unfolding cfg (fun () ->
           Format.print2 " >> No definition found for %s (delta_level = %s)\n"
             (show f) (show cfg.delta_level));
         rebuild cfg empty_env stack t0

       | Some (us, t) ->
         begin
         log_unfolding cfg (fun () -> Format.print2 " >> Unfolded %s to %s\n" (show t0) (show t));
         maybe_warn_if_unfolding_plugin ();
         // preserve the range info on the returned term
         let t =
           if cfg.steps.unfold_until = Some delta_constant
           //we're really trying to compute here; no point propagating range information
           //which can be expensive
           then t
           else Subst.set_use_range t0.pos t
         in
         let n = List.length us in
         if n > 0
         then match stack with //universe beta reduction
                | UnivArgs(us', _)::stack ->
                  if !dbg_univ_norm then
                      List.iter (fun x -> Format.print1 "Univ (normalizer) %s\n" (show x)) us'
                  else ();
                  let env = us' |> List.fold_left (fun env u -> (None, Univ u, fresh_memo ())::env) empty_env in
                  norm cfg env stack t
                | _ when cfg.steps.erase_universes || cfg.steps.allow_unbound_universes ->
                  norm cfg empty_env stack t
                | _ -> failwith (Format.fmt1 "Impossible: missing universe instantiation on %s" (show f.fv_name))
         else norm cfg empty_env stack t
         end

and handle_norm_request (cfg:Cfg.cfg) env stack (k : norm_request_kind) (hd : term) : ML term =
  let debug = cfg.debug.print_normalized in
  if debug then
    Format.print2 "handle_norm_request %s, stack = %s\n" (show hd) (show (fst <| firstn 5 stack));

  let inherited_steps =
      (if cfg.steps.erase_universes then [EraseUniverses] else [])
    @ (if cfg.steps.allow_unbound_universes then [AllowUnboundUniverses] else [])
    @ (if cfg.steps.nbe_step then [NBE] else [])
  in
  let parse_steps s =
    match PO.try_unembed_simple s with
    | Some steps -> Some (Cfg.translate_norm_steps steps)
    | None -> None
  in
  let env_term_steps_stack =
    match k, stack with
    | NormalizeTerm, UnivArgs _ :: Arg (Clos (_, _, _, _) , _, _) :: Arg (Clos (a_env, a_t, _, _) , _, _) :: stack'
    | NormalizeTerm, Arg (Clos (_, _, _, _) , _, _) :: Arg (Clos (a_env, a_t, _, _) , _, _) :: stack'
    | Normalize, Arg (Clos (a_env, a_t, _, _) , _, _) :: stack' ->
      let steps = [Beta; Zeta; Iota; Primops; UnfoldUntil delta_constant; Reify] in
      let steps = DontUnfoldAttr [PC.tac_opaque_attr] :: inherited_steps @ steps in
      Some (a_env, a_t, steps), stack'
    | Norm, UnivArgs _ :: Arg (Clos (s_env, s_t, _, _), _, _) :: Arg (Clos (_, _, _, _) , _, _) :: Arg (Clos (a_env, a_t, _, _) , _, _) :: stack'
    | Norm, Arg (Clos (s_env, s_t, _, _), _, _) :: Arg (Clos (_, _, _, _) , _, _) :: Arg (Clos (a_env, a_t, _, _) , _, _) :: stack' ->
      let cfg' = { cfg with steps = { cfg.steps with unfold_only = None
                                                  ; unfold_fully = None
                                                  ; do_not_unfold_pure_lets = false };
                            delta_level=[Unfold delta_constant];
                            normalize_pure_lets=true} in
      let s_t = norm cfg' s_env [] s_t in
      begin match parse_steps s_t with
      | Some s ->
        let s = DontUnfoldAttr [PC.tac_opaque_attr] :: inherited_steps @ s in
        Some (a_env, a_t, s), stack'
      | None ->
        if debug then
          Format.print2 "handle_norm_request: couldn't parse steps %s in env %s\n" (show s_t) (show s_env);
        None, stack
      end
    | _ ->
      None, stack
  in
  match env_term_steps_stack with
  | None, stack ->
    (* Couldn't parse the norm request, treat as a normal application, args already on stack *)
    if debug then
      Format.print2 "Couldn't recognize norm request %s;; stack = %s\n" (show hd) (show stack);
    rebuild cfg env stack hd

  | Some (t_env, tm, s), stack when is_nbe_request s ->
     let tm' = closure_as_term cfg t_env tm in
     let tm_norm, elapsed = Timing.record_ms (fun _ -> nbe_eval cfg s tm') in
     if debug then
     begin
       let cfg' = Cfg.config s cfg.tcenv in
       // Format.print1 "NBE result timing (%s ms)\n"
       //        (show (snd (BU.time_diff start fin)))
       Format.print4 "NBE result timing (%s ms){\nOn term {\n%s\n}\nwith steps {%s}\nresult is{\n\n%s\n}\n}\n"
              (show elapsed)
              (show tm')
              (show cfg')
              (show tm_norm)
     end;
     rebuild cfg env stack tm_norm

  | Some (t_env, tm, s), stack ->
    let open FStarC.Errors.Msg in
    let open FStarC.Pprint in
    if debug then
      Errors.diag tm.pos [
        text <| Format.fmt1 "Starting norm request on `%s`." (show tm);
        text "Steps =" ^/^ text (show s);
        ];
    let delta_level =
      if s |> BU.for_some (function UnfoldUntil _ | UnfoldOnly _ | UnfoldFully _ -> true | _ -> false)
      then [Unfold delta_constant]
      else if cfg.steps.for_extraction
      then [Env.Eager_unfolding_only; Env.InliningDelta]
      else [NoDelta]
    in
    let cfg' = {cfg with steps = ({ to_fsteps s
                                    with in_full_norm_request=true;
                                          for_extraction=cfg.steps.for_extraction})
                      ; delta_level = delta_level
                      ; normalize_pure_lets = true } in
    (* We reduce the term in an empty stack to prevent unwanted interactions.
    Later, we rebuild the normalized term with the current stack. This is
    not a tail-call, but this happens rarely enough that it should not be a problem. *)
    let t0 = Timing.now_ns () in
    let tm_normed = norm cfg' t_env [] tm in
    maybe_debug cfg tm_normed (Some (tm, t0));
    rebuild cfg t_env stack tm_normed

and reduce_impure_comp cfg env stack (head : term) // monadic term
                                     (m : either monad_name (monad_name & monad_name))
                                        // relevant monads.
                                        // Inl m - this is a Meta_monadic with monad m
                                        // Inr (m, m') - this is a Meta_monadic_lift with monad m
                                     (t : typ) // annotated type in the Meta
                                     : ML term =
    (* We have an impure computation, and we aim to perform any pure      *)
    (* steps within that computation.                                     *)

    (* This scenario arises primarily as we extract (impure) programs and *)
    (* partially evaluate them before extraction, as an optimization.     *)

    (* First, we reduce **the type annotation** t with an empty stack (as *)
    (* it's not applied to anything)                                      *)

    (* Then, we reduce the monadic computation `head`, in a stack marked  *)
    (* with a Meta_monadic, indicating that this reduction should         *)
    (* not consume any arguments on the stack. `rebuild` will notice      *)
    (* the Meta_monadic marker and reconstruct the computation after      *)
    (* normalization.                                                     *)
    let t = norm cfg env [] t in
    (* monadic annotations don't block reduction, but we need to put the label back *)
    let metadata = match m with
                   | Inl m -> Meta_monadic (m, t)
                   | Inr (m, m') -> Meta_monadic_lift (m, m', t)
    in
    norm cfg env (Meta(env,metadata, head.pos)::stack) head

and do_reify_monadic (fallback: unit -> ML term) cfg env stack (top : term) (m : monad_name) (t : typ) : ML term =
    (* Precondition: the stack head is an App (reify, ...) *)
    begin match stack with
    | App (_, {n=Tm_constant (FC.Const_reify _)}, _, _) :: _ -> ()
    | _ -> failwith (Format.fmt1 "INTERNAL ERROR: do_reify_monadic: bad stack: %s" (show stack))
    end;
    let top0 = top in
    let top = U.unascribe top in
    log cfg (fun () -> Format.print2 "Reifying: (%s) %s\n" (tag_of top) (show top));
    let top = U.unmeta_safe top in
    match (SS.compress top).n with
    | Tm_let {lbs=(false, [lb]); body} ->
      (* ****************************************************************************)
      (* Monadic binding                                                            *)
      (*                                                                            *)
      (* This is reify (M.bind e1 (fun x -> e2)) which is elaborated to             *)
      (*                                                                            *)
      (*        M.bind_repr (reify e1) (fun x -> reify e2)                          *)
      (*                                                                            *)
      (* ****************************************************************************)
      let eff_name = m in
      let ed = Env.get_effect_decl cfg.tcenv eff_name in
      let _, repr = ed |> U.get_eff_repr |> Option.must in
      let _, bind_repr = ed |> U.get_bind_repr |> Option.must in
      begin match lb.lbname with
        | Inr _ -> failwith "Cannot reify a top-level let binding"
        | Inl x ->

          (* [is_return e] returns [Some e'] if [e] is a lift from Pure of [e'], [None] otherwise *)
          let is_return e =
            match (SS.compress e).n with
            | Tm_meta {tm=e; meta=Meta_monadic(_, _)} ->
              begin match (SS.compress e).n with
                | Tm_meta {tm=e; meta=Meta_monadic_lift(_, msrc, _)} when U.is_pure_effect msrc ->
                    Some (SS.compress e)
                | _ -> None
              end
           | _ -> None
          in

          match is_return lb.lbdef with
          (* We are in the case where [top] = [bind (return e) (fun x -> body)] *)
          (* which can be optimised to a non-monadic let-binding [let x = e in body] *)
          | Some e ->
            let lb = {lb with lbeff=PC.primitive_pure_lid; lbdef=e} in
            norm cfg env (List.tl stack) (S.mk (Tm_let {lbs=(false, [lb]); body=U.mk_reify body (Some m)}) top.pos)
          | None ->
            if (match is_return body with Some ({n=Tm_bvar y}) -> S.bv_eq x y | _ -> false)
            then
              (* We are in the case where [top] = [bind e (fun x -> return x)] *)
              (* which can be optimised to just keeping normalizing [e] with a reify on the stack *)
              norm cfg env stack lb.lbdef
            else (
              let rng = top.pos in

              let head = U.mk_reify lb.lbdef (Some m) in

              let body = U.mk_reify body (Some m) in
              let body_rc = {
                residual_effect=m;
                residual_flags=[];
                residual_typ=Some t
              } in
              let body = S.mk_Tm_abs [S.mk_binder x] body (Some body_rc) body.pos in

              //the bind term for the effect
              let close = closure_as_term cfg env in
              let bind_inst = match (SS.compress bind_repr).n with
                | Tm_uinst (bind, [_ ; _]) ->
                    S.mk (Tm_uinst (bind, [ universe_of_ln cfg.tcenv (close lb.lbtyp)
                                          ; universe_of_ln cfg.tcenv (close t)]))
                    rng
                | _ ->
                  raise_error rng Errors.Fatal_UnexpectedEffect
                    (Format.fmt2 "The bind combinator of effect %s must be polymorphic in exactly two universes (%s)"
                       (show ed.mname) (show bind_repr)) in

              (* arguments to the bind term: a b f g *)
              let bind_inst_args f_arg =
                [as_arg lb.lbtyp; as_arg t; as_arg f_arg; as_arg body] in

              (*
               * if M is total, then its reification is also Tot, in that case we construct:
               *   bind (reify f) (fun x -> reify g)
               * however, if M is not total, then (reify f) is Dv, and then we construct:
               *   let uu__ = reify f in bind uu_ (fun x -> reify g)
               *)
              let reified =
                let is_total_effect = Env.is_total_effect cfg.tcenv eff_name in
                if is_total_effect
                  || Ident.lid_equals eff_name PC.effect_TAC_lid
                then S.mk_Tm_app bind_inst (bind_inst_args head) rng
                else
                  let lb_head, head_bv, head =
                    let bv = S.new_bv None x.sort in
                    let lb =
                        { lbname = Inl bv;
                          lbunivs = [];
                          lbtyp = U.mk_app repr [S.as_arg x.sort];
                          lbeff = if is_total_effect then PC.primitive_pure_lid
                                                     else PC.primitive_div_lid;
                          lbdef = head;
                          lbattrs = [];
                          lbpos = head.pos;
                        }
                    in
                    lb, bv, S.bv_to_name bv in
                  S.mk (Tm_let {lbs=(false, [lb_head]);
                     body=SS.close [S.mk_binder head_bv] <|
                          S.mk_Tm_app bind_inst (bind_inst_args head) rng}) rng in

              log cfg (fun () -> Format.print2 "Reified (1) <%s> to %s\n" (show top0) (show reified));
              norm cfg env (List.tl stack) reified
            )
      end
    | Tm_let {lbs=(true, lbs); body} ->
      (* [reify (let rec f = .. in e)] ~> [let rec f = .. in reify e], see the
         comment on the corresponding case of [norm]. *)
      norm cfg env (List.tl stack)
           (S.mk (Tm_let {lbs=(true, lbs); body=U.mk_reify body (Some m)}) top.pos)

    | Tm_app _ ->
        (* The typechecker hoists all effectful subterms of an application into
           explicit let-bindings (see TcTerm.monadic_application), so by the time
           we get here the application itself is pure: just push the reify
           marker back and keep normalizing. *)
        log cfg (fun () -> Format.print1 "Reified (2) <%s>\n" (show top0));
        norm cfg env (List.tl stack) (U.mk_reify top (Some m))

    // Doubly-annotated effect.. just take the outmost one. (unsure..)
    | Tm_meta {tm=e; meta=Meta_monadic _} ->
        do_reify_monadic fallback cfg env stack e m t

    | Tm_meta {tm=e; meta=Meta_monadic_lift (msrc, mtgt, t')} ->
        let lifted = reify_lift cfg e msrc mtgt (closure_as_term cfg env t') in
        log cfg (fun () -> Format.print1 "Reified lift to (2): %s\n" (show lifted));
        norm cfg env (List.tl stack) lifted

    | Tm_match {scrutinee=e; ret_opt=asc_opt; brs=branches; rc_opt=lopt} ->
      (* Commutation of reify with match, note that the scrutinee should never be effectful    *)
      (* (should be checked at typechecking and elaborated with an explicit binding if needed) *)
      (* reify (match e with p -> e') ~> match e with p -> reify e' *)
      let branches = branches |> List.map (fun (pat, wopt, tm) -> pat, wopt, U.mk_reify tm (Some m)) in
      let tm = mk (Tm_match {scrutinee=e; ret_opt=asc_opt; brs=branches; rc_opt=lopt}) top.pos in
      norm cfg env (List.tl stack) tm

    | _ ->
      fallback ()

(* Reifies the lifting of the term [e] of type [t] from computational  *)
(* effect [msrc] to computational effect [mtgt] using lifting data in [env] *)
and reify_lift cfg e msrc mtgt t : ML term =
  let env = cfg.tcenv in
  log cfg (fun () -> Format.print3 "Reifying lift %s -> %s: %s\n"
        (Ident.string_of_lid msrc) (Ident.string_of_lid mtgt) (show e));
  match Env.lookup_lift env (msrc) (mtgt) with
  | Some (_, lift) ->
    (* An explicit lift was given. Feed it the reified source computation if the
       source effect is itself reifiable, and a thunk otherwise. *)
    let lift = match (SS.compress lift).n with
      | Tm_uinst (lift_tm, [_]) -> S.mk (Tm_uinst (lift_tm, [universe_of_ln env t])) e.pos
      | _ -> lift in
    let e =
      if Env.is_reifiable_effect env msrc
      then U.mk_reify e (Some msrc)
      else S.mk
             (Tm_abs {b=S.null_binder S.t_unit;
                      body=e;
                      rc_opt=Some ({ residual_effect = msrc; residual_typ = Some t; residual_flags = [] })})
             e.pos in
    S.mk_Tm_app lift [as_arg t; as_arg e] e.pos

  | None ->
    (* No explicit lift: the source computation must be pure or divergent, and we
       inject it with the target effect's [return]. *)
    if not (U.is_pure_effect msrc || U.is_div_effect msrc ||
            U.is_ndet_effect msrc || U.is_ghost_effect msrc)
    then failwith (Format.fmt2 "Impossible : trying to reify a non-reifiable lift (from %s to %s)"
                     (Ident.string_of_lid msrc) (Ident.string_of_lid mtgt));
    let ed = Env.get_effect_decl env (mtgt) in
    let _, repr = ed |> U.get_eff_repr |> Option.must in
    let _, return_repr = ed |> U.get_return_repr |> Option.must in
    let return_inst = match (SS.compress return_repr).n with
        | Tm_uinst(return_tm, [_]) ->
            S.mk (Tm_uinst (return_tm, [universe_of_ln env t])) e.pos
        | _ ->
          raise_error e.pos Errors.Fatal_UnexpectedEffect
            (Format.fmt2 "The return combinator of effect %s must be polymorphic in exactly one universe (%s)"
               (show ed.mname) (show return_repr)) in

    let lb_e, e_bv, e =
      let bv = S.new_bv None t in
      let lb =
          { lbname = Inl bv;
            lbunivs = [];
            lbtyp = U.mk_app repr [S.as_arg t];
            lbeff = msrc;
            lbdef = e;
            lbattrs = [];
            lbpos = e.pos;
          }
      in
      lb, bv, S.bv_to_name bv
    in

    S.mk (Tm_let {lbs=(false, [lb_e]);
                  body=SS.close [S.mk_binder e_bv] <|
                       S.mk_Tm_app return_inst [as_arg t ; as_arg e] e.pos}
    ) e.pos

and norm_pattern_args cfg env args : ML (list (list (arg))) =
    (* Drops stack *)
    args |> List.map (List.map (fun (a, imp) -> norm cfg env [] a, imp))

and norm_comp : cfg -> env -> comp -> ML comp =
    fun cfg env comp ->
        log cfg (fun () -> Format.print2 ">>> %s\nNormComp with with %s env elements\n"
                                        (show comp)
                                        (show (List.length env)));
        match comp.n with
            | Comp ct ->
              let flags = ct.flags |> List.map (function
                | DECREASES (Decreases_lex l) ->
                  DECREASES (l |> List.map (norm cfg env []) |> Decreases_lex)
                | DECREASES (Decreases_wf rel e) ->
                  DECREASES (Decreases_wf (norm cfg env [] rel) (norm cfg env [] e))
                (* Patterns are otherwise left alone, but the solutions of
                   their unification variables must be compressed (or
                   removed, by [remove_uvar_solutions]) as everywhere else:
                   the elaborated term is what is kept. *)
                | SMTPAT p when cfg.steps.compress_uvars ->
                  SMTPAT (norm cfg env [] p)
                | f -> f) in
              let result_typ = norm cfg env [] ct.result_typ in
              { mk_Comp ({ct with result_typ  = result_typ;
                                  flags       = flags}) with pos = comp.pos }

and norm_binder (cfg:Cfg.cfg) (env:env) (b:binder) : ML binder =
    let x = { b.binder_bv with sort = norm cfg env [] b.binder_bv.sort } in
    let imp = match b.binder_qual with
              | S.BQ_Meta t -> S.BQ_Meta (closure_as_term cfg env t)
              | i -> i in
    let attrs = List.map (norm cfg env []) b.binder_attrs in
    S.mk_binder_with_attrs x imp b.binder_positivity attrs

and norm_binders : cfg -> env -> binders -> ML binders =
    fun cfg env bs ->
        let nbs, _ = List.fold_left (fun (nbs', env) b ->
            let b = norm_binder cfg env b in
            (b::nbs', dummy () ::env) (* crossing a binder, so shift environment *))
            ([], env)
            bs in
        List.rev nbs

(* Issue #4828.  For each binder of [fv]'s type, the term that may stand for
   an argument in that position when extracting, or [None] if the argument has
   to be kept:

   - a [prop] (or a total function into [prop]) is replaced by [l_True]
     (under the same binders).  It is a type, so it is replaced by one, and
     backends that compile types still see a well-formed one; but which
     proposition it is cannot matter at run time.
   - a value of a non-informative type other than [unit] -- [slprop],
     [erased t], [squash p], or any type marked [erasable] -- is replaced by
     [()], as [maybe_erase_erasable_args] does for one marked [erasable].
     Arities ([Type], [eqtype], [a -> Type], ...) are kept: backends that
     compile types need them.  So is [unit], which is how a thunk is written.
   - except that a value of an *eliminable* non-informative type -- an
     [erasable] inductive or [erased t] (or a function into one), which,
     unlike [slprop] or [squash p], can be matched on or revealed -- is kept
     when the result of [fv] can depend on it, that is, when [fv] is ghost, or
     returns an arity or an eliminable non-informative type itself; and when
     the type of a run-time value can: a type computed from it ([conc s]
     matching on an erasable [s:shape]) is what backends compiling types need,
     and so is the erasable data it is computed from ([ICons w tl]).
     [arg_uses] says when that is the case.  Otherwise the argument only
     matters to specifications: an informative result (a record with [erased]
     fields, say) cannot depend on it, and a non-eliminable one ([slprop]) is
     erased wherever it is relevant.

   A primitive step may need its arguments ([FStar.Ghost.reveal (hide x)]),
   so its arguments are never replaced. *)
and spec_arg_replacements (cfg:cfg) (fv:fv) : ML (list (option term)) =
  let l = S.lid_of_fv fv in
  if Some? (find_prim_step cfg fv) then [] else
  let tab = cfg.tcenv.spec_arg_tab in
  let k = Ident.string_of_lid l in
  match HashTable.try_find tab k with
  | Some r -> r
  | None ->
    let r =
      match Env.try_lookup_lid cfg.tcenv l with
      | None -> []
      | Some ((_, ty), _) ->
        let bs, res_c = U.arrow_formals_comp ty in
        let env' = Env.push_binders cfg.tcenv bs in
        let cfg' = spec_arg_cfg env' in
        let uses = mk_ref None in
        let used_in_type (i:int) : ML bool =
          let us = match !uses with
                   | Some us -> us
                   | None -> let us = arg_uses cfg fv in uses := Some us; us in
          i < List.length us && Use_in_type? (List.nth us i) in
        let is_prop (t:term) : ML bool =
          match (U.un_uinst (U.unascribe (SS.compress t))).n with
          | Tm_fvar fv -> fv_eq_lid fv PC.prop_lid
          | _ -> false in
        (* Whether [fv] may eliminate an eliminable argument into its result:
           only a non-informative result can depend on one. *)
        let keeps_eliminable () : ML bool =
          let res = norm cfg' [] [] (U.comp_result res_c) in
          is_arity res
          || U.is_ghost_effect (U.comp_effect_name res_c)
          || (Env.non_informative cfg.tcenv res && eliminable cfg.tcenv res) in
        bs |> List.mapi (fun i (b:binder) ->
          let sort = b.binder_bv.sort in
          let pbs, c = U.arrow_formals_comp sort in
          if is_prop sort then Some U.t_true
          else if Cons? pbs && U.is_tot_or_gtot_comp c && is_prop (U.comp_result c)
                  && FStarC.Class.Setlike.is_empty (Free.names (U.arrow pbs (S.mk_Total U.t_true)))
          then Some (U.abs pbs U.t_true None)
          else if U.is_exactly_unit sort then None
          else
            let nsort = norm cfg' [] [] sort in
            if U.is_exactly_unit nsort || is_arity nsort then None
            else if Env.non_informative cfg.tcenv nsort
                    && not (eliminable cfg.tcenv nsort && (keeps_eliminable () || used_in_type i))
            then Some U.exp_unit
            else None)
    in
    HashTable.add tab k r;
    r

(* How [fv] uses each of its arguments, as far as the types of run-time values
   are concerned; see [Env.arg_use].

   Such a type may occur in the type of [fv], or only in its definition, where
   an argument may also be passed on to a function that uses it in a type.
   What counts is the representation of the type.  That does not depend on a
   refinement, on a pre- or postcondition, or on anything else that is
   irrelevant: these are where most erased arguments are used, and reducing
   those arguments is what issue #4828 is about.

   For an inductive type, what counts is the types of the fields of its
   constructors.  They can only depend on its parameters: an index says which
   constructors a value can have, not how they are represented.

   For a recursive function or type this is a least fixed point. *)
and arg_uses (cfg:cfg) (fv:fv) : ML (list arg_use) =
  let l = S.lid_of_fv fv in
  let tab = cfg.tcenv.arg_use_tab in
  let k = Ident.string_of_lid l in
  match HashTable.try_find tab k with
  | Some r -> r
  | None ->
    match Env.try_lookup_lid cfg.tcenv l with
    | None -> []
    | Some ((_, ty), _) ->
      let bs, res_c = U.arrow_formals_comp ty in
      let cfg' = spec_arg_cfg (Env.push_binders cfg.tcenv bs) in
      let datacons =
        match Env.lookup_qname cfg.tcenv l with
        | Some (Inr ({sigel = Sig_inductive_typ {ds}}, _), _) -> Some ds
        | _ -> None in
      let def =
        match Env.lookup_definition [Unfold delta_constant] cfg.tcenv l with
        | Some (_, def) -> Some def
        | None -> None in
      let is_type = is_arity (norm cfg' [] [] (U.comp_result res_c)) in
      let any_use = is_type && None? datacons && None? def in
      let record (names:FlatSet.t bv) : ML (list arg_use) =
        let r = binder_uses cfg' any_use bs names in
        HashTable.add tab k r;
        r in
      (* [names ()] may look at what has been recorded so far. *)
      let rec fix (names:unit -> ML (FlatSet.t bv)) (r:list arg_use) : ML (list arg_use) =
        let r' = record (names ()) in
        if List.forall2 (fun u u' -> Use_in_type? u = Use_in_type? u') r r'
        then r'
        else fix names r' in
      let improvable (r:list arg_use) : ML bool =
        List.existsb (fun u -> Use_value? u || Use_none? u) r in
      (* Name the first binders in [xs] like those in [bs]. *)
      let rec instantiate (xs bs:binders) (s:list subst_elt) : ML (binders & list subst_elt) =
        match xs, bs with
        | x::xs, b::bs ->
          instantiate xs bs (NT (x.binder_bv, S.bv_to_name b.binder_bv) :: s)
        | _ -> xs, s in
      match datacons with
      | Some ds ->
        let r = record (Setlike.empty ()) in
        if not (improvable r) then r else
        let nparams =
          match Env.num_inductive_ty_params cfg.tcenv l with
          | Some n -> n
          | None -> 0 in
        let params, _ = List.splitAt nparams bs in
        let fields = ds |> List.collect (fun d ->
          let _, t = Env.lookup_datacon cfg.tcenv d in
          let xs, _ = U.arrow_formals_comp t in
          let xs, s = instantiate xs params [] in
          xs |> List.map (fun (x:binder) -> SS.subst s x.binder_bv.sort)) in
        let names () : ML (FlatSet.t bv) =
          List.fold_left
            (fun s t -> Setlike.union s (value_type_names cfg cfg' t))
            (Setlike.empty ())
            fields in
        fix names r
      | None ->
        let in_sig =
          if is_type then Setlike.empty ()
          else signature_type_names cfg cfg' bs res_c in
        let r = record in_sig in
        match def with
        | Some def when improvable r ->
          let xs, body, _ = U.abs_formals def in
          let xs, s = instantiate xs bs [] in
          let body = SS.subst s (U.abs xs body None) in
          let params = Setlike.from_list (List.map (fun b -> b.binder_bv) bs) in
          fix (fun () ->
                 if is_type then type_names cfg cfg' body
                 else Setlike.union in_sig (body_type_names cfg cfg' params body))
              r
        | _ -> r

(* The uses of the binders [bs] of a function, given the names that the
   representations of types depend on.  If [any_use], then the function returns
   a type that we know nothing about, which any argument may matter to. *)
and binder_uses (cfg':cfg) (any_use:bool) (bs:binders) (names:FlatSet.t bv)
  : ML (list arg_use) =
  bs |> List.map (fun (b:binder) ->
    let sort = norm cfg' [] [] b.binder_bv.sort in
    let irrelevant = Env.non_informative cfg'.tcenv sort in
    if is_arity sort then Use_type
    else if irrelevant && not (eliminable cfg'.tcenv sort) then Use_none
    (* An [erased Type] is a type its author asked not to keep. *)
    else if irrelevant && is_erased_arity cfg' sort then Use_none
    else if any_use || Setlike.mem b.binder_bv names then Use_in_type
    else if irrelevant then Use_none
    else Use_value)

and is_erased_arity (cfg':cfg) (t:term) : ML bool =
  let hd, args = U.head_and_args_full (U.unrefine t) in
  match (U.un_uinst (SS.compress hd)).n, args with
  | Tm_fvar fv, [(a, _)] ->
    fv_eq_lid fv PC.erased_lid && is_arity (norm cfg' [] [] a)
  | _ -> false

(* The names that the representation of a value of type [t] depends on; none if
   it has none. *)
and value_type_names (cfg cfg':Cfg.cfg) (t:term) : ML (FlatSet.t bv) =
  if Setlike.is_empty (Free.names t)
  || Env.non_informative cfg'.tcenv (norm cfg' [] [] t)
  then Setlike.empty ()
  else type_names cfg cfg' t

(* The names that the representation of the type [t], or of a type that the
   type function [t] returns, depends on. *)
and type_names (cfg cfg':Cfg.cfg) (t:term) : ML (FlatSet.t bv) =
  if Setlike.is_empty (Free.names t) then Setlike.empty () else
  (* Unfolding a recursive function may expose another call to it, and so on
     forever if its argument is not a constant.  So leave these calls alone, and
     rely on what [arg_uses] says about them. *)
  let no_zeta = { cfg' with steps = { cfg'.steps with zeta = false } } in
  let t = U.unmeta (norm no_zeta [] [] t) in
  match (SS.compress t).n with
  | Tm_type _ -> Setlike.empty ()
  | Tm_refine {b} -> type_names cfg cfg' b.sort
  | Tm_abs _ ->
    let _, body, _ = U.abs_formals t in
    type_names cfg cfg' body
  | Tm_arrow _ ->
    let bs, c = U.arrow_formals_comp t in
    signature_type_names cfg cfg' bs c
  | Tm_match {scrutinee; brs} ->
    (* Stuck.  The variables of a pattern are computed from the scrutinee. *)
    List.fold_left
      (fun s br ->
         let _, _, e = SS.open_branch br in
         Setlike.union s (type_names cfg cfg' e))
      (Free.names scrutinee)
      brs
  | _ ->
    let hd, args = U.head_and_args_full t in
    app_type_names cfg cfg' hd args

(* The same for [hd args], going by [arg_uses hd]. *)
and app_type_names (cfg cfg':Cfg.cfg) (hd:term) (args:S.args) : ML (FlatSet.t bv) =
  match (U.un_uinst (SS.compress hd)).n with
  | Tm_fvar fv ->
    let rec aux (us:list arg_use) (args:S.args) : ML (FlatSet.t bv) =
      match us, args with
      | _, [] -> Setlike.empty ()
      | Use_type :: us, (a, _) :: args ->
        Setlike.union (type_names cfg cfg' a) (aux us args)
      | Use_in_type :: us, (a, _) :: args ->
        Setlike.union (Free.names a) (aux us args)
      | _ :: us, _ :: args -> aux us args
      | [], (a, _) :: args ->
        Setlike.union (Free.names a) (aux [] args) in
    aux (arg_uses cfg fv) args
  | _ ->
    (* It may depend on anything in it. *)
    Free.names (S.mk_Tm_app hd args hd.pos)

and signature_type_names (cfg cfg':Cfg.cfg) (bs:binders) (c:comp) : ML (FlatSet.t bv) =
  List.fold_left
    (fun s (b:binder) -> Setlike.union s (value_type_names cfg cfg' b.binder_bv.sort))
    (value_type_names cfg cfg' (U.comp_result c))
    bs

(* The names that the representations of the types of the values computed by [t]
   depend on.  Only those in [params], or bound in [t], are of interest: a term
   mentioning none of [params] is skipped, which is what keeps this from
   exploring every function that [t] calls. *)
and body_type_names (cfg cfg':Cfg.cfg) (params:FlatSet.t bv) (t:term) : ML (FlatSet.t bv) =
  let none () : ML (FlatSet.t bv) = Setlike.empty () in
  let collect (#a:Type) (f:a -> ML (FlatSet.t bv)) (l:list a) : ML (FlatSet.t bv) =
    List.fold_left (fun s x -> Setlike.union s (f x)) (none ()) l in
  let mentions (params names:FlatSet.t bv) : ML bool =
    not (Setlike.is_empty (Setlike.inter params names)) in
  let rec go (params:FlatSet.t bv) (t:term) : ML (FlatSet.t bv) =
    if not (mentions params (Free.names t)) then none () else
    (* The variables [xs] are computed from [def], so whatever depends on them
       depends on the names in it. *)
    let binding (xs:list bv) (def:term) (k:FlatSet.t bv -> ML (FlatSet.t bv))
      : ML (FlatSet.t bv) =
      let names = Free.names def in
      let s = k (if mentions params names then Setlike.addn xs params else params) in
      if List.existsb (fun x -> Setlike.mem x s) xs
      then Setlike.union s names
      else s in
    match (SS.compress t).n with
    | Tm_abs _ ->
      let bs, body, _ = U.abs_formals_maybe_unascribe_body false t in
      Setlike.union
        (collect (fun (b:binder) -> value_type_names cfg cfg' b.binder_bv.sort) bs)
        (go params body)
    | Tm_let {lbs=(false, [lb]); body} ->
      let x, body = SS.open_term_bv (Inl?.v lb.lbname) body in
      let s = binding [x] lb.lbdef (fun params -> go params body) in
      if Env.non_informative cfg'.tcenv (norm cfg' [] [] lb.lbtyp)
      then s
      else Setlike.union s
             (Setlike.union (type_names cfg cfg' lb.lbtyp) (go params lb.lbdef))
    | Tm_let {lbs=(_, lbs); body} ->
      let lbs, body = SS.open_let_rec lbs body in
      Setlike.union
        (go params body)
        (collect (fun (lb:letbinding) ->
           Setlike.union (value_type_names cfg cfg' lb.lbtyp) (go params lb.lbdef)) lbs)
    | Tm_match {scrutinee; brs} ->
      Setlike.union
        (go params scrutinee)
        (collect (fun br ->
           let p, w, e = SS.open_branch br in
           binding (S.pat_bvs p) scrutinee (fun params ->
             Setlike.union
               (go params e)
               (match w with
                | Some w -> go params w
                | None -> none ()))) brs)
    | Tm_ascribed {tm; asc=(asc, _, _)} ->
      let ty = match asc with
               | Inl t -> t
               | Inr c -> U.comp_result c in
      Setlike.union (go params tm) (value_type_names cfg cfg' ty)
    | Tm_meta {tm} -> go params tm
    | Tm_app _ ->
      let hd, args = U.head_and_args_full t in
      let hd_uses =
        match (U.un_uinst (SS.compress hd)).n with
        | Tm_fvar fv -> arg_uses cfg fv
        | Tm_name x ->
          let bs, c = U.arrow_formals_comp (norm cfg' [] [] x.sort) in
          binder_uses cfg' (is_arity (norm cfg' [] [] (U.comp_result c))) bs
            (signature_type_names cfg cfg' bs c)
        | _ -> [] in
      let rec aux (us:list arg_use) (args:S.args) : ML (FlatSet.t bv) =
        match us, args with
        | _, [] -> none ()
        | u :: us, (a, _) :: args ->
          let s = if not (mentions params (Free.names a)) then none () else
                  match u with
                  | Use_type -> type_names cfg cfg' a
                  | Use_in_type -> Free.names a
                  | Use_value -> go params a
                  | Use_none -> none () in
          Setlike.union s (aux us args)
        | [], (a, _) :: args ->
          Setlike.union (go params a) (aux [] args) in
      Setlike.union (go params hd) (aux hd_uses args)
    | _ -> none ()
  in
  go params t

(* Whether we are normalizing code that is about to be extracted. *)
and erasing_spec_args (cfg:cfg) : ML bool =
  cfg.steps.for_extraction || (Cfg.cfg_env cfg).erase_erasable_args

(* Replace the computationally irrelevant arguments of an application of [hd]
   before reducing it, whether or not [hd] unfolds. *)
and erase_spec_args' (cfg:cfg) (hd:term) (args:S.args) : ML S.args =
  if not (erasing_spec_args cfg) then args else
  match (U.un_uinst (SS.compress hd)).n with
  | Tm_fvar fv ->
    let rec aux (rs:list (option term)) (args:S.args) : ML S.args =
      match rs, args with
      | Some r :: rs, (_, aq) :: args -> (r, aq) :: aux rs args
      | None :: rs, a :: args -> a :: aux rs args
      | _ -> args in
    aux (spec_arg_replacements cfg fv) args
  | _ -> args

(* The replacement for the next argument of the stuck application [t], if it
   is in a computationally irrelevant position; see [spec_arg_replacements]. *)
and spec_arg_replacement (cfg:cfg) (t:term) : ML (option term) =
  let hd, args = U.head_and_args_full t in
  match (U.un_uinst (SS.compress hd)).n with
  | Tm_fvar fv ->
    let rs = spec_arg_replacements cfg fv in
    let n = List.length args in
    if n < List.length rs then List.nth rs n else None
  | _ -> None

and maybe_simplify cfg env stack tm : ML (term & bool) =
    let tm', renorm = maybe_simplify_aux cfg env stack tm in
    if cfg.debug.b380
    then Format.print4 "%sSimplified\n\t%s to\n\t%s\nrenorm = %s\n"
                   (if cfg.steps.simplify then "" else "NOT ")
                   (show tm) (show tm') (show renorm);
    tm', renorm

and norm_cb cfg : EMB.norm_cb = function
    | Inr x -> norm cfg [] [] x
    | Inl l ->
        //FStarC.Syntax.DsEnv.try_lookup_lid cfg.tcenv.dsenv l |> fst
        match
            FStarC.Syntax.DsEnv.try_lookup_lid cfg.tcenv.dsenv l
        with
        | Some t -> t
        | None -> S.fv_to_tm (S.lid_as_fv l None)


(*******************************************************************)
(* Simplification steps are not part of definitional equality      *)
(* simplifies True /\ t, t /\ True, t /\ False, False /\ t etc.    *)
(* The boolean indicates whether further normalization is required. *)
(*******************************************************************)
and maybe_simplify_aux (cfg:cfg) (env:env) (stack:stack) (tm:term) : ML (term & bool) =
    let tm, renorm = reduce_primops norm_cb cfg cfg env tm in
    if not <| cfg.steps.simplify then tm, renorm
    else
    let w t = {t with pos=tm.pos} in
    let simp_t t =
        // catch annotated subformulae too
        match (U.unmeta t).n with
        | Tm_fvar fv when S.fv_eq_lid fv PC.true_lid ->  Some true
        | Tm_fvar fv when S.fv_eq_lid fv PC.false_lid -> Some false
        | _ -> None
    in
    let is_const_match (phi : term) : ML (option bool) =
        match (SS.compress phi).n with
        (* Trying to be efficient, but just checking if they all agree *)
        (* Note, if we wanted to do this for any term instead of just True/False
         * we need to open the terms *)
        | Tm_match {brs=br::brs} ->
            let (_, _, e) = br in
            let r = begin match simp_t e with
            | None -> None
            | Some b -> if List.for_all (fun (_, _, e') -> simp_t e' = Some b) brs
                        then Some b
                        else None
            end
            in
            r
        | _ -> None
    in
    let rec clearly_inhabited (ty : typ) : ML bool =
        match (U.unmeta ty).n with
        | Tm_uinst (t, _) -> clearly_inhabited t
        | Tm_arrow {comp=c} -> clearly_inhabited (U.comp_result c)
        | Tm_fvar fv ->
            let l = S.lid_of_fv fv in
               (Ident.lid_equals l PC.int_lid)
            || (Ident.lid_equals l PC.bool_lid)
            || (Ident.lid_equals l PC.string_lid)
            || (Ident.lid_equals l PC.exn_lid)
        | _ -> false
    in
    let simplify arg = (simp_t (fst arg), arg) in
    match is_forall_const cfg tm with
    (* We need to recurse, and maybe reduce further! *)
    | Some tm' ->
        if cfg.debug.wpe then
            Format.print2 "WPE> %s ~> %s\n" (show tm) (show tm');
        maybe_simplify_aux cfg env stack (norm cfg env [] tm')
    (* Otherwise try to simplify this point *)
    | None ->
    match is_one_point cfg tm with
    | Some tm' -> maybe_simplify_aux cfg env stack (norm cfg env [] tm')
    | None ->
    match (SS.compress tm).n with
    | Tm_app _ ->
      (* The application node is now unary, so recover the head and the full
         argument list before dispatching on the logical connective. *)
      let hd, args = U.head_and_args_full tm in
      begin match (U.un_uinst hd).n with
      | Tm_fvar fv ->
        if S.fv_eq_lid fv PC.and_lid
        then match args |> List.map simplify with
             | [(Some true, _); (_, (arg, _))]
             | [(_, (arg, _)); (Some true, _)] -> arg, false
             | [(Some false, _); _]
             | [_; (Some false, _)] -> w U.t_false, false
             | _ -> tm, false
        else if S.fv_eq_lid fv PC.or_lid
        then match args |> List.map simplify with
             | [(Some true, _); _]
             | [_; (Some true, _)] -> w U.t_true, false
             | [(Some false, _); (_, (arg, _))]
             | [(_, (arg, _)); (Some false, _)] -> arg, false
             | _ -> tm, false
        else if S.fv_eq_lid fv PC.imp_lid
        then match args |> List.map simplify with
             | [_; (Some true, _)]
             | [(Some false, _); _] -> w U.t_true, false
             | [(Some true, _); (_, (arg, _))] -> arg, false
             | [(_, (p, _)); (_, (q, _))] ->
               if U.term_eq p q
               then w U.t_true, false
               else tm, false
             | _ -> tm, false
        else if S.fv_eq_lid fv PC.iff_lid
        then match args |> List.map simplify with
             | [(Some true, _)  ; (Some true, _)]
             | [(Some false, _) ; (Some false, _)] -> w U.t_true, false
             | [(Some true, _)  ; (Some false, _)]
             | [(Some false, _) ; (Some true, _)]  -> w U.t_false, false
             | [(_, (arg, _))   ; (Some true, _)]
             | [(Some true, _)  ; (_, (arg, _))]   -> arg, false
             | [(_, (arg, _))   ; (Some false, _)]
             | [(Some false, _) ; (_, (arg, _))]   -> U.mk_neg arg, false
             | [(_, (p, _)); (_, (q, _))] ->
               if U.term_eq p q
               then w U.t_true, false
               else tm, false
             | _ -> tm, false
        else if S.fv_eq_lid fv PC.not_lid
        then match args |> List.map simplify with
             | [(Some true, _)] ->  w U.t_false, false
             | [(Some false, _)] -> w U.t_true, false
             | _ -> tm, false
        else if S.fv_eq_lid fv PC.forall_lid
        then match args with
             (* Simplify ∀x. True to True *)
             | [(t, _)] ->
               begin match (SS.compress t).n with
                     | Tm_abs {body} ->
                       (match simp_t body with
                       | Some true -> w U.t_true, false
                       | _ -> tm, false)
                     | _ -> tm, false
               end
             (* Simplify ∀x. True to True, and ∀x. False to False, if the domain is not empty *)
             | [(ty, Q_Implicit); (t, _)] ->
               begin match (SS.compress t).n with
                     | Tm_abs {body} ->
                       (match simp_t body with
                       | Some true -> w U.t_true, false
                       | Some false when clearly_inhabited ty -> w U.t_false, false
                       | _ -> tm, false)
                     | _ -> tm, false
               end
             | _ -> tm, false
        else if S.fv_eq_lid fv PC.exists_lid
        then match args with
             (* Simplify ∃x. False to False *)
             | [(t, _)] ->
               begin match (SS.compress t).n with
                     | Tm_abs {body} ->
                       (match simp_t body with
                       | Some false -> w U.t_false, false
                       | _ -> tm, false)
                     | _ -> tm, false
               end
             (* Simplify ∃x. False to False and ∃x. True to True, if the domain is not empty *)
             | [(ty, Q_Implicit); (t, _)] ->
               begin match (SS.compress t).n with
                     | Tm_abs {body} ->
                       (match simp_t body with
                       | Some false -> w U.t_false, false
                       | Some true when clearly_inhabited ty -> w U.t_true, false
                       | _ -> tm, false)
                     | _ -> tm, false
               end
             | _ -> tm, false
        else if S.fv_eq_lid fv PC.nonempty_lid
        then match args with
             (* [nonempty t] holds when [t] is clearly inhabited. This reuses,
                unchanged, the same criterion as the quantifier simplifications
                above; anything it does not cover needs an explicit
                [nonempty_intro] witness. *)
             | [(ty, _)] when clearly_inhabited ty -> w U.t_true, false
             | _ -> tm, false
        else if S.fv_eq_lid fv PC.b2t_lid
        then match args with
             | [{n=Tm_constant (Const_bool true)}, _] -> w U.t_true, false
             | [{n=Tm_constant (Const_bool false)}, _] -> w U.t_false, false
             | _ -> tm, false //its arg is a bool, can't unsquash
        else if S.fv_eq_lid fv PC.haseq_lid
        then begin
          (*
           * AR: We try to mimic the hasEq related axioms in Prims
           *       and the axiom related to refinements
           *     For other types, such as lists, whose hasEq is derived by the typechecker,
           *       we leave them as is
           *)
          let t_has_eq_for_sure (t:S.term) : ML bool =
            //Axioms from prims
            let haseq_lids = [PC.int_lid; PC.bool_lid; PC.unit_lid; PC.string_lid] in
            match (SS.compress t).n with
            | Tm_fvar fv when haseq_lids |> List.existsb (fun l -> S.fv_eq_lid fv l) -> true
            | _ -> false
          in
          if List.length args = 1 then
            let t = args |> List.hd |> fst in
            if t |> t_has_eq_for_sure then w U.t_true, false
            else
              match (SS.compress t).n with
              | Tm_refine _ ->
                let t = U.unrefine t in
                if t |> t_has_eq_for_sure then w U.t_true, false
                else
                  //get the hasEq term itself
                  let haseq_tm =
                    match (SS.compress tm).n with
                    | Tm_app {hd} -> hd
                    | _ -> failwith "Impossible! We have already checked that this is a Tm_app"
                  in
                  //and apply it to the unrefined type
                  mk_app (haseq_tm) [t |> as_arg], false
              | _ -> tm, false
          else tm, false
        end
        else
          reduce_equality norm_cb cfg env tm
      | _ -> tm, false
      end
    | Tm_refine {b=bv; phi=t} ->
        begin match simp_t t with
        | Some true -> bv.sort, false
        | Some false -> tm, false
        | None -> tm, false
        end
    | Tm_match _ ->
        begin match is_const_match tm with
        | Some true -> w U.t_true, false
        | Some false -> w U.t_false, false
        | None -> tm, false
        end
    | _ -> tm, false


and rebuild (cfg:cfg) (env:env) (stack:stack) (t:term) : ML term =
  (* Pre-condition: t is in either weak or strong normal form w.r.t env, depending on *)
  (* whether cfg.steps constains WHNF In either case, it has no free de Bruijn *)
  (* indices *)
  log cfg (fun () ->
    Format.print4 ">>> %s\nRebuild %s with %s env elements and top of the stack %s\n"
                                        (tag_of t)
                                        (show t)
                                        (show (List.length env))
                                        (show (fst <| firstn 4 stack));
    if !dbg_NormRebuild
    then match FStarC.Syntax.Util.unbound_variables t with
         | [] -> ()
         | bvs ->
           Format.print3 "!!! Rebuild (%s) %s, free vars=%s\n"
                               (tag_of t)
                               (show t)
                               (show bvs);
           failwith "DIE!");

  (* If weak-head evaluation of a projector scrutinee has exposed a
     constructor, its arguments are still closures on the stack.  Select the
     requested closure here, before [do_rebuild] turns those arguments into
     closed terms and loses their environments and memo cells.  [MemoLazy]
    frames introduced while exposing the projectee are filled with an open
    constructor over the same argument closures, retaining call-by-need
    sharing for subsequent projections. *)
  let rec resume_projector (rev_cargs:list (closure & aqual & Range.t))
                           (projectee_memos:list (closure_memo & list (closure & aqual & Range.t)))
                           (st:list stack_elt) : ML (option term) =
    match st with
    | Arg (c, aq, r) :: st ->
      resume_projector ((c, aq, r)::rev_cargs) projectee_memos st
    | MemoLazy memo :: st ->
      (* Once constructor arguments have appeared, these are thunks whose
         evaluation exposed the projectee (rather than just its head).

         The value of such a thunk is [t] applied to the arguments sitting
         *above* it on the stack --- i.e. exactly those collected so far ---
         and not necessarily to every argument of the constructor
         application: a thunk may have evaluated to a *partial* application,
         with further arguments supplied below it on the stack.  Record the
         prefix alongside the cell, so each memo is filled with its own
         value.  (Filling them all with the saturated application is how
         [let p = Mkr 1 in Mkr?._1 (p b) + Mkr?._1 (p 99)] reduced to
         [b + b].) *)
      let projectee_memos =
        if Nil? rev_cargs then projectee_memos
        else (memo, List.rev rev_cargs) :: projectee_memos
      in
      resume_projector rev_cargs projectee_memos st
    | Projector (cfg0, projectee_env, _, args, n_indexed,
                 d, is_disc, idx, r) :: st ->
      (match (U.un_uinst t).n with
       | Tm_fvar c when Env.is_datacon cfg0.tcenv c.fv_name ->
         let same = Ident.lid_equals c.fv_name d in
         let cargs = List.rev rev_cargs in
         let result : option (either term closure) =
           if is_disc
           then Some (Inl (if same then U.exp_true_bool else U.exp_false_bool))
           else if not same
           then None
           else match idx with
                | Some i when List.length cargs > i ->
                  Some (Inr (let c, _, _ = List.nth cargs i in c))
                | _ -> None
         in
         (match result with
          | None -> None
          | Some result ->
            (* Keep call-by-need sharing for other projections of the same
               projectee.  Closing the constructor here would again erase the
               argument closures; instead cache an open constructor whose
               de Bruijn arguments point into an environment containing those
               very closures.

               The de Bruijn argument terms depend only on the position, so
               they are built once and shared: a prefix of this list is
               exactly the list a shorter application would have built.  The
               *environments* must not be shared across lengths, though --
               [env_subst] caches the substitution for a whole environment on
               the memo cell of its head entry, so a 2-element and a
               3-element environment sharing a head entry would read each
               other's substitution.  Hence fresh entries per prefix. *)
            let all_memo_args =
              cargs |> List.mapi (fun i (_, aq, r) ->
                let x = S.new_bv (Some r) S.tun in
                (S.bv_to_tm ({x with index=i}), aq))
            in
            let memo_value (prefix : list (closure & aqual & Range.t)) =
              let memo_env =
                prefix |> List.map (fun (c, _, _) -> (None, c, fresh_memo ()))
              in
              let memo_args, _ = BU.first_N (List.length prefix) all_memo_args in
              (memo_env, U.mk_app t memo_args)
            in
            projectee_memos |> List.iter (fun (memo, prefix) ->
              set_memo cfg memo (memo_value prefix));
            let _, rest = BU.first_N (n_indexed + 1) args in
            let stack = push_args cfg0 r projectee_env rest st in
            let resume_closure = function
              | Univ _
              | Dummy -> failwith "Impossible: projector selected a non-term closure"
              | Clos (env, tm, memo, fix) ->
                if not fix || cfg0.steps.zeta || cfg0.steps.zeta_full
                then match read_memo cfg0 memo with
                     | Some (env, tm) -> norm cfg0 env stack tm
                     | None -> norm cfg0 env (MemoLazy memo :: stack) tm
                else norm cfg0 env stack tm
            in
            Some (match result with
                  | Inl tm -> norm cfg0 empty_env stack tm
                  | Inr c -> resume_closure c))
       | _ -> None)
    | _ -> None
  in
  match resume_projector [] [] stack with
  | Some t -> t
  | None ->
  let f_opt =
    //AR: it is crucial to check that (on_domain a #b) is actually applied, else it would be unsound to reduce it to f
    match stack with
    | Arg _::_ -> is_fext_on_domain t
    | _ -> None
  in
  match f_opt with
  | Some f -> norm cfg env stack f
  | None ->
    let t, renorm = maybe_simplify cfg env stack t in
    if renorm
    then norm cfg env stack t
    else
      (* Check for strict applications. *)
      match U.hua t with
      | None -> do_rebuild cfg env stack t
      | Some hua ->
        let h, _, args = hua in
        (* The application may have been assembled here rather than descended
           into by [norm] --- e.g. the head only became a projector after being
           delta-unfolded --- so the rule of [disc_proj_head] is repeated here.
           This term is already normalized, hence [do_rebuild] below; only an
           over-applied projector needs to keep normalizing. *)
        let projector = if cfg.steps.iota && Cons? args then disc_proj_fv cfg h else None in
        match (match projector with
               | Some (d, is_disc, n_indexed, idx) when List.length args > n_indexed ->
                 (match reduce_disc_proj cfg d is_disc idx (fst (List.nth args n_indexed)) with
                  | None -> None
                  | Some field ->
                    let _, rest = BU.first_N (n_indexed + 1) args in
                    Some (field, rest))
               | _ -> None) with
        | Some (field, rest) ->
          log cfg (fun () -> Format.print2 "Reduced projector/discriminator %s to %s\n"
                                           (show t) (show field));
          (* A projector can be over-applied both within this term and on the
             stack (e.g. [CM?.mult r x y], whose two extra arguments are still
             pending). Either way the selected field ends up applied, so hand it
             back to [norm] to reduce the redex that just appeared. *)
          let stack_has_arg = match stack with Arg _ :: _ -> true | _ -> false in
          if Nil? rest && not stack_has_arg
          then do_rebuild cfg env stack field
          else norm cfg env stack (U.mk_app field rest)
        | None ->
        match check_strict cfg hua with
        | Some force -> (
          let h, u, a = hua in
          log cfg (fun () -> Format.print1 "Strict application detected, trying to unfold the head: %s\n" (show t));
          let fv = S.lid_of_fv h in
          (* First check if the head actually has a visible definition. *)
          let qninfo = Env.lookup_qname cfg.tcenv fv in
          let defn = Env.lookup_definition_qninfo cfg.delta_level h.fv_name qninfo in
          if None? defn then
            (* No definition, just continue *)
            do_rebuild cfg env stack t
          else
            (* Here, go through should_unfold to see if we *should* unfold this definition,
              unless check_strict returned force=true (e.g. due to ReduceProjections) *)
            (* strict_on_arguments makes recursive definition unfold even without zeta *)
            let cfg_zeta = { cfg with steps = { cfg.steps with zeta = true } } in
            if force || Should_unfold_yes? (should_unfold true cfg_zeta (fun _ -> false) h qninfo) then
              (* Just call do_unfold_fv, which keeps normalizing as needed.
              We do need a proper stack, though. *)
              let stack = List.fold_right (fun (arg : S.arg) acc ->
                let memo = fresh_cfg_memo () in
                Arg (Clos(env, fst arg, memo, false), snd arg, pos (fst arg))::acc)
                a stack
              in
              let stack = if Cons? u then UnivArgs(u, t.pos)::stack else stack in
              let t0 = S.fv_to_tm h in
              log cfg (fun () -> Format.print2 "Continuing with t=%s, stack=%s\n" (show t0) (show stack));
              do_unfold_fv cfg stack t0 qninfo h
            else
              do_rebuild cfg env stack t
      )
      | None ->
        do_rebuild cfg env stack t

and do_rebuild (cfg:cfg) (env:env) (stack:stack) (t:term) : ML term =
      match stack with
      | [] -> t

      | Meta(_, m, r)::stack ->
        let t =
          //
          //AR/NS: 04/22/2022: The code below collapses the towers of
          //                   meta monadic nodes, keeping the outermost effect
          //                   We did this optimization during a debugging session
          //
          match m with
          | Meta_monadic _ ->
            (match (SS.compress t).n with
             | Tm_meta {tm=t'; meta=Meta_monadic _} ->
               mk (Tm_meta {tm=t'; meta=m}) r
             | _ -> mk (Tm_meta {tm=t; meta=m}) r)
          | _ -> mk (Tm_meta {tm=t; meta=m}) r in
        rebuild cfg env stack t

      | MemoLazy r::stack ->
        set_memo cfg r (env, t);
        log cfg  (fun () -> Format.print1 "\tSet memo %s\n" (show t));
        rebuild cfg env stack t

      | Projector (cfg0, projectee_env, head, args, n_indexed,
                   d, is_disc, idx, r) :: stack ->
        (match reduce_disc_proj cfg0 d is_disc idx t with
         | Some field ->
           let _, rest = BU.first_N (n_indexed + 1) args in
           let stack = push_args cfg0 r projectee_env rest stack in
           norm cfg0 empty_env stack field
         | None ->
           (* Stuck: retain the WHNF already computed for the projectee, just
              as the pre-continuation implementation did, so nested stuck
              projectors remain linear. *)
           let aq = snd (List.nth args n_indexed) in
           let args =
             args |> List.mapi (fun i a ->
               if i = n_indexed then ((t, aq), empty_env)
               else (a, projectee_env))
           in
           let stack = push_args_env cfg0 r args stack in
           norm cfg0 projectee_env stack head)

      | Let(env', bs, lb, r)::stack ->
        let body = SS.close bs t in
        let t = S.mk (Tm_let {lbs=(false, [lb]); body}) r in
        rebuild cfg env' stack t

      | Abs (env', bs, env'', lopt, r)::stack ->
        let bs = norm_binders cfg env' bs in
        let lopt = Option.map (norm_residual_comp cfg env'') lopt in
        rebuild cfg env stack ({abs bs t lopt with pos=r})

      | Arg (Univ _,  _, _)::_
      | Arg (Dummy,  _, _)::_ -> failwith "Impossible"

      | UnivArgs(us, r)::stack ->
        let t = mk_Tm_uinst t us in
        rebuild cfg env stack t

      | Arg (Clos(env_arg, tm, _, _), aq, r) :: stack
            when U.is_fstar_tactics_by_tactic (head_of t) ->
        let t = S.extend_app t (closure_as_term cfg env_arg tm, aq) r in
        rebuild cfg env stack t

      | Arg (Clos(env_arg, tm, m, _), aq, r) :: stack ->
        log cfg (fun () -> Format.print1 "Rebuilding with arg %s\n" (show tm));

        (* If we are doing hnf (and the head is not a primop), then there is
        no need to normalize the argument. *)
        if cfg.steps.hnf && not (is_partial_primop_app cfg t) then (
           let arg = closure_as_term cfg env_arg tm in
           let t = extend_app t (arg, aq) r in
           rebuild cfg env_arg stack t
        ) else (
          (* Issue #4828: do not normalize an argument extraction will erase. *)
          match (if erasing_spec_args cfg then spec_arg_replacement cfg t else None) with
          | Some a ->
            let t = S.extend_app t (a, aq) r in
            rebuild cfg env stack t
          | None ->
          (* If the argument was already normalized+memoized, reuse it. *)
          match read_memo cfg m with
          | Some (_, a) ->
            let t = S.extend_app t (a, aq) r in
            rebuild cfg env_arg stack t

          | None when not cfg.steps.iota ->
            (* If we are not doing iota, do not memoize the partial solution.
            I do not understand exactly why this is needed, but I'm retaining
            the logic. Removing this branch in fact leads to a failure, when
            trying to typecheck the following:

            private let fa_intro_lem (#a:Type) (#p:a -> Type) (f:(x:a -> squash (p x))) : Lemma (forall (x:a). p x) =
              Classical.lemma_forall_intro_gtot
                ((fun x -> IndefiniteDescription.elim_squash (f x)) <: (x:a -> GTot (p x)))

            because the ascription gets dropped. I don't see why iota would matter,
            perhaps it's a flag that happens to be there. *)
            let stack = App(env, t, aq, r)::stack in
            norm cfg env_arg stack tm

          | None ->
            (* Otherwise normalize the argument and memoize it. *)
            let stack = MemoLazy m::App(env, t, aq, r)::stack in
            norm cfg env_arg stack tm
        )

      | App(env, head, aq, r)::stack' when should_reify cfg stack ->
        let t0 = t in
        let fallback msg () =
           log cfg (fun () -> Format.print2 "Not reifying%s: %s\n" msg (show t));
           let t = S.extend_app head (t, aq) r in
           rebuild cfg env stack' t
        in
        //
        //AR: no non-extraction reification for layered effects,
        //      unless TAC
        //
        let is_non_tac_layered_effect m = false in

        begin match (SS.compress t).n with
        | Tm_meta {meta=Meta_monadic (m, _)}
          when is_non_tac_layered_effect m &&
               not cfg.steps.for_extraction ->
          fallback (Format.fmt1
                      "Meta_monadic for a non-TAC layered effect %s in non-extraction mode"
                      (Ident.string_of_lid m)) ()

        | Tm_meta {meta=Meta_monadic (m, _)}
          when is_non_tac_layered_effect m &&
               cfg.steps.for_extraction    &&
               S.Extract_none? (get_extraction_mode cfg.tcenv m) ->
          //
          // If the effect is an indexed effect, that is non-extractable
          //
          let S.Extract_none msg = get_extraction_mode cfg.tcenv m in
          raise_error t Errors.Fatal_UnexpectedEffect
                       (Format.fmt2 "Normalizer cannot reify effect %s for extraction since %s"
                          (Ident.string_of_lid m) msg)

        | Tm_meta {meta=Meta_monadic (m, _)}
          when is_non_tac_layered_effect m &&
               cfg.steps.for_extraction    &&
               get_extraction_mode cfg.tcenv m = S.Extract_primitive ->

          // If primitive extraction, don't reify
          fallback (Format.fmt1
                      "Meta_monadic for a non-TAC layered effect %s which is Extract_primtiive"
                      (Ident.string_of_lid m)) ()

        | Tm_meta {meta=Meta_monadic_lift (msrc, mtgt, _)}
          when (is_non_tac_layered_effect msrc ||
                is_non_tac_layered_effect mtgt) &&
               not cfg.steps.for_extraction ->
          fallback (Format.fmt2
                    "Meta_monadic_lift for a non-TAC layered effect %s ~> %s in non extraction mode"
                    (Ident.string_of_lid msrc) (Ident.string_of_lid mtgt)) ()

        | Tm_meta {meta=Meta_monadic_lift (msrc, mtgt, _)}
          when cfg.steps.for_extraction &&
               ((is_non_tac_layered_effect msrc &&
                 S.Extract_none? (get_extraction_mode cfg.tcenv msrc)) ||
                (is_non_tac_layered_effect mtgt &&
                 S.Extract_none? (get_extraction_mode cfg.tcenv mtgt))) ->

          raise_error t Errors.Fatal_UnexpectedEffect
                       (Format.fmt2 "Normalizer cannot reify %s ~> %s for extraction"
                          (Ident.string_of_lid msrc)
                          (Ident.string_of_lid mtgt))

        | Tm_meta {tm=t; meta=Meta_monadic (m, ty)} ->
           do_reify_monadic (fallback " (1)") cfg env stack t m ty

        | Tm_meta {tm=t; meta=Meta_monadic_lift (msrc, mtgt, ty)} ->
           let lifted = reify_lift cfg t msrc mtgt (closure_as_term cfg env ty) in
           log cfg (fun () -> Format.print1 "Reified lift to (1): %s\n" (show lifted));
           norm cfg env (List.tl stack) lifted

        (* reify (reflect e) cancellation: reflect applied to exactly one
           argument is a single (unary) application node. *)
        | Tm_app {hd={n = Tm_constant (FC.Const_reflect _)}; arg=(e, _)} ->
           // reify (reflect e) ~> e
           // Although shouldn't `e` ALWAYS be marked with a Meta_monadic?
           norm cfg env stack' e

        | Tm_app _ when cfg.steps.primops ->
          let hd, args = U.head_and_args_full_unmeta t in
          (match (U.un_uinst hd).n with
           | Tm_fvar fv ->
               begin
               match find_prim_step cfg fv with
               | Some ({auto_reflect=Some n})
                 when List.length args = n ->
                 norm cfg env stack' t
               | _ -> fallback " (3)" ()
               end
           | _ -> fallback " (4)" ())

        | _ ->
            fallback " (2)" ()
        end

      | App(env, head, aq, r)::stack ->
        let t = S.extend_app head (t,aq) r in
        rebuild cfg env stack t

      | CBVApp(env', head, aq, r)::stack ->
        norm cfg env' (Arg (Clos (env, t, fresh_cfg_memo (), false), aq, t.pos) :: stack) head

      | Match(env', asc_opt, branches, lopt, cfg, r) :: stack ->
        let lopt = Option.map (norm_residual_comp cfg env') lopt in
        log cfg  (fun () -> Format.print1 "Rebuilding with match, scrutinee is %s ...\n" (show t));
        //the scrutinee is always guaranteed to be a pure or ghost term
        //see tc.fs, the case of Tm_match and the comment related to issue #594
        let scrutinee_env = env in
        let env = env' in
        let scrutinee = t in
        let norm_and_rebuild_match () =
          log cfg (fun () ->
              Format.print2 "match is irreducible: scrutinee=%s\nbranches=%s\n"
                    (show scrutinee)
                    (branches |> List.map (fun (p, _, _) -> show p) |> String.concat "\n\t"));
          // If either Weak or HNF, then don't descend into branch
          let whnf = cfg.steps.weak || cfg.steps.hnf in
          let cfg_exclude_zeta =
            if cfg.steps.zeta_full
            then cfg
            else
             let new_delta =
               cfg.delta_level |> List.filter (function
                 | Env.InliningDelta
                 | Env.Eager_unfolding_only -> true
                 | _ -> false)
             in
             let steps = {
                    cfg.steps with
                    zeta = false;
                    unfold_until = None;
                    unfold_only = None;
                    unfold_attr = None;
                    unfold_qual = None;
                    unfold_namespace = None;
                    dont_unfold_attr = None;
             }
             in
            ({cfg with delta_level=new_delta; steps=steps; strong=true})
          in
          let norm_or_whnf env t =
            if whnf
            then closure_as_term cfg_exclude_zeta env t
            else norm cfg_exclude_zeta env [] t
          in
          let rec norm_pat (env: list (option binder & closure & memo subst_t)) p : ML (pat & list (option binder & closure & memo subst_t)) = match p.v with
            | Pat_constant _ -> p, env
            | Pat_cons(fv, us_opt, pats) ->
              let us_opt =
                if cfg.steps.erase_universes
                then None
                else (
                  match us_opt with
                  | None -> None
                  | Some us ->
                    Some (List.map (norm_universe cfg env) us)
                )
              in
              let pats, env = pats |> List.fold_left (fun (pats, env) (p, b) ->
                    let p, env = norm_pat env p in
                    (p,b)::pats, env) ([], env) in
              {p with v=Pat_cons(fv, us_opt, List.rev pats)}, env
            | Pat_var x ->
              let x = {x with sort=norm_or_whnf env x.sort} in
              {p with v=Pat_var x}, dummy () ::env
            | Pat_dot_term eopt ->
              let eopt = Option.map (norm_or_whnf env) eopt in
              {p with v=Pat_dot_term eopt}, env
          in
          let norm_branches () =
            match env with
            | [] when whnf -> branches //nothing to close over
            | _ -> branches |> List.map (fun branch ->
              let p, wopt, e = SS.open_branch branch in
              //It's important to normalize all the sorts within the pat!
              let p, env = norm_pat env p in
              let wopt = match wopt with
                | None -> None
                | Some w -> Some (norm_or_whnf env w) in
              let e = norm_or_whnf env e in
              U.branch (p, wopt, e))
          in
          let maybe_commute_matches () =
            let can_commute =
                match branches with
                | ({v=Pat_cons(fv, _, _)}, _, _)::_ ->
                  Env.fv_has_attr cfg.tcenv fv FStarC.Parser.Const.commute_nested_matches_lid
                | _ -> false in
            match (U.unascribe scrutinee).n with
            | Tm_match {scrutinee=sc0;
                        ret_opt=asc_opt0;
                        brs=branches0;
                        rc_opt=lopt0} when can_commute ->
              (* We have a blocked match, because of something like

                  (match (match sc0 with P1 -> e1 | ... | Pn -> en) with
                   | Q1 -> f1 ... | Qm -> fm)

                  We'll reduce it as if it was instead

                  (match sc0 with
                    | P1 -> (match e1 with | Q1 -> f1 ... | Qm -> fm)
                    ...
                    | Pn -> (match en with | Q1 -> f1 ... | Qm -> fm))

                  if the Qi are constructors from an inductive marked with the
                  commute_nested_matches attribute
             *)
             let reduce_branch (b:S.branch) =
               //reduce the inner branch `b` while setting the continuation
               //stack to be the outer match
               let stack = [Match(env', asc_opt, branches, lopt, cfg, r)] in
               let p, wopt, e = SS.open_branch b in
               //It's important to normalize all the sorts within the pat!
               let p, branch_env = norm_pat scrutinee_env p in
               let wopt = match wopt with
                | None -> None
                | Some w -> Some (norm_or_whnf branch_env w) in
               let e = norm cfg branch_env stack e in
               U.branch (p, wopt, e)
             in
             let branches0 = List.map reduce_branch branches0 in
             rebuild cfg env stack (mk (Tm_match {scrutinee=sc0;
                                                  ret_opt=asc_opt0;
                                                  brs=branches0;
                                                  rc_opt=lopt0}) r)
            | _ ->
              let scrutinee =
                if cfg.steps.iota
                && (not cfg.steps.weak)
                && (not cfg.steps.compress_uvars)
                && cfg.steps.weakly_reduce_scrutinee
                && maybe_weakly_reduced scrutinee
                then norm ({cfg with steps={cfg.steps with weakly_reduce_scrutinee=false}})
                          scrutinee_env
                          []
                          scrutinee //scrutinee was only reduced to wnf; reduce it fully
                else scrutinee
              in
              let asc_opt = norm_match_returns cfg env asc_opt in
              let branches = norm_branches() in
              rebuild cfg env stack (mk (Tm_match {scrutinee;
                                                   ret_opt=asc_opt;
                                                   brs=branches;
                                                   rc_opt=lopt}) r)
          in
          maybe_commute_matches()
        in

        let rec is_cons head : ML bool = match (SS.compress head).n with
          | Tm_uinst(h, _) -> is_cons h
          (* Not values: a stuck application may still reduce to anything. *)
          | Tm_constant (FC.Const_reify _)
          | Tm_constant (FC.Const_reflect _)
          | Tm_constant FC.Const_range_of
          | Tm_constant FC.Const_set_range_of -> false
          | Tm_constant _
          | Tm_fvar( {fv_qual=Some Data_ctor} )
          | Tm_fvar( {fv_qual=Some (Record_ctor _)} ) -> true
          | _ -> false
        in

        let guard_when_clause wopt b rest =
          match wopt with
          | None -> b
          | Some w ->
            let then_branch = b in
            let else_branch = mk (Tm_match {scrutinee;
                                            ret_opt=asc_opt;
                                            brs=rest;
                                            rc_opt=lopt}) r in
            U.if_then_else w then_branch else_branch
        in


        let rec matches_pat (scrutinee_orig:term) (p:pat)
          : ML (either (list (bv & term)) bool)
            (* Inl ts: p matches t and ts are bindings for the branch *)
            (* Inr false: p definitely does not match t *)
            (* Inr true: p may match t, but p is an open term and we cannot decide for sure *)
          = let scrutinee = U.unmeta scrutinee_orig in
            let scrutinee = U.unlazy scrutinee in
            let head, args = U.head_and_args_full scrutinee in
            match p.v with
            | Pat_var bv -> Inl [(bv, scrutinee_orig)]
            | Pat_dot_term _ -> Inl []
            | Pat_constant s -> begin
              match scrutinee.n with
                | Tm_constant s'
                  when FStarC.Const.eq_const s s' ->
                  Inl []
                | _ -> Inr (not (is_cons head)) //if it's not a constant, it may match
              end
            | Pat_cons(fv, _, arg_pats) -> begin
              match (U.un_uinst head).n with
                | Tm_fvar fv' when fv_eq fv fv' ->
                  matches_args [] args arg_pats
                | _ -> Inr (not (is_cons head)) //if it's not a constant, it may match
              end

        and matches_args out (a:args) (p:list (pat & bool)) : ML (either (list (bv & term)) bool) = match a, p with
          | [], [] -> Inl out
          | (t, _)::rest_a, (p, _)::rest_p ->
              begin match matches_pat t p with
                  | Inl s -> matches_args (out@s) rest_a rest_p
                  | m -> m
              end
          | _ -> Inr false
        in

        let rec matches scrutinee p : ML term = match p with
          | [] -> norm_and_rebuild_match ()
          | (p, wopt, b)::rest ->
              match matches_pat scrutinee p with
              | Inr false -> //definite mismatch; safe to consider the remaining patterns
                matches scrutinee rest

              | Inr true -> //may match this pattern but t is an open term; block reduction
                norm_and_rebuild_match ()

              | Inl s -> //definite match
                log cfg (fun () -> Format.print2 "Matches pattern %s with subst = %s\n"
                              (show p)
                              (List.map (fun (_, t) -> show t) s |> String.concat "; "));
                //the elements of s are sub-terms of t
                //the have no free de Bruijn indices; so their env=[]; see pre-condition at the top of rebuild
                let env0 = env in


                // The scrutinee is (at least) in weak normal
                // form. This means, it can be of the form (C v1
                // ... (fun x -> e) ... vn)

                //ie., it may have some sub-terms that are lambdas
                //with unreduced bodies

                //but, since the memo references are expected to hold
                //weakly normal terms, it is safe to set them to the
                //sub-terms of the scrutinee

                //otherwise, we will keep reducing them over and over
                //again. See, e.g., Issue #2757

                //Except, if the normalizer is running in HEAD normal form mode, 
                //then the sub-terms of the scrutinee might not be reduced yet.
                //In that case, do not set the memo reference

                //Note the subterms are only *weakly* normal, so we register
                //them in the weak slot under the same cfg that was used to
                //weakly reduce the scrutinee. Otherwise the weak reductions of
                //the enclosing matches would keep recomputing them, making,
                //e.g., normalizing List.length quadratic (issue #4394).
                let env = List.fold_left
                      (fun env (bv, t) ->
                        let m = fresh_cfg_memo () in
                        if not cfg.steps.hnf then begin
                          m.weak_memo := Some (weak_cfg cfg, ([], t));
                          if not cfg.steps.weak then
                            m.strong_memo := Some (cfg, ([], t))
                        end;
                        (Some (S.mk_binder bv),
                         Clos([], t, m, false),
                         fresh_memo ()) :: env)
                      env s in
                match wopt with
                | Some w when Cons? s ->
                  //[guard_when_clause] would build [if w then b else (match scrutinee with rest)]
                  //and normalize the whole thing in [env]. But [rest] is closed with respect to
                  //[env0]: its branch bodies have no de Bruijn slots for the variables that this
                  //pattern just bound. Normalizing them in [env] shifts every index by |s|.
                  //So, when the pattern does bind something, decide the guard here instead, and
                  //fall back to blocking the reduction if we cannot.
                  let w = norm cfg env [] w in
                  (match (U.unmeta w).n with
                   | Tm_constant (FC.Const_bool true) -> norm cfg env stack b
                   | Tm_constant (FC.Const_bool false) -> matches scrutinee rest //note: [env0]
                   | _ -> norm_and_rebuild_match ())
                | _ ->
                  norm cfg env stack (guard_when_clause wopt b rest)
        in

        if cfg.steps.iota
        then matches scrutinee branches
        else norm_and_rebuild_match ()

and norm_match_returns cfg env ret_opt : ML (option (binder & ascription)) =
  match ret_opt with
  | None -> None
  | Some (b, asc) ->
    let b = norm_binder cfg env b in
    let subst, asc = SS.open_ascription [b] asc in
    let asc = norm_ascription cfg (dummy()::env) asc in
    Some (b, SS.close_ascription subst asc)

and norm_ascription cfg env asc : ML ascription =
  let (tc, tacopt, use_eq) = asc in
  (match tc with
   | Inl t -> Inl (norm cfg env [] t)
   | Inr c -> Inr (norm_comp cfg env c)),
  Option.map (norm cfg env []) tacopt,
  use_eq

and norm_residual_comp cfg env (rc:residual_comp) : ML residual_comp =
  {rc with residual_typ = Option.map (closure_as_term cfg env) rc.residual_typ}

let reflection_env_hook = mk_ref None

let normalize_with_prim_step_set ps s e (t:term) =
  Stats.record "norm_term" fun () ->
  let is_nbe = is_nbe_request s in
  let maybe_nbe = if is_nbe then " (NBE)" else "" in
  Errors.with_ctx ("While normalizing a term" ^ maybe_nbe) (fun () ->
    Profiling.profile (fun () ->
      let c = config_with_prim_step_set ps s e in
      reflection_env_hook := Some e;
      plugin_unfold_warn_ctr := 1;
      log_top c (fun () -> Format.print2 "\nStarting normalizer%s for (%s) {\n" maybe_nbe (show t));
      log_top c (fun () -> Format.print1 ">>> cfg = %s\n" (show c));
      def_check_scoped t.pos "normalize_with_primitive_steps call" e t;
      let (r, ms) =
        Timing.record_ms (fun () ->
          if is_nbe
          then nbe_eval c s t
          else norm c [] [] t
        )
      in
      log_top c (fun () -> Format.print3 "}\nNormalization%s result = (%s) in %s ms\n" maybe_nbe (show r) (show ms));
      r
    )
    (Some (Ident.string_of_lid (Env.current_module e)))
    "FStarC.TypeChecker.Normalize.normalize_with_primitive_steps"
  )

let normalize_with_primitive_steps ps s e (t:term) =
  normalize_with_prim_step_set (Cfg.prim_steps_with ps) s e t

let normalize s e t =
    Profiling.profile (fun () -> normalize_with_primitive_steps [] s e t)
                      (Some (Ident.string_of_lid (Env.current_module e)))
                      "FStarC.TypeChecker.Normalize.normalize"

let normalize_comp s e c =
  Stats.record "norm_comp" fun () ->
  Profiling.profile (fun () ->
    let cfg = config s e in
    reflection_env_hook := Some e;
    plugin_unfold_warn_ctr := 1;
    log_top cfg (fun () -> Format.print1 "Starting normalizer for computation (%s) {\n" (show c));
    log_top cfg (fun () -> Format.print1 ">>> cfg = %s\n" (show cfg));
    def_check_scoped c.pos "normalize_comp call" e c;
    let (c, ms) = Errors.with_ctx "While normalizing a computation type" (fun () ->
                    Timing.record_ms (fun () ->
                      norm_comp cfg [] c))
    in
    log_top cfg (fun () -> Format.print2 "}\nNormalization result = (%s) in %s ms\n" (show c) (show ms));
    c)
  (Some (Ident.string_of_lid (Env.current_module e)))
  "FStarC.TypeChecker.Normalize.normalize_comp"

let normalize_universe env u = Errors.with_ctx "While normalizing a universe level" (fun () ->
  norm_universe (config [] env) [] u
)

let non_info_norm env t =
  let steps = [UnfoldUntil delta_constant;
               AllowUnboundUniverses;
               EraseUniverses;
               Primops;
               Beta; Iota;
               HNF;
               (* We could use Weak too were it not that we need
                * to descend in the codomain of arrows. *)
               Unascribe;   //remove ascriptions
               ForExtraction //and refinement types
               ]
  in
  (* An application of an inductive or of a [new] type is already in head
     normal form, and [non_informative] only looks at the head, so the
     normalizer call can be skipped.  This is the common case in extraction,
     which asks this question about every type it meets. *)
  let rigid_head () : ML bool =
    let hd, _ = U.head_and_args_full t in
    match (U.un_uinst (SS.compress hd)).n with
    | Tm_fvar fv ->
      (match Env.lookup_qname env fv.fv_name with
       | Some (Inr ({sigel = Sig_inductive_typ _; sigattrs}, _), _) ->
         None? (find_map sigattrs Parser.Const.ExtractAs.is_extract_as_attr)
       | Some (Inr ({sigel = Sig_declare_typ _; sigquals; sigattrs}, _), _) ->
         List.existsb New? sigquals &&
         None? (find_map sigattrs Parser.Const.ExtractAs.is_extract_as_attr)
       | _ -> false)
    | _ -> false in
  if rigid_head () then non_informative env t
  else non_informative env (normalize steps env t)

(*
 * Ghost T to Pure T promotion
 *
 * The promotion applies in two scenarios:
 *
 * One when T is non-informative, where
 *     Non-informative types T ::= unit | Type u | t -> Tot T | t -> GTot T
 *
 * Second when Ghost T is being composed with or lifted to another
 *   erasable effect
 *)

let maybe_promote_t env non_informative_only t =
  not non_informative_only || non_info_norm env t

let ghost_to_pure_aux env non_informative_only c =
    match c.n with
    | Comp ct ->
        let l = ct.effect_name in
        if U.is_ghost_effect l
        && maybe_promote_t env non_informative_only ct.result_typ
        then let ct =
                 match downgrade_ghost_effect_name ct.effect_name with
                 | Some pure_eff ->
                   {ct with effect_name=pure_eff; source_effect_name=pure_eff}
                 | None ->
                    let ct = U.comp_to_comp_typ c in //must be ghost
                    {ct with effect_name=PC.primitive_pure_lid;
                             source_effect_name=PC.primitive_pure_lid} in
             S.mk_comp' (Comp ct) c.pos
        else c
    | _ -> c

(* only promote non-informative types *)
let maybe_ghost_to_pure env c = ghost_to_pure_aux env true c

(* promote unconditionally *)
let ghost_to_pure env c = ghost_to_pure_aux env false c

(*
 * The following functions implement GHOST to PURE promotion
 *   when the GHOST effect is being composed with or lifted to
 *   another erasable effect
 * In that case the "ghostness" or erasability of GHOST is already
 *   accounted for in the erasable effect
 *)
let ghost_to_pure2 env (c1, c2) =
  let c1, c2 = maybe_ghost_to_pure env c1, maybe_ghost_to_pure env c2 in

  let c1_eff = c1 |> U.comp_effect_name in
  let c2_eff = c2 |> U.comp_effect_name in

  if Ident.lid_equals c1_eff c2_eff then c1, c2
  else let c1_erasable = Env.is_erasable_effect env c1_eff in
       let c2_erasable = Env.is_erasable_effect env c2_eff in

       if c1_erasable && PC.is_ghost_effect_lid c2_eff
       then c1, ghost_to_pure env c2
       else if c2_erasable && PC.is_ghost_effect_lid c1_eff
       then ghost_to_pure env c1, c2
       else c1, c2

let warn_norm_failure (r:Range.t) (e:exn) : ML unit =
  Errors.log_issue r Errors.Warning_NormalizationFailure (Format.fmt1 "Normalization failed with error %s\n" (BU.message_of_exn e))

(* Steps used to tidy a term up before showing it to the user.

   Fixpoint reduction is deliberately excluded.  A term that is being reported
   in an error message has no reason to be terminating -- [let rec f x : Dv a =
   f x in f] is a perfectly good subterm of a proposition -- and unfolding it
   here loops until the process runs out of memory, which no [try ... with]
   can catch.  A recursive definition also reads better left folded. *)
let for_printing_steps = [AllowUnboundUniverses; Exclude Zeta]

let term_to_doc env t =
  let t =
    try normalize for_printing_steps env t
    with e ->
      warn_norm_failure t.pos e;
      t
  in
   //clearing scope mods: important to ensure uniform printing of identifiers with & without fly_deps
  let env' = DsEnv.set_current_module env.dsenv env.curmodule in
  let env' = if Options.interactive() then env' else DsEnv.clear_scope_mods env' in
  FStarC.Syntax.Print.term_to_doc' env' t

let term_to_string env t = GenSym.with_frozen_gensym (fun () ->
  let t =
    try normalize for_printing_steps env t
    with e ->
      warn_norm_failure t.pos e;
      t
  in
  Print.term_to_string' (DsEnv.set_current_module env.dsenv env.curmodule) t)

let comp_to_string env c = GenSym.with_frozen_gensym (fun () ->
  let c =
    try norm_comp (config for_printing_steps env) [] c
    with e ->
      warn_norm_failure c.pos e;
      c
  in
  Print.comp_to_string' (DsEnv.set_current_module env.dsenv env.curmodule) c)

let comp_to_doc env c = GenSym.with_frozen_gensym (fun () ->
  let c =
    try norm_comp (config for_printing_steps env) [] c
    with e ->
      warn_norm_failure c.pos e;
      c
  in
  Print.comp_to_doc' (DsEnv.set_current_module env.dsenv env.curmodule) c)

let normalize_refinement steps env t0 =
   let t = normalize (steps@[Beta]) env t0 in
   U.flatten_refinement t

let whnf_steps = [Primops; Weak; HNF; UnfoldUntil delta_constant; Beta]
let unfold_whnf' steps env t = normalize (steps@whnf_steps) env t
let unfold_whnf  env t = unfold_whnf' [] env t

let reduce_or_remove_uvar_solutions remove env t =
    normalize ((if remove then [DefaultUnivsToZero; CheckNoUvars] else [])
              @[Beta; DoNotUnfoldPureLets; CompressUvars; Exclude Zeta; Exclude Iota; NoFullNorm;])
              env
              t
let reduce_uvar_solutions env t = reduce_or_remove_uvar_solutions false env t
let remove_uvar_solutions env t = reduce_or_remove_uvar_solutions true env t

let eta_expand_with_type (env:Env.env) (e:term) (t_e:typ) =
  //unfold_whnf env t_e in
  //It would be nice to eta_expand based on the WHNF of t_e
  //except that this triggers a brittleness in the unification algorithm and its interaction with SMT encoding
  //in particular, see Rel.u_abs (roughly line 520)
  let formals, c = U.arrow_formals_comp t_e in
  match formals with
  | [] -> e
  | _ ->
    let actuals, _, _ = U.abs_formals e in
    if List.length actuals = List.length formals
    then e
    else let binders, args = formals |> U.args_of_binders in
         U.abs binders (mk_Tm_app e args e.pos)
                       (Some (U.residual_comp_of_comp c))

let eta_expand (env:Env.env) (t:term) : ML term =
  match t.n with
  | Tm_name x ->
      eta_expand_with_type env t x.sort
  | _ ->
      let head, args = U.head_and_args_full t in
      begin match (SS.compress head).n with
      | Tm_uvar (u,s) ->
        let formals, _tres = U.arrow_formals (SS.subst' s (U.ctx_uvar_typ u)) in
        if List.length formals = List.length args
        then t
        else let _, ty, _ = env.typeof_tot_or_gtot_term ({env with admit=true; expected_typ=None}) t true in
             eta_expand_with_type env t ty
      | _ ->
        let _, ty, _ = env.typeof_tot_or_gtot_term ({env with admit=true; expected_typ=None}) t true in
        eta_expand_with_type env t ty
      end

let elim_uvars_aux_tc (env:Env.env) (univ_names:univ_names) (binders:binders) (tc:either typ comp) =
    let t =
      match binders, tc with
      | [], Inl t -> t
      | [], Inr c -> failwith "Impossible: empty bindes with a comp"
      | _ , Inr c -> S.mk_Tm_arrow binders c c.pos
      | _ , Inl t -> S.mk_Tm_arrow binders (S.mk_Total t) t.pos
    in
    let univ_names, t = Subst.open_univ_vars univ_names t in
    let t = remove_uvar_solutions env t in
    let t = Subst.close_univ_vars univ_names t in
    let binders, tc =
        match binders with
        | [] -> [], Inl t
        | _ -> begin
          (* Recover exactly the binder list (and comp) that was packed into the
             arrow above. We peel precisely as many nodes as there were binders,
             so that a nested arrow inside the comp is not flattened in. *)
          let n = List.length binders in
          let rec unpack (n:int) (t:term) : ML (list binder & comp) =
            match (SS.compress t).n with
            | Tm_arrow {b; comp=c} ->
              if n <= 1
              then [b], c
              else let bs, c = unpack (n-1) (U.comp_result c) in
                   b::bs, c
            | _ -> failwith "Impossible: elim_uvars_aux_tc expected an arrow"
          in
          match (SS.compress t).n, tc with
          | Tm_arrow _, Inr _ -> let binders, c = unpack n t in binders, Inr c
          | Tm_arrow _, Inl _ -> let binders, c = unpack n t in binders, Inl (U.comp_result c)
          | _,                    Inl _ -> [], Inl t
          | _ -> failwith "Impossible"
          end
    in
    univ_names, binders, tc

let elim_uvars_aux_t env univ_names binders t =
   let univ_names, binders, tc = elim_uvars_aux_tc env univ_names binders (Inl t) in
   univ_names, binders, Inl?.v tc

let elim_uvars_aux_c env univ_names binders c =
   let univ_names, binders, tc = elim_uvars_aux_tc env univ_names binders (Inr c) in
   univ_names, binders, Inr?.v tc

let rec elim_uvars (env:Env.env) (s:sigelt) : ML sigelt =
    let sigattrs = List.map Mktuple3?._3 <| List.map (elim_uvars_aux_t env [] []) s.sigattrs in
    let s = { s with sigattrs } in
    match s.sigel with
    | Sig_inductive_typ {lid; us=univ_names; params=binders;
                         num_uniform_params=num_uniform;
                         t=typ;
                         mutuals=lids;
                         ds=lids';
                         injective_type_params} ->
      let univ_names, binders, typ = elim_uvars_aux_t env univ_names binders typ in
      {s with sigel = Sig_inductive_typ {lid;
                                         us=univ_names;
                                         params=binders;
                                         num_uniform_params=num_uniform;
                                         t=typ;
                                         mutuals=lids;
                                         ds=lids';
                                         injective_type_params}}

    | Sig_bundle {ses=sigs; lids} ->
      {s with sigel = Sig_bundle {ses=List.map (elim_uvars env) sigs; lids}}

    | Sig_datacon {lid; us=univ_names; t=typ; ty_lid=lident; num_ty_params=i; mutuals=lids; injective_type_params; proj_disc_lids} ->
      let univ_names, _, typ = elim_uvars_aux_t env univ_names [] typ in
      {s with sigel = Sig_datacon {lid;
                                   us=univ_names;
                                   t=typ;
                                   ty_lid=lident;
                                   num_ty_params=i;
                                   mutuals=lids;
                                   injective_type_params;
                                   proj_disc_lids;
                                  }}

    | Sig_declare_typ {lid; us=univ_names; t=typ} ->
      let univ_names, _, typ = elim_uvars_aux_t env univ_names [] typ in
      {s with sigel = Sig_declare_typ {lid; us=univ_names; t=typ}}

    | Sig_let {lbs=(b, lbs); lids} ->
      let lbs = lbs |> List.map (fun lb ->
        let opening, lbunivs = Subst.univ_var_opening lb.lbunivs in
        let elim t = Subst.close_univ_vars lbunivs (remove_uvar_solutions env (Subst.subst opening t)) in
        let lbtyp = elim lb.lbtyp in
        let lbdef = elim lb.lbdef in
        {lb with lbunivs = lbunivs;
                 lbtyp   = lbtyp;
                 lbdef   = lbdef})
      in
      {s with sigel = Sig_let {lbs=(b, lbs); lids}}

    | Sig_assume {lid=l; us; phi=t} ->
      let us, _, t = elim_uvars_aux_t env us [] t in
      {s with sigel = Sig_assume {lid=l; us; phi=t}}

    | Sig_new_effect ed -> s

    | Sig_sub_effect sub_eff -> s

    | Sig_effect_abbrev _ -> s

    | Sig_pragma _ ->
      s

    (* These should never happen, they should have been elaborated by now *)
    | Sig_fail _
    | Sig_splice _ ->
      s


let erase_universes env t =
    normalize [EraseUniverses; AllowUnboundUniverses] env t

let unfold_head_once env t =
  let aux f us args =
      match Env.lookup_nonrec_definition [Env.Unfold delta_constant] env f.fv_name with
      | None -> None
      | Some head_def_ts ->
        let _, head_def = Env.inst_tscheme_with head_def_ts us in
        let t' = S.mk_Tm_app head_def args t.pos in
        let t' = normalize [Env.Beta; Env.Iota] env t' in
        Some t'
  in
  let head, args = U.head_and_args_full t in
  match (SS.compress head).n with
  | Tm_fvar fv -> aux fv [] args
  | Tm_uinst({n=Tm_fvar fv}, us) -> aux fv us args
  | _ -> None

let get_n_binders_gen (split : term -> ML (list binder & comp))
                      (env:Env.env) (steps : list step) (n:int) (t:term)
  : ML (list binder & comp)
  =
  let rec aux (retry:bool) (n:int) (t:term) : ML (list binder & comp) =
    let bs, c = split t in
    let len = List.length bs in
    match bs, c with
    (* Got no binders, maybe retry after normalizing *)
    | [], _ when retry ->
      aux false n (unfold_whnf' steps env t)

    (* Can't retry, stop *)
    | [], _ when not retry ->
      (bs, c)

    (* Exactly what we wanted, return *)
    | bs, c when len = n ->
      (bs, c)

    (* Plenty of binders, grab as many as needed and finish *)
    | bs, c when len > n ->
      let bs_l, bs_r = List.splitAt n bs in
      (bs_l, S.mk_Total (U.arrow bs_r c))

    (* We need more, descend if `c` is total *)
    | bs, c when len < n && U.is_total_comp c && not (U.has_decreases c) ->
      let (bs', c') = aux true (n-len) (U.comp_result c) in
      (bs@bs', c')

    (* Not enough, but we can't descend, just return *)
    | bs, c ->
      (bs, c)
  in
  aux true n t

let get_n_binders' (env:Env.env) (steps : list step) (n:int) (t:term) : ML (list binder & comp) =
  get_n_binders_gen U.arrow_formals_comp env steps n t

let get_n_binders env n t = get_n_binders' env [] n t

(* [arrow_formals_comp] descends into a refinement whose underlying type is an
   arrow, and throws the refinement away. That is fine for a caller that only
   wants to count binders, but not for one that rebuilds a type from the
   binders it got back: for a [let rec] annotated
   [x:t -> Pure (f:(y:s -> u){phi})], the refinement [phi] *is* the definition's
   [ensures], and losing it means the definition is never checked against it.
   So look for binders with the strict splitter only. *)
let get_n_binders_no_unrefine env n t =
  get_n_binders_gen U.arrow_formals_comp_strict env [] n t

let () =
  __get_n_binders := get_n_binders'

(* [let f (x:t) : Tot ty = body] elaborates to [fun x -> (body <: Tot ty)].
   That [Tot] is a claim about [body] for a *total* [x]: substituting a ghost
   argument for [x] can make the body ghost, and the ascription then no longer
   holds, so the beta-reduct of the unfolded definition does not typecheck
   (issue #4498) even though the application we unfolded does.  Keep the type,
   which is the useful part of the ascription, and let the effect be inferred:
   the callers of [maybe_unfold_head] typecheck the term we return. *)
let rec weaken_total_ascriptions (t:term) : ML term =
  match (SS.compress t).n with
  | Tm_abs {b; body; rc_opt} ->
    S.mk (Tm_abs {b; body=weaken_total_ascriptions body; rc_opt}) t.pos
  | Tm_ascribed {tm; asc=(Inr c, tacopt, use_eq); eff_opt} when U.is_total_comp c ->
    S.mk (Tm_ascribed {tm; asc=(Inl (U.comp_result c), tacopt, use_eq); eff_opt}) t.pos
  | _ -> t

let maybe_unfold_head_fv (env:Env.env) (head:term)
  : ML (option term)
  = let fv_us_opt =
      match (SS.compress head).n with
      | Tm_uinst ({n=Tm_fvar fv}, us) -> Some (fv, us)
      | Tm_fvar fv -> Some (fv, [])
      | _ -> None
    in
    match fv_us_opt with
    | None -> None
    | Some (fv, us) ->
      match Env.lookup_nonrec_definition [Unfold delta_constant] env fv.fv_name with
      | None -> None
      | Some (us_formals, defn) ->
        let subst = mk_univ_subst us_formals us in
        SS.subst subst defn |> weaken_total_ascriptions |> Some

(* If [head] is a projector or discriminator applied to at least [n_args]
   arguments, the position of its scrutinee among them.  Projectors and
   discriminators are declaration-only (see
   TcInductive.mk_discriminator_and_indexed_projectors), so there is no
   definition of the head to unfold: the only way to make progress on a stuck
   projection is to unfold inside its scrutinee, just like the Tm_match case
   below --- which is precisely what the projector's definition used to expand
   to. *)
let disc_proj_scrutinee_index (env:Env.env) (head:term) (n_args:int) : ML (option int) =
  match (U.un_uinst head).n with
  | Tm_fvar fv -> (
    match Env.disc_proj_info env fv.fv_name with
    | Some (_, n_indexed, _) when n_args > n_indexed -> Some n_indexed
    | _ -> None)
  | _ -> None

let rec maybe_unfold_aux (env:Env.env) (t:term) : ML (option term) =
  match (SS.compress t).n with
  | Tm_match {scrutinee=t0; ret_opt; brs; rc_opt} ->
    Option.map
      (fun t0 -> S.mk (Tm_match {scrutinee=t0; ret_opt; brs; rc_opt}) t.pos)
      (maybe_unfold_aux env t0)
  | Tm_fvar _
  | Tm_uinst _ -> maybe_unfold_head_fv env t
  | _ ->
    let head, args = U.leftmost_head_and_args t in
    if Nil? args
    then maybe_unfold_head_fv env head
    else
      match maybe_unfold_aux env head with
      | Some head -> S.mk_Tm_app head args t.pos |> Some
      | None ->
        match disc_proj_scrutinee_index env head (List.length args) with
        | None -> None
        | Some i ->
          let scrutinee, aq = List.nth args i in
          match maybe_unfold_aux env scrutinee with
          | None -> None
          | Some scrutinee ->
            let args = args |> List.mapi (fun j a -> if j = i then (scrutinee, aq) else a) in
            S.mk_Tm_app head args t.pos |> Some

let maybe_unfold_head (env:Env.env) (t:term) : ML (option term) =
  Option.map
    (normalize [Beta;Iota;Weak;HNF] env)
    (maybe_unfold_aux env t)

let erase_spec_args = erase_spec_args'
