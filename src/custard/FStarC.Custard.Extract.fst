(*
   Copyright 2008-2026 Microsoft Research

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
module FStarC.Custard.Extract

open FStarC
open FStarC.Effect
open FStarC.List
open FStarC.Errors.Msg
open FStarC.Class.Show
open FStarC.Class.Setlike
open FStarC.Syntax.Syntax
open FStarC.Syntax.Print
open FStarC.Const
open FStarC.Custard.Mono

open FStarC.Custard.Syntax

module BU     = FStarC.Format
module Dep    = FStarC.Parser.Dep
module E      = FStarC.Errors
module Effects = FStarC.Custard.Effects
module Free   = FStarC.Syntax.Free
module FlatSet = FStarC.FlatSet
module Ident  = FStarC.Ident
module Loader = FStarC.Custard.Loader
module Prof   = FStarC.Custard.Prof
module Real   = FStarC.Real
module Mono   = FStarC.Custard.Mono
module Builtins = FStarC.Custard.Builtins
module GenSym = FStarC.GenSym
module N      = FStarC.TypeChecker.Normalize
module Options = FStarC.Options
module Cfg    = FStarC.TypeChecker.Cfg
module NormSteps = FStarC.NormSteps
module PO     = FStarC.TypeChecker.Primops.Base
module PC     = FStarC.Parser.Const
module ExtractAs = FStarC.Parser.Const.ExtractAs
module S      = FStarC.Syntax.Syntax
module HashTable = FStarC.HashTable
module Unit   = FStarC.Custard.Unit
module Visit  = FStarC.Syntax.Visit
module Hash   = FStarC.Syntax.Hash
module SS     = FStarC.Syntax.Subst
module TcEnv  = FStarC.TypeChecker.Env
module U      = FStarC.Syntax.Util
module UF     = FStarC.Syntax.Unionfind
module TcUtil = FStarC.TypeChecker.Util
module Range = FStarC.Range
module R      = FStarC.Reflection.V2.Builtins
module RD     = FStarC.Reflection.V2.Data
module RC     = FStarC.Reflection.V2.Constants
module RE     = FStarC.Reflection.V2.Embeddings
module EMB    = FStarC.Syntax.Embeddings


(* -------------------------------------------------------------------- *)
(* Specialization keys                                                  *)
(* -------------------------------------------------------------------- *)

(* Section 3.7: two call sites share a specialization when their [Mono]
   arguments have the same canonical form.  This step list is deliberately much
   smaller than the one used on a definition's body: the key only has to make
   equal things syntactically equal.

   [Primops] is what makes [loop_unrolling (n-1)] fold to a literal, without
   which every recursive call would produce a fresh key.  Delta-unfolding is
   what turns a named type-class instance into a concrete dictionary value, so
   that [ReduceProjections] can collapse method projections in the body. *)
(* [FStar.Custard.dyn] is a call-site opt-out of specialization (section
   3.2c): it marks an argument that is to be passed at run time rather than
   specialized on.  For that to work the marker has to survive the reduction
   that computes a specialization key -- an ordinary identity function would
   simply be unfolded away, leaving the bare variable it was wrapping and the
   rejection that variable triggers.  So [dyn] carries an attribute that
   Custard refuses to unfold, in every reduction it performs.  The marker is
   erased later, by the builtin rule for [dyn] in [Custard.Builtins]. *)
let no_specialize_lid : Ident.lident = PC.p2l ["FStar"; "Custard"; "no_specialize"]

let norm_steps_base : list TcEnv.step = [
  TcEnv.DontUnfoldAttr [no_specialize_lid];
  TcEnv.Weak;
  TcEnv.AllowUnboundUniverses;
  TcEnv.EraseUniverses;
  TcEnv.Beta;
  TcEnv.Iota;
  TcEnv.Unascribe;
  TcEnv.Unmeta;
  TcEnv.UnfoldUntil delta_constant;
]

let key_norm_steps : list TcEnv.step = TcEnv.Primops :: norm_steps_base

(* [Weak] is what makes this reduction terminate, and it is not optional.

   A key is reduced to a normal form, and strong normalization of a recursive
   function does not terminate.  Reducing *under* a lambda means reducing
   inside the branches of a [match] that cannot fire, because its scrutinee is
   a bound variable; each branch contains recursive calls, which unfold into
   more unreducible matches, without bound.  [FStarC.Class.Binders.hasNames_term]
   is the case that found this: the key term is the single fvar
   [hasNames_term], the instance [{ freeNames = Free.names }], and normalizing
   it strongly unfolded [free_names_and_uvars] hundreds of times and was still
   going after 500 million steps and fifty minutes.  Nothing about that
   dictionary is unusual -- any instance whose method is recursive does it, and
   the compiler is full of them.

   [Weak] stops at a lambda, so a method body is a key as written.  The cost is
   that two arguments differing only *inside* a lambda no longer share a
   specialization even when reduction would identify them.  That duplicates
   code; it does not miscompile.  It is the same trade-off, for the same
   reason, that [subst_norm_steps] makes below, and the reduction that would
   avoid it is the one that does not terminate. *)

(* The same reduction, stopped as soon as the value's head constructor is
   visible.  This -- not [key_norm_steps] -- is what gets substituted into the
   body; see section 3.3.

   The two have to differ.  [key_norm_steps] is a specialization's *identity*,
   so it must reduce everything: two arguments that mean the same thing have
   to produce the same key, or the same code is emitted twice.  But that same
   reduction, applied to the term the body will contain, evaluates the whole
   program at extraction time.  On a bundled parser combinator it inlines the
   entire grammar into its root -- [Primops] folds the offset arithmetic
   [4 + 8], which forces the sub-parsers to reduce to concrete [Some (n, _)]
   values, which lets [Iota] collapse every [match] -- and all the sharing is
   gone.  Weak head normal form stops at the record constructor, leaving the
   fields' bodies as written, so a sub-combinator stays a *call* and gets a
   specialization (and a name) of its own. *)
(* [SafePrimops] rather than [Primops], for the reason spelled out at
   {!custard_norm_steps}: this is the reduct that gets *substituted into the
   body*, so it is code.  The key keeps [Primops], because a key is only ever
   printed. *)
let subst_norm_steps : list TcEnv.step =
  TcEnv.SafePrimops :: TcEnv.Weak :: TcEnv.HNF :: norm_steps_base

(* Section 3.2d.  A [Mono] argument of function type is keyed as written:
   a lambda, or a top-level function applied to some of its arguments.  So
   nothing is unfolded.  Unfolding the head of [abstr vars] would put
   [abstr]'s body into the key, and with it every call [abstr] makes to a
   specializing function, each one keyed by a larger term than the last --
   specialization would never reach a fixed point. *)
let rec no_delta (steps:list TcEnv.step) : list TcEnv.step =
  match steps with
  | [] -> []
  | TcEnv.UnfoldUntil _ :: steps -> no_delta steps
  | s :: steps -> s :: no_delta steps
let soft_key_norm_steps : list TcEnv.step = no_delta key_norm_steps
let soft_subst_norm_steps : list TcEnv.step = no_delta subst_norm_steps

(* -------------------------------------------------------------------- *)
(* The key printer (section 12.3)                                       *)
(* -------------------------------------------------------------------- *)

(* A specialization key is an *identity*: two call sites share a
   specialization exactly when their keys are equal as strings.  So the
   function that turns a term into a key has one job, and it is not
   readability -- it is to be injective up to the equivalence we intend, and
   to depend on nothing but the term.

   [show] is neither.  It resugars unless [--ugly] (Print.fst:166), and it
   prints an [fv] by its last identifier alone unless [--print_real_names]
   (Syntax.fst:629), so [A.inst] and [B.inst] are one key and the whole
   interning table changes shape with a printing option.  Delta-unfolding in
   [key_norm_steps] hides this most of the time -- two dictionaries usually
   reduce to record literals that differ -- but it stops hiding it the moment
   a [Mono] argument keeps an [fv] that does not unfold: an [assume val], a
   [[@@custard_extern]], an abstract type constructor.  The failure is a
   silent miscompilation, two call sites sharing code built for one of them.

   Hence this printer.  It is deliberately dumb and total:

     - every [fv] and effect name is fully qualified;
     - universes are erased, matching [EraseUniverses] in [key_norm_steps];
     - bound variables print as their de Bruijn index and binders print only
       their sort, so the key is alpha-canonical for free -- terms are
       locally nameless and we never open one, which is also why [ppname] and
       [bv.index], both of which are run-local gensym noise, never appear;
     - ranges and attributes, which are not semantic, are dropped.

   It is also what section 12.2 stores in a unit interface, so it has to mean
   the same thing in the next process as in this one. *)

let key_of_const (c:sconst) : ML string =
  match c with
  | Const_effect        -> "Effect"
  | Const_unit          -> "()"
  | Const_bool b        -> if b then "true" else "false"
  | Const_real r        -> Real.to_string r ^ "R"
  | Const_char c        -> "'" ^ show (FStarC.Util.int_of_char c) ^ "'"
  (* Section 115.  Escaped, because the key is a string and the constant goes
     into it verbatim: [combine "a" "b\"#1=\"c"] and [combine "a\"#1=\"b" "c"]
     both wrote [combine#0="a"#1="b"#1="c"], so two specializations that must
     differ shared one definition and the first argument list's body answered
     for both calls.  Escaping makes the embedding injective. *)
  | Const_string (s, _) -> "\"" ^ escape_string s ^ "\""
  (* The *base* an integer was written in is not part of its meaning --
     [FStarC.Const.eq_const] ignores it -- so it must not reach a key, or
     [f 16] and [f 0x10] would specialize twice and produce two identical
     definitions under two names.  [show] on the value is the canonical
     spelling.

     The width and signedness, by contrast, *are* part of the constant: [0uy]
     and [0ul] are different values of different types, and both print as
     "0". *)
  | Const_int (v, _)    -> show v
  | Const_machine_int (v, _, sg, w) ->
    show v ^
    (match sg with Unsigned -> "u" | Signed -> "s") ^
    (match w with Int8 -> "8" | Int16 -> "16" | Int32 -> "32"
                | Int64 -> "64" | Sizet -> "sz")
  (* A range is a position, so it cannot appear in a key: two identical calls
     on different lines would specialize twice, and the key would change
     whenever anything above it moved. *)
  | Const_range _       -> "<range>"
  | Const_range_of      -> "range_of"
  | Const_set_range_of  -> "set_range_of"
  | Const_reify lopt    ->
    "reify" ^ (match lopt with None -> "" | Some l -> "<" ^ Ident.string_of_lid l ^ ">")
  | Const_reflect l     -> "reflect<" ^ Ident.string_of_lid l ^ ">"

(* Round 31 measured this as the third of three per-term-size costs, and the
   only one in Custard's own code: a key is built once per [request] and a key
   for a deep grammar derivation is megabytes long, so left-nested [^] copies
   the prefix again at every node -- quadratic in the rendered size, in
   [memcpy].

   So the renderer appends into an accumulator instead of returning strings.
   The pieces are pushed in reverse and concatenated once, which makes the
   whole rendering linear.  Nothing about *what* is rendered has changed, and
   it must not: §12.3's keys are compared as strings, and a key that rendered
   differently would silently split or merge specializations. *)
private let rec key_into (acc:ref (list string)) (t:S.term) : ML unit =
  let emit (s:string) : ML unit = acc := s :: !acc in
  match (SS.compress t).n with
  | Tm_bvar bv          -> emit ("@" ^ show bv.index)
  (* A [Tm_name] is bound outside the term, so its identity is the gensym
     index and there is nothing canonical to print.  A key containing one is
     not portable across runs; see section 12.3. *)
  | Tm_name bv          -> emit ("%" ^ Ident.string_of_id bv.ppname ^ "#" ^ show bv.index)
  | Tm_fvar fv          -> emit (Ident.string_of_lid (S.lid_of_fv fv))
  | Tm_uinst (t, _)     -> key_into acc t
  | Tm_constant c       -> emit (key_of_const c)
  | Tm_type _           -> emit "Type"
  | Tm_abs {b; body}    ->
    emit "(fun "; key_of_binder acc b; emit " -> "; key_into acc body; emit ")"
  | Tm_arrow {b; comp}  ->
    emit "("; key_of_binder acc b; emit " -> "; key_of_comp acc comp; emit ")"
  | Tm_refine {b; phi}  ->
    emit "({"; key_into acc b.sort; emit "|"; key_into acc phi; emit "})"
  | Tm_app {hd; arg}    ->
    emit "("; key_into acc hd; emit " "; key_of_arg acc arg; emit ")"
  | Tm_match {scrutinee; brs} ->
    emit "(match "; key_into acc scrutinee; emit " with";
    brs |> List.iter (key_of_branch acc); emit ")"
  (* [Unascribe] and [Unmeta] are in [key_norm_steps], so these are only
     reached on a term the normalizer declined to touch; either way neither
     node changes what the term means. *)
  | Tm_ascribed {tm}    -> key_into acc tm
  | Tm_meta {tm}        -> key_into acc tm
  | Tm_let {lbs = (r, lbs); body} ->
    emit ("(let" ^ (if r then " rec" else ""));
    lbs |> List.iteri (fun i lb ->
      if i > 0 then emit " and ";
      key_of_lb acc lb);
    emit " in "; key_into acc body; emit ")"
  | Tm_uvar (u, _)      -> emit ("?" ^ show (UF.uvar_id u.ctx_uvar_head))
  | Tm_quoted (t, _)    -> emit "(quote "; key_into acc t; emit ")"
  | Tm_lazy _ ->
    (* One step only: [unlazy] on something that does not unfold gives back
       what it was handed, and we must not loop. *)
    (match (SS.compress (U.unlazy t)).n with
     | Tm_lazy _ -> emit "<lazy>"
     | _ -> key_into acc (U.unlazy t))
  | Tm_unknown          -> emit "_"
  | Tm_delayed _        -> emit "<delayed>"  (* unreachable: compressed above *)

(* The qualifier is dropped: whether an argument was written [#a] or [a] does
   not change the value, and the two must not key differently.  Attributes are
   dropped for the same reason. *)
and key_of_binder (acc:ref (list string)) (b:S.binder) : ML unit =
  key_into acc b.binder_bv.sort

and key_of_arg (acc:ref (list string)) (a:S.arg) : ML unit = key_into acc (fst a)

and key_of_comp (acc:ref (list string)) (c:S.comp) : ML unit =
  match c.n with
  | Comp ct  ->
    (* [source_effect_name] is deliberately absent.  It records the name the
       user *wrote* before the desugarer resolved the abbreviation away, so it
       is presentation only -- the same over-splitting argument as for a range
       or an integer's base above: [Lemma] and the [Tot] it is an alias of are
       one computation, and keying them apart would emit two identical
       definitions under two names.  The specification is absent because a
       comp no longer carries one. *)
    acc := (Ident.string_of_lid ct.effect_name ^ " ") :: !acc;
    key_into acc ct.result_typ

and key_of_branch (acc:ref (list string)) (br:S.branch) : ML unit =
  let (p, w, e) = br in
  acc := " | " :: !acc;
  key_of_pat acc p;
  (match w with None -> () | Some w -> (acc := " when " :: !acc; key_into acc w));
  acc := " -> " :: !acc;
  key_into acc e

and key_of_pat (acc:ref (list string)) (p:S.pat) : ML unit =
  match p.v with
  | Pat_constant c   -> acc := key_of_const c :: !acc
  (* Pattern variables are positional, so their names carry no information. *)
  | Pat_var _        -> acc := "_" :: !acc
  | Pat_dot_term _   -> acc := "." :: !acc
  | Pat_cons (fv, _, ps) ->
    acc := ("(" ^ Ident.string_of_lid (S.lid_of_fv fv)) :: !acc;
    ps |> List.iter (fun (p, _) -> (acc := " " :: !acc; key_of_pat acc p));
    acc := ")" :: !acc

and key_of_lb (acc:ref (list string)) (lb:S.letbinding) : ML unit =
  acc := (match lb.lbname with
          | Inl _ -> "@"                 (* recursive group binders are positional *)
          | Inr fv -> Ident.string_of_lid (S.lid_of_fv fv)) :: !acc;
  acc := " : " :: !acc; key_into acc lb.lbtyp;
  acc := " = " :: !acc; key_into acc lb.lbdef

let key_of_term (t:S.term) : ML string =
  let acc : ref (list string) = mk_ref [] in
  key_into acc t;
  String.concat "" (List.rev !acc)

let string_of_key (k:spec_key) : ML string =
  Prof.timed "key" (fun () ->
  let acc : ref (list string) = mk_ref [] in
  acc := Ident.string_of_lid k.sk_lid :: !acc;
  if k.sk_holes <> 0 then acc := ("/" ^ show k.sk_holes) :: !acc;
  k.sk_args |> List.iter (fun (i, t) ->
    acc := ("#" ^ show i ^ "=") :: !acc;
    key_into acc t);
  String.concat "" (List.rev !acc))

(* -------------------------------------------------------------------- *)
(* State                                                                *)
(* -------------------------------------------------------------------- *)

(* Large and passed around much more often than built: boxed under Cherry,
   so that passing it is passing a pointer. *)
[@@FStar.Attributes.cherry_boxed]
type state = {
  deps:    Dep.deps;
  env:     ref TcEnv.env;
  (* Specialization key -> the IR name it was assigned.  Filled in *before*
     the definition is translated, so that a recursive occurrence finds it and
     stops. *)
  names:   HashTable.t string name;
  emitted: HashTable.t string decl;
  (* Capture choices while the source lid is known: target names may unstub it. *)
  foreign_choices: HashTable.t string (option string & bool & list flag);
  (* Emission order, reversed: a definition is appended once its body has been
     translated, so uses come after definitions. *)
  order:   ref (list string);
  (* lid -> its binder classification (section 3.1), computed once. *)
  classes: HashTable.t string (list bclass);
  (* Which of a declaration's binders are erased, unit-shaped or type
     parameters: a property of its F* type, asked at every *call site* of it
     and answered by normalizing every binder's sort.  Keyed by a tag and the
     lid; see {!binder_flags} and section 12.14. *)
  bflags:  HashTable.t string (list bool);
  (* lid -> whether it is marked [@@custard_compile_time]; see
     {!compile_time_demanded}, which asks at every application node. *)
  ct_marked: HashTable.t string bool;
  (* Modules {!ensure_lid_available} has seen loaded.  A module is never
     unloaded, and asking the dependency graph is not cheap. *)
  loaded_mods: HashTable.t string unit;
  (* lid -> how many specializations of it we have created so far. *)
  counts:  HashTable.t string int;
  (* The mangled names handed out already, so that two specializations whose
     hints coincide still get distinct names. *)
  suffixes: HashTable.t string bool;
  fuel:    ref int;
  (* The chain of requests that led to what we are currently working on,
     innermost first.  Only used to make diagnostics debuggable (section
     3.6). *)
  chain:   ref (list string);
  (* Local [let rec]s are lambda-lifted to declarations of their own; this maps
     a recursive binder (by its IR variable name) to the lifted declaration's
     name, its type arguments, the captured variables its call sites have to
     supply, and its full arrow type.  See [lift_letrec]. *)
  lifted:  HashTable.t string (name & list cty & list binder & cty & list S.bv);
  (* The declaration currently being extracted, which is what a lifted local
     function is named after. *)
  cur:     ref name;
  (* Section 89.  The source lid of that declaration, when it has one.  [name]
     is the *target* name, and a target name cannot be looked up: it has been
     mangled with a specialization key and, for a lifted local function, it
     names an enclosing definition rather than any declaration at all.  Error
     390 needs the lid, to say whether the parameter the index mentions is
     [Mono] in the declaration it belongs to.  [None] for a lifted local,
     where there is nothing to look up. *)
  cur_lid: ref (option Ident.lident);
  (* Section 91.  The same declarations as [chain], as lids rather than as
     printed keys.  Error 390's third case has to ask whether a name is a
     binder of the declaration whose *type* is being compiled, which is the
     innermost request and not the enclosing definition; parsing that back out
     of a mangled key string is not something to build a diagnosis on. *)
  chainlids: ref (list Ident.lident);
  (* The definition of every pure local [let] the extractor is currently
     inside, keyed by its bound variable's index.  Section 3.2b consults it so
     that a [Mono] argument named by a local variable is judged by the value
     the variable stands for.  Binder indices are unique after opening, so a
     stale entry can never be found by a different variable and nothing is
     ever removed. *)
  letdefs: HashTable.t string S.term;
  (* Names bound to an *effectful* right-hand side, which [letdefs]
     deliberately does not record.  Kept only so that section 3.2's rejection
     can tell a runtime parameter apart from a computation's result: the two
     need entirely different advice. *)
  effletdefs: HashTable.t string unit;
  (* The binders of the definition currently being extracted.  Section 3.2's
     advice is to write [@@monomorphize] on the offending name "in the
     enclosing definition", which is only possible if the name *is* one of
     those binders.  Section 30.4: in the CDDL bundles it is a record field
     instead, and the reader who follows the advice writes an attribute that
     nothing reads.  Indices are unique after opening, so entries accumulate
     harmlessly and are never removed. *)
  defbinders: HashTable.t string unit;
  (* The type a local [let] was given, keyed by its bound variable's index.
     In a [--lax] run the typechecker leaves the sort of a binder it invented
     itself (the [uu__] of an ANF-style [let]) unknown, so the *occurrence* of
     such a variable extracts to [any] even though the right-hand side has a
     perfectly good type.  That loses information the backends need -- whether
     a value is a [ref] rather than a one-element run, for one -- so an
     occurrence whose own sort says nothing falls back to this. *)
  lettys: HashTable.t string cty;
  (* Every type abbreviation emitted so far, keyed by its target name.  An
     abbreviation is a name for a type, not a type of its own, so a use of it
     in *function position* has to be seen through: [exported_id_set] is an
     arrow, and an application of a value of that type has the arrow's result
     type, not [any].  Section 5.5. *)
  abbrevs: HashTable.t string (list string & cty);
  (* What the already-compiled units this run links against export, indexed by
     specialization key (section 12.4).  This is the whole of separate
     compilation on the extraction side: a request whose key is already in here
     is answered by a reference rather than by a translation. *)
  links:   Unit.links;
  (* The imported declarations this run has referred to, reversed.  They are
     not emitted, but the later passes need to see them: the layout analysis
     has to adopt an imported type's verdict, and the backends have to know
     which namespace to qualify a name with. *)
  imports: ref (list (decl & option type_info));
  (* The lids named as roots, by string.  A projector or a discriminator is
     normally substituted at its uses and never emitted (section 21), which is
     right for anything inside the program but wrong for one that was asked
     for by name: an entry point exists precisely because something outside
     the extracted program calls it, and that caller has nothing to inline
     into.  See [pulse/src/custard-entrypoints.txt]. *)
  roots:   HashTable.t string bool;
  (* Section 31.1.  Definitions whose [normalize_for_extraction] has already
     been honoured, by lid.  The normalization is the expensive one -- it is
     the whole point of the attribute that it does work the extractor would
     not do on its own -- and [extract_lid] is called once per
     specialization, so without this a definition with twenty specializations
     would pay for it twenty times. *)
  nfe:     HashTable.t string sigelt;
  (* The modules whose initializers have been requested, by name; see
     {!request_inits}. *)
  inits:   HashTable.t string unit;
}

(* Section 63.1.  A module speaks the floating-point vocabulary when it
   declares a type [t] carrying [@@custard_float n] -- the same convention
   [FStar.Float32] and the machine-integer modules already follow, and the
   name [float_rule] already answers [t] with.  Looking the type up on
   demand, rather than registering it when its declaration happens to be
   extracted, is what makes the answer independent of the order in which a
   module's names are requested: [add] may well be reached before [t]. *)
let float_probe_of_env (env : ref TcEnv.env) (ns : list string) : ML (option fwidth) =
  let l = Ident.lid_of_path (ns @ ["t"]) Range.dummyRange in
  match TcEnv.lookup_sigelt !env l with
  | Some se -> Builtins.fwidth_of_attributes se.sigattrs
  | None -> None

let init (deps:Dep.deps) (env:TcEnv.env) : ML state =
  let envr = mk_ref env in
  Builtins.set_float_probe (float_probe_of_env envr);
  Builtins.set_deps deps;
  let links = Unit.load_links (Options.custard_links ()) in
  (* Section 13.8.  A specialization a linked unit named is a name this run
     may not give a different specialization: [spec_suffix]'s numbering only
     knows the run it is in, and the two would be one F* name, and one C
     symbol, in the consumer. *)
  let suffixes = HashTable.create 100 in
  Unit.link_decl_names links |> List.iter (fun (n:name) ->
    match n.spec with
    | Some sp -> HashTable.add suffixes (string_of_name ({ n with spec = None }) ^ "__" ^ sp) true
    | None -> ());
  {
  deps    = deps;
  env     = envr;
  names   = HashTable.create 100;
  emitted = HashTable.create 100;
  foreign_choices = HashTable.create 20;
  order   = mk_ref [];
  classes = HashTable.create 100;
  bflags = HashTable.create 100;
  ct_marked = HashTable.create 100;
  loaded_mods = HashTable.create 100;
  counts  = HashTable.create 100;
  suffixes = suffixes;
  fuel    = mk_ref (Options.custard_fuel ());
  chain   = mk_ref [];
  lifted  = HashTable.create 20;
  cur     = mk_ref ({ ns = []; id = "custard"; spec = None });
  cur_lid = mk_ref None;
  chainlids = mk_ref [];
  letdefs = HashTable.create 100;
  effletdefs = HashTable.create 100;
  defbinders = HashTable.create 100;
  lettys  = HashTable.create 100;
  abbrevs = HashTable.create 100;
  links   = links;
  imports = mk_ref [];
  roots   = HashTable.create 20;
  nfe     = HashTable.create 20;
  inits   = HashTable.create 100;
}

(* A name given on --custard_entry, named by --custard_main, or registered by
   a plugin with [register_root].  What the roots have in common, and the
   reason this is worth a name, is that nothing in the F* program has to
   reach them: they are live because someone said so. *)
let is_root (st:state) (l:Ident.lident) : ML bool =
  Some? (HashTable.try_find st.roots (Ident.string_of_lid l))

(* The definition currently being extracted, for diagnostics. *)
let enclosing_name (st:state) : ML string =
  match !st.cur_lid with
  | Some l -> Ident.string_of_lid l
  | None -> "the enclosing definition"

(* Section 13.6.  True when the offending name is a parameter of an enclosing
   definition that is itself a root.  That combination is what distinguishes
   "you annotated the wrong thing" from "you asked for an entry point whose
   signature has a Mono binder": the latter has no call site to specialize at
   and no source of yours to annotate, so it needs different advice. *)
let root_binder_of_enclosing (st:state) (v:S.bv) : ML bool =
  Some? (HashTable.try_find st.defbinders (show v.index)) &&
  (match !st.cur_lid with
   | Some l -> is_root st l
   | None -> false)

(* Just enough to fire the redexes that substituting a local function creates,
   and nothing else: this runs on the enclosing body, which is code, so any
   further reduction here would be reduction of the emitted program. *)
let local_inline_steps : list TcEnv.step = [
  TcEnv.AllowUnboundUniverses;
  TcEnv.Beta;
  (* The redexes may sit inside a local [let rec], and they have to be fired
     there too.  [Zeta] is on by default, and with it the normalizer ties the
     knot: it unrolls the [let rec] once at its use and rebuilds every
     recursive occurrence from the unreduced definition, so a substituted
     local function stays a closure in the copy that is actually lifted, with
     runtime type arguments (error 364; [tc_pat]'s [fail], used in its
     [check_nested_pattern], is the case that found it).  As in
     [custard_norm_steps], excluding [Zeta] together with
     [PureSubtermsWithinComputations] selects the branch that normalizes
     under the [let rec] and puts it back. *)
  TcEnv.Exclude TcEnv.Zeta;
  TcEnv.PureSubtermsWithinComputations;
]

let custard_norm_steps : list TcEnv.step = [
  TcEnv.DontUnfoldAttr [no_specialize_lid];
  TcEnv.AllowUnboundUniverses;
  TcEnv.EraseUniverses;
  TcEnv.Beta;
  TcEnv.Iota;
  (* No [Zeta].  Custard never wants a fixpoint reduced: a local [let rec] is
     lambda-lifted to a top-level definition (section 5.10) and a top-level
     one is reached through a specialization request, so unfolding one here
     only duplicates code -- and, applied to an open argument, need not
     terminate.  [FStarC.SMTEncoding.Term.termToSmt] is the case that found
     this: its inner [let rec aux'] opens with [let aux = aux (depth + 1) in],
     a partial application of the recursive knot, and each unfolding produces
     another one.  Together with [PureSubtermsWithinComputations] below,
     omitting [Zeta] selects the normalizer's "no fixpoint reduction" branch,
     which normalizes under a [let rec] and puts it back rather than tying the
     knot.  Note that beta, iota and zeta are on by default in [Cfg], so zeta
     has to be switched off with [Exclude], not merely left out. *)
  TcEnv.Exclude TcEnv.Zeta;
  (* [SafePrimops], not [Primops].  A primitive step is free to answer with a
     *value* that has no term representation: [FStarC.TypeChecker.Primops.Docs]
     implements [FStar.Pprint.arbitrary_string] natively, so
     [arbitrary_string "hi"] reduces to an embedded [document] -- a [Tm_lazy]
     whose payload is an OCaml object.  That is exactly what the normalizer is
     for when a tactic runs, and exactly wrong when the term is code to be
     emitted: there is nothing to emit for it (that module's own FIXME says as
     much about the steps it has already had to disable).  Those few steps are
     marked [unrepresentable_result] and [SafePrimops] skips them; everything
     else still folds, which is what makes an integer literal a literal and
     what lets a loop over a constant bound unroll.  A specialization *key*
     asks for plain [Primops] ([key_norm_steps]), because there the reduct is
     only ever printed. *)
  TcEnv.SafePrimops;
  TcEnv.Eager_unfolding;
  TcEnv.Inlining;
  TcEnv.PureSubtermsWithinComputations;
  TcEnv.Unascribe;
  TcEnv.Unmeta;
  TcEnv.ForExtraction;
  (* [tcmethod] inlines a class's method accessor down to the record
     projection, which [ReduceProjections] then collapses against the concrete
     dictionary: no method projector survives into the IR (section 3.4). *)
  TcEnv.UnfoldAttr [PC.tcnorm_attr; PC.tcmethod_lid];
  TcEnv.ReduceProjections;
]

let tcenv (st:state) : ML TcEnv.env = !st.env

(* -------------------------------------------------------------------- *)
(* Diagnostics                                                          *)
(* -------------------------------------------------------------------- *)

(* Every Custard error is reported with the chain of specialization requests
   that reached it: without it a failure deep inside a specialized library
   function is impossible to act on. *)
let chain_display_limit : int = 10

(* Section 32.1.  A chain entry is a specialization *key*, and a key is a term
   -- so it is as big as the term is.  Section 30.15 bounded the name Custard
   *emits* for a specialization, but not the key it reports, and the two are
   different strings: `hint_of_cty` feeds the identifier, `string_of_key`
   feeds this.  With section 30.17's fallback keying on the argument as
   written, an unreduced [Mkbundle?.b_parser] reached a diagnostic and printed
   6,425,658 characters on one line of one error block.

   The lid comes first in a key, so a prefix is the part worth keeping: it
   says which definition, and the instantiation that follows is what the rest
   of the chain is already saying. *)
let chain_entry_width : int = 200

let clip_chain_entry (s:string) : ML string =
  if String.length s <= chain_entry_width then s
  else String.substring s 0 chain_entry_width ^
       " ... (" ^ show (String.length s) ^ " chars)"

let request_chain (st:state) : ML (list Pprint.document) =
  match !st.chain with
  | [] -> []
  | c ->
    let n = List.length c in
    let shown, elided =
      if n <= chain_display_limit
      then c, []
      else List.splitAt chain_display_limit c |> fst,
           [text ("... and " ^ show (n - chain_display_limit) ^ " more.")]
    in
    [text "Reached through:"] @
    (shown |> List.map (fun s -> Pprint.doc_of_string ("  " ^ clip_chain_entry s))) @
    elided

let custard_error (#a:Type) (st:state) (code:E.error_code) (msg:list Pprint.document) : ML a =
  E.raise_error0 code (msg @ request_chain st)

(* The same, for a diagnostic the compile survives.  The request chain is what
   makes either of them usable: a name on its own says nothing about which
   call site asked for it. *)
let custard_warning (st:state) (code:E.error_code) (msg:list Pprint.document) : ML unit =
  E.log_issue0 code (msg @ request_chain st)

(* Section 13.7.  [plugin_embedding #t] is compiled to the embedding of [t]
   that [RegEmb] builds, which is the only place that knows how; [RegEmb]
   depends on this module, so it is reached through a hook the driver sets. *)
let plugin_embedding_lid : Ident.lident =
  PC.p2l ["FStarC"; "Syntax"; "Embeddings"; "Base"; "plugin_embedding"]

let embedding_hook : ref (state -> term -> ML expr) =
  mk_ref (fun (st:state) (_:term) ->
    custard_error st E.Error_CustardUnrepresentableValue [
      text "Custard: plugin_embedding is not available in this extraction." ])

(* Every normalization Custard performs runs under a step budget.

   Custard reduces terms nobody wrote for it: a specialization key has to be a
   normal form, so [key_norm_steps] is the most aggressive reduction in the
   pipeline, and it is applied to whatever value happens to reach a [Mono]
   binder.  Reduction does not have to terminate -- with [zeta] on, which is
   the default, a recursive definition can be unfolded without bound -- and
   there is no way to know in advance that a given argument is safe.

   The failure mode this replaces is the worst kind: not a wrong answer or a
   rejection, but a compiler that never finishes and never says why.  With the
   budget the same program gets a fatal error naming the definition being
   specialized and the chain that reached it, which is the information needed
   to either fix the definition or raise the limit. *)
(* A key can be megabytes long; the first few hundred characters are what a
   reader needs and the rest is noise in a terminal. *)
let truncate_msg (s:string) : ML string =
  if String.length s <= 600 then s
  else String.substring s 0 600 ^ " ... (" ^ show (String.length s) ^ " chars)"

(* The extractor works on *open* terms almost everywhere: a definition body is
   entered with its binders opened, and every lambda, [let] and match branch
   underneath opens more.  The environment it carries around, on the other
   hand, is the top-level one, in which none of those variables exist.

   That is usually harmless, because normalization does not look a bound
   variable up -- it is already a [Tm_bvar]-free name carrying its own sort.
   It stops being harmless the moment normalization has to *typecheck*
   something: reifying an effectful application computes the universe of the
   result type, and if that type is one of the opened binders the lookup fails
   with "Variable 'a not found", from inside the normalizer, with no useful
   position.  ([Tac 'b] in [FStar.Tactics.Util.map] and [Tac 'a] in
   [FStar.Tactics.V2.Derived.trytac] are the two smallest examples.)

   Rather than thread a precise environment through every function -- which
   means an extra parameter on the whole of [expr_of_term] and [ty_of_typ],
   and a new way to get it wrong at each new recursive call -- we recover the
   binders from the term itself.  A name that occurs free in what we are about
   to normalize is exactly a name the normalizer may need, it carries its own
   sort, and pushing it can shadow nothing, since names are unique after
   opening.  The sorts may mention each other, so they go in creation order:
   indices are handed out by a global counter, so ascending index is a
   topological order on any set of names that arose from opening one term. *)
let with_free_names (env:TcEnv.env) (bvs:list bv) : ML TcEnv.env =
  Prof.timed "env" (fun () ->
    TcEnv.push_bvs env
      (List.sortWith (fun (a:bv) (b:bv) -> a.index - b.index) bvs))

let env_for_term (env:TcEnv.env) (t:term) : ML TcEnv.env =
  with_free_names env (elems (Free.names t))

let env_for_comp (env:TcEnv.env) (c:comp) : ML TcEnv.env =
  with_free_names env (elems (Free.names_comp c))

(* [Effects.maybe_reify] in [env_for_term env t], which is only computed when
   [l] is reifiable: most code is in a non-reifiable effect, and [t] is often
   a whole definition, whose free names are not free to find. *)
let reify_in (env:TcEnv.env) (t:term) (l:Ident.lident) : ML term =
  if Effects.is_reifiable env l then Effects.maybe_reify (env_for_term env t) t l
  else t

let norm_bounded_in (st:state) (env:TcEnv.env) (what:string)
                    (steps:list TcEnv.step) (t:term) : ML term =
  try let env = env_for_term env t in
      Prof.timed "norm" (fun () ->
        N.with_budget (Options.custard_norm_budget ())
                      (fun () -> N.normalize steps env t))
  with
  | N.Budget_exceeded ->
    custard_error st E.Error_CustardFuelExhausted [
      text ("Custard exceeded --custard_norm_budget (" ^
            show (Options.custard_norm_budget ()) ^
            " reduction steps) while normalizing " ^ what ^ ".");
      text "Reduction of an argument to a monomorphized binder need not terminate: a recursive definition reachable from it may unfold without bound. Either avoid specializing on this value, or raise --custard_norm_budget if the term is merely large.";
      (* Section 63.4.  Raising it is the right answer for a large term and
         the wrong one for a diverging term, and the default is where it is
         because of the second: a deeply recursive divergence overflows the
         normalizer's stack somewhere past 10^8 steps, and an overflow is not
         a diagnostic.  Saying so here is the difference between a reader who
         raises the flag once and one who raises it until the compiler stops
         producing errors at all. *)
      text "Raising it is safe for a term that is merely large.  It is not a \
            way to compile a term that truly diverges: past roughly 10^8 \
            steps a deeply recursive reduction exhausts the normalizer's \
            stack, and that is reported as a crash rather than as this \
            error.";
      (* The term *as written* is what identifies the culprit.  The normalized
         one does not exist -- that is the failure -- and the request chain
         names the callee but not which of its arguments was written how. *)
      text ("The term being normalized, before reduction, was: " ^
            truncate_msg (FStarC.Syntax.Print.term_to_string' (TcEnv.dsenv (tcenv st)) t))
    ]

let norm_bounded (st:state) (what:string) (steps:list TcEnv.step) (t:term) : ML term =
  norm_bounded_in st (tcenv st) what steps t

(* Section 30.6.  The same, for a reduction that is an *optimization*: it
   recovers precision a fallback would otherwise lose, so exhausting the
   budget must degrade to that fallback rather than fail the compile.  The
   projection of section 30.5 needs [Zeta] to see through a recursive builder,
   and [Zeta] is exactly what makes a budget overrun possible; without this,
   turning it on would convert programs that compile today -- with an [any] in
   a place they never used -- into a hard error 365. *)
let norm_optional_in (env:TcEnv.env) (steps:list TcEnv.step) (t:term)
  : ML (option term) =
  try Some (Prof.timed "norm" (fun () ->
              N.with_budget (Options.custard_norm_budget ())
                            (fun () -> N.normalize steps (env_for_term env t) t)))
  with
  | N.Budget_exceeded -> None

let norm_optional (st:state) (steps:list TcEnv.step) (t:term) : ML (option term) =
  norm_optional_in (tcenv st) steps t

(* The same, for a term that came out of a [Visit] traversal rather than out of
   an opening.  [Visit.visit_term] does not open binders, so a subterm it hands
   back may carry loose de Bruijn indices, and the normalizer reports that as
   [Failure "Failed to find x"] rather than as an error it could be asked
   about.  [CheckLN.is_ln] is the guard, but it is an *approximation* -- it
   says nothing about the parts of the syntax it does not descend into -- and
   a guard that is occasionally wrong must not be the difference between a
   compile and a crash.  Every caller here is an optimization whose failure
   mode is to leave the term as it was, so an escaped index degrades to the
   same answer as a budget overrun. *)
let norm_optional_open (st:state) (steps:list TcEnv.step) (t:term)
  : ML (option term) =
  try norm_optional st steps t
  with Failure _ -> None

(* Whether [l] is bound by a [Sig_let], the only thing [UnfoldOnly [l]] can
   unfold.  The unfold-and-rescan walks (sections 88 and 109) check this
   before calling the normalizer: their usual head is an inductive or an
   assumed type, for which the call would build a config and reduce the term
   only to change nothing. *)
let has_definition (st:state) (l:Ident.lid) : ML bool =
  match TcEnv.lookup_qname (tcenv st) l with
  | Some (Inr ({sigel = Sig_let _}, _), _) -> true
  | _ -> false

(* Whether [l] is a type abbreviation or type-level function: a [Sig_let]
   whose type is an arity.  Only these can hide a representation rule from
   the walks of sections 88 and 109.  Unfolding a value definition instead
   (a typeclass dictionary builder, say) cannot reveal one that its arguments
   do not already show, and each unfolding re-normalizes the whole term and
   walks the result, which on large dictionaries is the dominant cost of
   extraction. *)
let has_type_definition (st:state) (l:Ident.lid) : ML bool =
  match TcEnv.lookup_qname (tcenv st) l with
  | Some (Inr ({sigel = Sig_let {lbs = (_, lbs)}}, _), _) ->
    lbs |> List.existsb (fun lb ->
      (match lb.lbname with
       | Inr fv -> Ident.lid_equals (S.lid_of_fv fv) l
       | Inl _ -> false) &&
      Mono.is_arity (tcenv st) lb.lbtyp)
  | _ -> false

(* Section 31.  [@@normalize_for_extraction steps] says: reduce this
   definition with exactly these steps before compiling it.  The ML pipeline
   honours it in {!FStarC.Extraction.ML.Modul.extract_sig_let}, and EverParse
   puts it on every definition its CDDL tool generates -- which is why the
   krml backend never meets [validate_typ'] at all, and Custard did.

   Custard has its own front end, so it has to honour it itself, and there is
   no reason not to: the attribute is a *statement by the programmer* about
   which definitions must unfold, and rules 4b/4c exist to guess at that in
   its absence.  Where it is written, guessing is not needed.

   The steps are normalized first, exactly as the ML pipeline does, so that a
   program may write [normalize_for_extraction (nbe :: my_steps)] instead of
   a literal list at every use. *)
let nfe_steps (st:state) (se:sigelt) : ML (option (list TcEnv.step)) =
  match U.extract_attr' PC.normalize_for_extraction_lid se.sigattrs with
  | None -> None
  | Some (_, (steps, Q_Explicit) :: _) ->
    let steps = N.normalize [TcEnv.UnfoldUntil delta_constant; TcEnv.Zeta;
                             TcEnv.Iota; TcEnv.Primops]
                            (tcenv st) steps in
    (match PO.try_unembed_simple #(list NormSteps.norm_step) steps with
     | Some steps -> Some (Cfg.translate_norm_steps steps)
     | None ->
       E.log_issue se E.Warning_UnrecognizedAttribute
         (BU.fmt1 "Ill-formed application of 'normalize_for_extraction': normalization steps '%s' could not be interpreted" (show steps));
       None)
  | Some _ ->
    E.log_issue se E.Warning_UnrecognizedAttribute
      "Ill-formed application of 'normalize_for_extraction'";
    None

let fixup_normalize_for_extraction (st:state) (se:sigelt) : ML sigelt =
  match se.sigel with
  | Sig_let {lids; lbs=(is_rec, lbs)} when Some? (U.extract_attr' PC.normalize_for_extraction_lid se.sigattrs) ->
    let key = show lids in
    (match HashTable.try_find st.nfe key with
     | Some se -> se
     | None ->
       let se =
         match nfe_steps st se with
         | None -> se
         | Some steps ->
           (* [erase_erasable_args] is what the ML pipeline sets, and it is
              what makes the reduction affordable: a proof argument is not
              reduced, only dropped. *)
           let env = { tcenv st with TcEnv.erase_erasable_args = true } in
           let norm_type = U.has_attribute se.sigattrs PC.normalize_for_extraction_type_lid in
           let one lb =
             let what = "the definition of " ^ show lb.lbname ^
                        ", as [@@normalize_for_extraction] asks" in
             let lbdef = norm_bounded_in st env what steps lb.lbdef in
             let lbtyp = if norm_type
                         then norm_bounded_in st env (what ^ " (its type)") steps lb.lbtyp
                         else lb.lbtyp in
             { lb with lbdef; lbtyp } in
           { se with sigel = Sig_let {lids; lbs=(is_rec, List.map one lbs)} } in
       HashTable.add st.nfe key se;
       se)
  | _ -> se

(* Section 30.8.  A match that takes apart a constructor storing a type --
   [Mkbundle : (b_impl_type: Type0) -> (b_dflt: b_impl_type) -> bundle] -- has
   to fire at specialization time, because afterwards the field is a variable
   and a variable standing for a type is what error 364 reports.

   These are the names whose unfolding would let such a match fire: the head of
   every scrutinee that is taken apart by one.  Collected rather than assumed,
   because the alternative -- unfolding everything, or turning [Zeta] on
   globally -- is what {!custard_norm_steps} spends a paragraph explaining
   Custard must not do.  Here the set is small, known, and derived from the
   very shape that needs it. *)
let type_matched_heads (env:TcEnv.env) (t:term) : ML (list Ident.lident) =
  let acc : ref (list Ident.lident) = mk_ref [] in
  let _ = Visit.visit_term false (fun t ->
    (match (SS.compress t).n with
     | Tm_match {scrutinee; brs} ->
       let binds_type =
         brs |> List.existsb (fun (p, _, _) ->
                  match p.v with
                  | Pat_cons (fv, _, _) -> Mono.ctor_stores_type env (S.lid_of_fv fv)
                  | _ -> false) in
       if binds_type
       then (let h, _ = U.head_and_args_full scrutinee in
             match (U.un_uinst (SS.compress h)).n with
             | Tm_fvar fv -> acc := S.lid_of_fv fv :: !acc
             | _ -> ())
     | _ -> ());
    t) t in
  !acc

(* -------------------------------------------------------------------- *)
(* Loading                                                              *)
(* -------------------------------------------------------------------- *)

(* A definition may live in a module the driver never loaded; pull it in.  This
   is the on-demand part of section 4.1. *)
let ensure_lid_available (st:state) (l:Ident.lident) : ML unit =
  let m = Ident.nsstr l in
  if m <> "" && None? (HashTable.try_find st.loaded_mods m) then begin
    if not (Loader.module_is_loaded st.deps (tcenv st) m) then
      st.env := Prof.timed "load" (fun () -> Loader.ensure_loaded st.deps (tcenv st) m);
    HashTable.add st.loaded_mods m ()
  end

(* Section 30.11.  Which of a definition's names have to be known at extraction
   time because something marked [@@custard_compile_time] is applied to them.

   §30.10 makes the evaluation opt-in but says nothing about how the argument
   comes to be a constant, and in EverParse it does not, by itself.
   [CDDL.Pulse.AST.Literal.impl_literal] destructures a literal and hands the
   string it finds to the marked function; the string is a pattern variable,
   so the application depends on a runtime name and error 372 fires.  The
   binder it came from has to be [Mono], and asking the author to write that
   is the annotation treadmill rule 4b exists to end.

   Two sources, both over-approximations, and deliberately so -- a demand that
   is met by a binder which did not need it costs a specialization, while one
   that is missed costs the extraction:

   - the free names of a marked application are needed, since they are exactly
     what stops it from reducing;
   - if a marked application occurs inside a *branch*, the scrutinee's names
     are needed too, because knowing the argument means first knowing which
     branch is taken.  This is also why the branch is not opened: a pattern
     variable is a de Bruijn index there, so it has no name to collect, and the
     scrutinee is the thing that can be specialized on anyway.

   Rule 5's fixpoint in [Mono.classify] then carries the demand to any binder
   these depend on, and §3.1 rule 5 at the call sites carries it up the chain,
   which is what keeps this from being one annotation per level. *)
let compile_time_demanded (st:state) (t:term) : ML (list int) =
  let is_marked_app (t:term) : ML bool =
    let hd, _ = U.head_and_args_full t in
    match (U.un_uinst (SS.compress hd)).n with
    | Tm_fvar fv ->
      let l = S.lid_of_fv fv in
      let key = Ident.string_of_lid l in
      (match HashTable.try_find st.ct_marked key with
       | Some b -> b
       | None ->
         ensure_lid_available st l;
         let b = TcEnv.fv_has_attr (tcenv st) fv PC.custard_compile_time_attr in
         HashTable.add st.ct_marked key b;
         b)
    | _ -> false in
  let contains_marked (t:term) : ML bool =
    let found = mk_ref false in
    let _ = Visit.visit_term false (fun t ->
      (if not !found && is_marked_app t then found := true); t) t in
    !found in
  (* The answer is a list of binder *positions*, not of names: the caller
     classifies the binders of the declaration's arrow, which are opened
     separately from the lambda's and so are different [bv]s for the same
     parameter.  Opening the lambda here is also what turns its binders into
     [Tm_name]s that [Free.names] can see at all. *)
  (* Nearly no definition applies a marked function, and the scan below
     re-walks every branch of every match, so check for one first. *)
  if not (contains_marked t) then [] else
  let bs, body, _ = U.abs_formals t in
  let acc : ref (list bv) = mk_ref [] in
  let add (t:term) : ML unit = acc := FlatSet.elems (Free.names t) @ !acc in
  let _ = Visit.visit_term false (fun t ->
    (match (SS.compress t).n with
     | Tm_app _ -> if is_marked_app t then add t
     | Tm_match {scrutinee; brs} ->
       if brs |> List.existsb (fun (_, _, e) -> contains_marked e)
       then add scrutinee
     | _ -> ());
    t) body in
  let names = !acc in
  bs |> List.mapi (fun i (b:S.binder) ->
          if names |> List.existsb (fun v -> bv_eq v b.binder_bv)
          then [i] else [])
     |> List.flatten

(* -------------------------------------------------------------------- *)
(* Section 34.2: recognized attributes in unrecognized positions         *)
(* -------------------------------------------------------------------- *)

(* The set of attributes Custard reads is closed and small, and each one is
   read in exactly one kind of position.  Written anywhere else it can never
   do anything -- but silence is indistinguishable from having configured
   something, which is how [@@@monomorphize] on a Pulse [fn] binder went
   unnoticed for a round (section 33.3).  That case was a bug and is fixed;
   this is the class of case that is not a bug and is still worth reporting.

   The general form of the question -- "was this attribute read?" -- is a bit
   that would have to be set at every point of reading, which is more
   invasive.  The position is decidable here and now, and covers the mistakes
   a reader actually makes: the attribute is on the declaration when it
   belongs on a binder, or on a binder when it belongs on the declaration. *)

(* Attributes that name a *definition*.  A binder is not one. *)
let decl_only_attrs : list (Ident.lident & string) = [
  PC.custard_extern_attr,          "custard_extern";
  PC.custard_c_header_attr,        "custard_c_header";
  PC.custard_declare_in_c_header_attr, "custard_declare_in_c_header";
  PC.custard_opaque_attr,          "custard_opaque";
  PC.custard_no_unfold_attr,       "custard_no_unfold";
  PC.custard_no_monomorphize_attr, "custard_no_monomorphize";
  PC.custard_compile_time_attr,    "custard_compile_time";
  PC.custard_c_static_assert_attr, "custard_c_static_assert";
  PC.custard_float_attr,           "custard_float";
  PC.custard_boxed_fields_attr,    "custard_boxed_fields";
  PC.cherry_boxed_attr,            "cherry_boxed";
  PC.custard_inline_attr,          "custard_inline";
]

(* Attributes that describe one *field* of a constructor. *)
let field_only_attrs : list (Ident.lident & string) = [
  PC.custard_inline_field_attr, "custard_inline_field";
]

let has_attr (a:Ident.lident) (attrs:list term) : ML bool =
  Some? (U.get_attribute a attrs)

(* Section 45.2.  [FStar.Attributes]'s C decorations, forwarded to the flags
   both printers already honour.

   These are attributes F* has had for as long as karamel has, and the ML
   extractor reads them (FStarC.Extraction.ML.Modul.extract_meta) and karamel
   forwards them.  Custard had the flags and the printing and no way at all to
   ask for either from source: the only route was [B.lift_named] from a rule
   plugin, which for a program with 654 [__global__] kernels means a rule per
   kernel rather than one line per definition.

   Custard does not read the strings.  They are text for the C compiler, and
   what they mean is a question about the target, not about F*. *)
let c_decoration_flags (attrs:list term) : ML (list flag) =
  (* F* records a definition's attributes on the sigelt *and* on the
     letbinding, and both have to be read, because which of the two a
     particular attribute lands on is not stable.  So the same decoration
     arrives twice and would be emitted twice -- two [__global__]s is not a
     redeclaration error, it is a syntax error.  Order is preserved, since
     multiple prologues accumulate and the author's order is the only one
     that means anything. *)
  let seen : HashTable.t string bool = HashTable.create 8 in
  let fresh (k:string) : ML bool =
    if Some? (HashTable.try_find seen k) then false
    else (HashTable.add seen k true; true) in
  attrs |> List.collect (fun a ->
    let a = SS.compress a in
    let head, args = U.head_and_args_full a in
    match (SS.compress head).n, args with
    | Tm_fvar fv, [({ n = Tm_constant (Const_string (str, _)) }, _)] ->
      let nm = Ident.string_of_lid (S.lid_of_fv fv) in
      if not (fresh (nm ^ "\u0000" ^ str)) then [] else
      (match nm with
       | "FStar.Attributes.Comment" -> [Comment str]
       | "FStar.Attributes.CPrologue" -> [Prologue str]
       | "FStar.Attributes.CEpilogue" -> [Epilogue str]
       | "FStar.Attributes.custard_c_closure_prologue" -> [ClosurePrologue str]
       | "FStar.Attributes.custard_c_closure_guard" -> [ClosureGuard str]
       | "FStar.Attributes.custard_c_ifdef" -> [IfDef str]
       | _ -> [])
    | Tm_fvar fv, [] ->
      let nm = Ident.string_of_lid (S.lid_of_fv fv) in
      if not (fresh nm) then [] else
      (match nm with
       | "FStar.Attributes.CInline" -> [CInline]
       (* Section 68.  karamel's attribute, read the same way, because a
          consumer that already marks its protocol constants for one pipeline
          should not have to mark them again for the other. *)
       | "FStar.Attributes.CMacro" -> [CMacro]
       | "FStar.Attributes.CIfDef" -> [CIfDef]
       | _ -> [])
    | _ -> [])

(* Section 130.  [@@PpxDerivingYoJson], read off a *type*.

   The attribute is one F* has had for as long as the ML extractor has, and
   that extractor turns it into a [[@@deriving yojson]] item attribute on the
   OCaml type declaration it emits (FStarC.Extraction.ML.Modul.extract_meta).
   Custard emits the same declaration and had no way to ask for the same
   attribute, so a module that is serialized through ppx_deriving_yojson --
   the compiler's own [FStarC.Ident] and [FStarC.Const] among them -- could
   not be compiled by Custard at all.

   Custard does not read the string and does not generate any of the
   functions: what [yojson] means is a question for the preprocessor the
   generated [.ml] is fed to.  Only the OCaml backend prints it; see
   {!FStarC.Custard.PrintOCaml.print_decl}. *)
let deriving_flags (attrs:list term) : ML (list flag) =
  (* Both routes -- the sigelt's attributes and the letbinding's -- are read,
     for the reason [c_decoration_flags] gives, so the same attribute arrives
     twice and two [[@@deriving yojson]]s would be a duplicate-definition
     error out of the ppx rather than a no-op. *)
  let seen : HashTable.t string bool = HashTable.create 4 in
  attrs |> List.collect (fun a ->
    let head, args = U.head_and_args_full (SS.compress a) in
    match (SS.compress head).n, args with
    | Tm_fvar fv, [] ->
      let nm = Ident.string_of_lid (S.lid_of_fv fv) in
      if Some? (HashTable.try_find seen nm) then [] else
      (HashTable.add seen nm true;
       match nm with
       | "FStar.Attributes.PpxDerivingYoJson" -> [Deriving "yojson"]
       | _ -> [])
    | _ -> [])

(* The attributes of the declaration [l] stands for.  F* records a
   definition's attributes on the sigelt *and* on the letbinding, and which of
   the two a particular attribute lands on is not stable, so both are read --
   the same argument [c_decoration_flags] makes, and the same reason
   [deriving_flags] deduplicates. *)
let source_attrs (se:sigelt) (l:Ident.lident) : ML (list term) =
  (* A projector, a discriminator and a constructor are *generated from* the
     type declaration, and F* copies the type's attributes onto each of them.
     So the attribute is here too, and reading it here would report [point]'s
     [@@PpxDerivingYoJson] once per field as an attribute written on a value.
     It is not where the author wrote it. *)
  if se.sigquals |> List.existsb (fun q -> Projector? q || Discriminator? q)
     || Sig_datacon? se.sigel
  then []
  else
  se.sigattrs @
  (match se.sigel with
   | Sig_let {lbs=(_, lbs)} ->
     lbs |> List.collect (fun lb ->
       match lb.lbname with
       | Inr fv when Ident.lid_equals (S.lid_of_fv fv) l -> lb.lbattrs
       | _ -> [])
   | _ -> [])

(* Reported once per declaration rather than once per request: a definition is
   extracted once per specialization key, and an attribute written in the
   wrong place is a property of the source, not of a call site. *)
let deriving_reported : HashTable.t string bool = HashTable.create 8

let with_deriving (l:Ident.lident) (fs : list flag) (d:decl) : ML decl =
  if Nil? fs then d else
  let complain (why:string) : ML unit =
    let key = Ident.string_of_lid l in
    if Some? (HashTable.try_find deriving_reported key) then () else begin
      HashTable.add deriving_reported key true;
      E.log_issue0 E.Warning_CustardIneffectiveAttribute [
        text ("[@@PpxDerivingYoJson] on " ^ key ^ " has no effect.");
        text why;
        text "It asks a ppx to generate converters from the type's \
              definition, so it goes on a type Custard emits a definition \
              for." ]
    end in
  match d with
  | DType t when TAbstract? t.dt_body ->
    complain "Custard emits no definition for this type -- it is external, \
              realized or merely declared -- so the generated OCaml has \
              nothing for a ppx to read.";
    d
  | DType t when has_flag t.dt_flags Erased ->
    complain "The type is erased: it has no representation at all in the \
              generated OCaml, so no declaration is emitted to carry the \
              attribute.";
    d
  | DType t ->
    let fresh = fs |> List.filter (fun f -> not (has_flag t.dt_flags f)) in
    DType { t with dt_flags = t.dt_flags @ fresh }
  | _ ->
    complain "Custard reads this attribute off a type declaration, never off \
              a value, so nothing consults it here.";
    d

(* Where each attribute does belong, for the second sentence of the message. *)
let attr_home (nm:string) : string =
  match nm with
  | "custard_extern" ->
    "It replaces a definition by a reference to a hand-written one, so it \
     goes on the [assume val] or [let] whose name the target realizes."
  | "custard_c_header" ->
    "It names the C header that declares an external symbol, so it goes \
     beside the [@@custard_extern] it configures."
  | "custard_declare_in_c_header" ->
    "It exports an external function's prototype to the generated C header, \
     so it goes on an [assume val] function or an interface-only [val]."
  | "custard_opaque" ->
    "It fixes a *type's* representation elsewhere, so it goes on the type."
  | "custard_no_unfold" ->
    "It preserves a type abbreviation during extraction, so it goes on \
     the abbreviation's declaration."
  | "custard_no_monomorphize" ->
    "It says that a type class is not a compile-time dictionary, so it goes \
     on the class."
  | "custard_compile_time" ->
    "It says that applications of a *definition* are to be evaluated during \
     extraction, so it goes on that definition."
  | "custard_c_static_assert" ->
    "It asks for a lemma's statement to be checked by the C compiler, so it \
     goes on that lemma."
  | "custard_float" ->
    "It says that an abstract *type* is a floating-point format, so it goes \
     on that type -- conventionally the [t] of the module that declares the \
     arithmetic for it."
  | "custard_inline_field" ->
    "It asks for one field of a constructor to be stored by value, so it \
     goes on that field."
  | "custard_boxed_fields" ->
    "It keeps the fields of a *type's* constructors boxed, so it goes on \
     that type."
  | "custard_inline" ->
    "It asks for every call of a *definition* to be inlined, so it goes on \
     that definition."
  | "cherry_boxed" ->
    "It makes a *type* a counted heap cell under Cherry, so it goes on that \
     type."
  | _ -> ""

let report_attr (nm:string) (site:string) (why:string) : ML unit =
  E.log_issue0 E.Warning_CustardIneffectiveAttribute [
    text ("[@@" ^ nm ^ "] on " ^ site ^ " has no effect.");
    text why;
    text (attr_home nm) ]

let with_c_header_declaration (l:Ident.lident) (se:sigelt) (d:decl) : ML decl =
  let backend = Options.codegen_name () in
  if (backend <> "C" && backend <> "Cherry") ||
     not (has_attr PC.custard_declare_in_c_header_attr (source_attrs se l))
  then d
  else
    let complain (why:string) : ML decl =
      report_attr "custard_declare_in_c_header"
        ("the declaration " ^ Ident.string_of_lid l) why;
      d in
    match se.sigel, d with
    | Sig_declare_typ _, DExternal x when TArrow? x.dx_ty ->
      if Some? x.dx_header then
        complain "The prototype is supplied by an external header, so \
                  Custard emits no declaration of its own to move."
      else DExternal { x with dx_flags = DeclareInCHeader :: x.dx_flags }
    | _ ->
      complain "This is not an external function declaration: Custard \
                cannot move its prototype to the header."

(* Cherry's [[@@@cherry_owned]] and [[@@@cherry_borrowed]] (cherry.md,
   "Calling convention") on a list of value binders, by position. *)
let cherry_mode_flags (bs:binders) : ML (list flag) =
  let modes = bs |> List.map (fun (b:S.binder) ->
    let o = U.has_attribute b.binder_attrs PC.cherry_owned_attr in
    let br = U.has_attribute b.binder_attrs PC.cherry_borrowed_attr in
    if o && br then begin
      report_attr "cherry_owned" ("the parameter " ^ Ident.string_of_id b.binder_bv.ppname)
        "It also has [@@@cherry_borrowed], and a parameter cannot be both: \
         both are ignored.";
      None
    end
    else if o then Some true else if br then Some false else None) in
  if List.existsb Some? modes then [CherryMode modes] else []

(* The binders of a declaration, from both routes: section 19.4's argument
   that the lambda and the arrow each know something the other does not
   applies here too, and an attribute written on either should be seen.  The
   two are merged *positionally* rather than concatenated, or an attribute
   present in both -- which is the ordinary case, since the two lists describe
   the same parameters -- would be reported twice. *)
let attributed_binders (se:sigelt) (l:Ident.lident) : ML (list S.binder) =
  let merge (bs_t : list S.binder) (bs_d : list S.binder) : ML (list S.binder) =
    let at (bs : list S.binder) (i:int) : ML (option S.binder) =
      if i < List.length bs then Some (List.nth bs i) else None in
    let n = if List.length bs_t > List.length bs_d
            then List.length bs_t else List.length bs_d in
    let rec go (i:int) : ML (list S.binder) =
      if i >= n then []
      else
        let b =
          match at bs_t i, at bs_d i with
          | Some b, None
          | None, Some b -> b
          | Some b, Some c ->
            { b with binder_attrs =
                b.binder_attrs
                @ (c.binder_attrs |> List.filter (fun a ->
                     not (b.binder_attrs |> List.existsb (U.term_eq a)))) }
          | None, None -> failwith "unreachable" in
        b :: go (i + 1) in
    go 0 in
  match se.sigel with
  | Sig_let {lbs=(_, lbs)} ->
    (match lbs |> List.tryFind (fun lb ->
             match lb.lbname with
             | Inr fv -> Ident.lid_equals (S.lid_of_fv fv) l
             | Inl _ -> false) with
     | Some lb ->
       let bs_t, _ = U.arrow_formals lb.lbtyp in
       let bs_d, _, _ = U.abs_formals lb.lbdef in
       merge bs_t bs_d
     | None -> [])
  | Sig_declare_typ {t} -> fst (U.arrow_formals t)
  | _ -> []

(* [name] describes the binder for the message; [kind] the sort of thing it
   binds ("a parameter", "a field"). *)
let check_binder_attrs (kind:string) (owner:string) (b:S.binder) : ML unit =
  decl_only_attrs |> List.iter (fun (a, nm) ->
    if has_attr a b.binder_attrs
    then report_attr nm (kind ^ " " ^ Ident.string_of_id b.binder_bv.ppname
                         ^ " of " ^ owner)
           "Custard reads this attribute off a declaration, never off a \
            binder, so nothing consults it here.")

let check_decl_attrs (l:Ident.lident) (se:sigelt) : ML unit =
  let owner = Ident.string_of_lid l in
  let attrs = se.sigattrs in
  field_only_attrs |> List.iter (fun (a, nm) ->
    if has_attr a attrs
    then report_attr nm ("the declaration " ^ owner)
           "Custard reads this attribute off a constructor field, never off \
            a declaration, so nothing consults it here.");
  (* [@@custard_c_header] configures [@@custard_extern] and means nothing on
     its own: the rule that reads the header is built only when the extern
     rule fires. *)
  if has_attr PC.custard_c_header_attr attrs
     && not (has_attr PC.custard_extern_attr attrs)
  then report_attr "custard_c_header" ("the declaration " ^ owner)
         "The header is read only while building the rule that \
          [@@custard_extern] asks for, and this declaration has no \
          [@@custard_extern].";
  attributed_binders se l |> List.iter (check_binder_attrs "the parameter" owner)

let no_unfold_reported : HashTable.t string bool = HashTable.create 8

let with_no_unfold_attribute (l:Ident.lident) (se:sigelt) (d:decl) : ML decl =
  if not (has_attr PC.custard_no_unfold_attr (source_attrs se l)) then d else
  match d with
  | DType t when TAbbrev? t.dt_body ->
    DType { t with dt_flags = NoUnfold :: t.dt_flags }
  | _ ->
    let key = Ident.string_of_lid l in
    if not (Some? (HashTable.try_find no_unfold_reported key)) then begin
      HashTable.add no_unfold_reported key true;
      report_attr "custard_no_unfold" ("the declaration " ^ key)
        "This declaration is not a type abbreviation, so there is no \
         abbreviation to preserve."
    end;
    d

(* Every consultation of a declaration's type goes through here.  Looking a
   lid up in an environment that has not loaded its module yet does not fail
   loudly: it returns [None], and every caller's fallback -- do not erase, do
   not filter, assume the worst -- is silently wrong rather than merely
   conservative.  A type constructor whose kind cannot be read keeps its
   dictionary arguments as if they were type arguments, which is how
   [writer<list _, monoid_list _, unit>] came about.  Whether the module is
   loaded depends only on what has been extracted *before*, so the same
   definition would come out differently depending on the order requests
   happened to arrive in. *)
let lookup_lid_typ (st:state) (l:Ident.lident) : ML (option ((universes & typ) & Range.range)) =
  ensure_lid_available st l;
  Prof.timed "lookup" (fun () -> TcEnv.try_lookup_lid (tcenv st) l)

(* Section 8.3.  A [FStar.Stubs.*] declaration is not a definition of
   anything: it is ulib restating, for metaprograms, something the compiler
   already declares under its [FStarC.*] name.  The two declarations mangle to
   one OCaml name, so compiling both would put two definitions of the same
   type in the same file -- and worse, the stub's phrasing drags in the
   realizations it is written against, which are themselves abbreviations back
   into the module the stub belongs to, so the file ends up depending on
   itself.  That is not a shape OCaml can compile at all.

   So a request for a stub is answered with the compiler's own declaration
   whenever there is one to answer it with.  When there is not -- the stub is
   of something whose only implementation is hand-written OCaml, which is what
   [FStar.Stubs.Tactics.V2.Builtins] and [FStar.Stubs.Reflection.Types] are --
   the rewritten module has no checked file, the stub stands, and
   {!Builtins.realized_modules} claims it in the usual way.

   The ML pipeline does not have to decide this: it extracts ulib with
   [--extract -FStar.Stubs] and the compiler separately, so the question never
   comes up in one program. *)
let unstub_lid (st:state) (l:Ident.lident) : ML Ident.lident =
  let ns = List.map Ident.string_of_id (Ident.ns_of_lid l) in
  match Builtins.fstarc_mirror_of ns with
  | Some ns' ->
    (* The two spellings already share a name (see {!name_of_lid}); this makes
       them share a key, so a linked compiler unit answers both. *)
    let l' = Ident.lid_of_path (ns' @ [Ident.string_of_id (Ident.ident_of_lid l)])
                               (Ident.range_of_lid l) in
    ensure_lid_available st l';
    if Some? (TcEnv.lookup_qname (tcenv st) l') then l' else l
  | None ->
  if not (Builtins.is_stub_module ns) then l
  else
    (* A stub whose counterpart moved module is resolved from the table
       rather than from the namespace rewrite.  The rest of the function is
       the same either way, so that a name we fail to resolve still falls
       back to the stub. *)
    let ns, nm =
      match List.tryFind (fun (a, _) -> a = Ident.string_of_lid l)
                         Builtins.stub_aliases with
      | Some (_, b) ->
        let p = String.split ['.'] b in
        List.init p, List.last p
      | None ->
        Builtins.no_fstar_stubs ns, Ident.string_of_id (Ident.ident_of_lid l) in
    let m = String.concat "." ns in
    if not (Loader.module_is_loaded st.deps (tcenv st) m
            || Cons? (Loader.candidate_files st.deps m))
    then l
    else
      let l' = Ident.lid_of_path (ns @ [nm]) (Ident.range_of_lid l) in
      ensure_lid_available st l';
      if Some? (TcEnv.lookup_qname (tcenv st) l') then l' else l

(* -------------------------------------------------------------------- *)
(* Names                                                                *)
(* -------------------------------------------------------------------- *)

(* Section 8.3: [no_fstar_stubs] is applied here, at the one place an F* lid
   becomes a Custard name, so that nothing downstream -- the realization
   tables, output splitting, the linker -- has to know the [FStar.Stubs.*]
   spelling exists.  By the time a lid gets here it has usually been through
   {!unstub_lid} as well, and the rewrite is a no-op; it stays because the
   stubs Custard does *not* resolve away still have to be named. *)
let name_of_lid (l:Ident.lident) : ML name = {
  ns   = Builtins.no_fstar_stubs (List.map Ident.string_of_id (Ident.ns_of_lid l));
  id   = Ident.string_of_id (Ident.ident_of_lid l);
  spec = None;
}

let name_of_bv (b:bv) : ML string =
  uniq (Ident.string_of_id b.ppname) b.index

(* Section 31.4.  [FStar.Attributes.rename_let] on a local [let] asks for the
   binder to carry a chosen name into the generated code.  The ML extractor
   implements it by substituting a freshened [bv] (see
   {!FStarC.Extraction.ML.Term}); here there is nothing to substitute, because
   a local's spelling is decided in exactly one place -- [name_of_bv] -- and
   the renaming pass takes the [base_name] of whatever it finds.  So the
   attribute only has to change the base, and [uniq] keeps the [bv] index as
   the disambiguator, which is what makes two bindings asking for the same
   name come out as [nice] and [nice1] rather than collide.

   The argument is read after [compress], as the ML extractor reads it: a name
   computed by a [normalize_term] is already a literal by the time extraction
   runs.  Anything else is ill-formed, and warning about it rather than
   silently keeping the source spelling is the point -- a [rename_let] whose
   argument did not reduce is a mistake the author wants to hear about. *)
let rename_let_name (rng:Range.range) (lbattrs:list term) : ML (option string) =
  match U.get_attribute PC.rename_let_attr lbattrs with
  | None -> None
  | Some [(str, _)] ->
    (match (SS.compress str).n with
     | Tm_constant (Const_string (s, _)) when s <> "" -> Some s
     | _ ->
       E.log_issue rng E.Warning_UnrecognizedAttribute
         "Ignoring ill-formed application of `rename_let`";
       None)
  | Some _ ->
    E.log_issue rng E.Warning_UnrecognizedAttribute
      "Ignoring ill-formed application of `rename_let`";
    None

let with_global_rename (l:Ident.lident) (se:sigelt) (d:decl) : ML decl =
  if Options.codegen_name () <> "C" && Options.codegen_name () <> "Cherry"
     && Options.codegen_name () <> "KrmlC"
  then d else
  match rename_let_name se.sigrng (source_attrs se l) with
  | None -> d
  | Some s ->
    match d with
    | DLet v -> DLet { v with dl_flags = CName s :: v.dl_flags }
    | DType t -> DType { t with dt_flags = CName s :: t.dt_flags }
    | DExternal x -> DExternal { x with dx_flags = CName s :: x.dx_flags }
    | _ ->
      E.log_issue se E.Warning_UnrecognizedAttribute
        "Ignoring `rename_let` on a declaration without a direct-C name";
      d

(* The name a local [let] binder is given: its source spelling, unless
   [rename_let] asked for another one.  Renaming the [bv] itself, rather than
   just the [ELet]'s name, is what keeps the binder and its uses spelled the
   same way: every reference goes through [name_of_bv] on this very [bv], so
   there is nothing else to rewrite.  The index is deliberately preserved --
   it is the disambiguator [uniq] appends and the key of [st.letdefs],
   [st.effletdefs] and [st.lettys].

   A local [let] marked [CInline] -- in hand-written code, or the reads of
   [_break]-style flags that Pulse's goto elimination introduces -- asks to be
   inlined into its use.  The way to say that is a [uu__] name, which is what
   karamel inlines ([Helpers.is_uu]) and what {!Rename} spells without the
   prefix everywhere else. *)
let rename_let_bv (top:term) (b:bv) (body:term) (lbattrs:list term)
  : ML (bv & term) =
  let s =
    let renamed = rename_let_name top.pos lbattrs in
    let base = match renamed with
               | Some s -> s
               | None -> Ident.string_of_id b.ppname in
    if U.has_attribute lbattrs PC.c_inline_attr &&
       not (String.length base >= 4 && String.substring base 0 4 = "uu__")
    then Some ("uu__" ^ base)
    else renamed in
  match s with
  | None -> b, body
  | Some s ->
    let b' = { b with ppname = Ident.mk_ident (s, Ident.range_of_id b.ppname) } in
    b', SS.subst [NT (b, S.bv_to_name b')] body

(* A readable spelling of one [Mono] argument, structurally: the same scheme
   {!Monomorphize.hint_of_cty} uses for a type instantiation, over terms.
   [mapM] specialized at the tactic monad and at [list] should be called
   [mapM__tac_list], not [mapM__1].

   The fuel is not decoration.  A [Mono] argument is any term known at
   specialization time, which includes a whole function body (section 3.2),
   so unlike a [cty] there is no bound on how deep this can go; three levels
   is enough for the type applications and dictionaries that make up almost
   all of them, and anything deeper is not readable as a name anyway.

   [None] means "nothing worth saying", not "failed": a [Tm_name] is a binder
   of the enclosing definition and its gensym index is noise, and a wildcard
   contributes nothing.  The caller drops those and keeps the rest, so one
   uninformative argument does not cost the others their spelling. *)
(* Is this argument a constructed value -- a typeclass dictionary or any other
   record -- rather than something with a name of its own?  Seen through the
   lambda that section 3.2c's hole abstraction wraps a skeleton in, since a
   dictionary with a runtime field is still a dictionary. *)
let rec datacon_headed (st:state) (t:term) : ML bool =
  let hd, _ = U.head_and_args_full t in
  match (U.un_uinst (SS.compress hd)).n with
  | Tm_fvar fv ->
    (match TcEnv.lookup_sigelt (tcenv st) (S.lid_of_fv fv) with
     | Some se -> Sig_datacon? se.sigel
     | None -> false)
  | Tm_abs {body} -> datacon_headed st body
  | _ -> false

let rec hint_of_term (st:state) (fuel:int) (t:term) : ML (option string) =
  if fuel <= 0 then None
  else
    let sub (ts:list term) : ML (list string) = hints_of st (fuel - 1) ts in
    let hd, args = U.head_and_args_full t in
    match (U.un_uinst (SS.compress hd)).n with
    (* A data constructor names itself and stops.  Almost every one that gets
       here is a typeclass dictionary, whose contents are a function of the
       type it was built for -- and that type is another [Mono] argument of
       the same call, so spelling the dictionary out repeats it.  Repeats it
       at length: the unbounded version of this produced
       [cons__tuple4_int_deferred_reason_ref_either_prob_clist_tuple4_int_-
       deferred_reason_ref_prob_Mklistlike_tuple4_..._CCons_tuple4], 225
       characters of which the first 40 were the whole content. *)
    | Tm_fvar fv when datacon_headed st hd ->
      Some (Ident.string_of_id (Ident.ident_of_lid (S.lid_of_fv fv)))
    | Tm_fvar fv ->
      let h = Ident.string_of_id (Ident.ident_of_lid (S.lid_of_fv fv)) in
      Some (String.concat "_" (h :: sub (args |> List.map fst)))
    | Tm_constant c ->
      (match c with
       | Const_int (v, _) -> Some (show v)
       | Const_machine_int (v, _, _, _) -> Some (show v)
       | Const_bool b     -> Some (if b then "true" else "false")
       | Const_string (s, _) -> Some s
       (* [()] names nothing, and saying so is not a style preference.  A
          precondition reaches a term as a trailing implicit [squash] binder,
          so [16sz] -- [FStar.SizeT.uint_to_t 16] -- is an application with a
          [()] in it, and rendering that argument made every specialization on
          a bounded-integer constant [..._uint_to_t_16_unit].  The component is
          in every such name, distinguishes none of them from any other, and
          eats the budget {!fit} has for the components that do.  When [()] is
          all a specialization has, [hint_of_args] falls back to the sequence
          number, which is the right answer for an argument that carries no
          information. *)
       | Const_unit       -> None
       | _ -> None)
    (* A type-level lambda is how a higher-kinded argument arrives --
       [fun a -> option a] instantiating an [m:Type -> Type] -- and what names
       it is its body. *)
    | Tm_abs {body} -> hint_of_term st (fuel - 1) body
    | Tm_arrow _ -> Some "fn"
    | Tm_type _ -> Some "type"
    | Tm_refine {b} -> hint_of_term st (fuel - 1) b.sort
    | _ -> None

(* The hints of a run of sibling terms -- the arguments of one application, or
   the [Mono] arguments of one call.  A constructed value is dropped when some
   sibling had something to say: it is a function of the type it was built for,
   and that type is almost always one of those siblings, so the constructor
   name only repeats it.  [parse] specialized at [parser_combinator (t & t)]
   wants to be called [parse__tuple2_t_t], not
   [parse__tuple2_t_t_Mkparser_combinator].  Kept when it is all there is,
   since a constructor name still beats a hash. *)
and hints_of (st:state) (fuel:int) (ts:list term) : ML (list string) =
  let hs = ts |> List.collect (fun t ->
                   match hint_of_term st fuel t with
                   | Some s -> [(datacon_headed st t, s)]
                   | None -> []) in
  match hs |> List.filter (fun (dc, _) -> not dc) |> List.map snd with
  | [] -> List.map snd hs
  | plain -> plain

(* The readable half of a specialization's name: every [Mono] argument in
   order, which is what makes two specializations of the same definition
   distinguishable *by their names* rather than by a number whose meaning is
   discovery order (section 12.3). *)
(* Two arguments that spell the same thing say it once: a dictionary and the
   type it is for very often agree, and [show__int_int] is no more informative
   than [show__int]. *)
let rec dedup (seen:list string) (hs:list string) : ML (list string) =
  match hs with
  | [] -> []
  | h :: hs ->
    if List.existsb (fun s -> s = h) seen
    then dedup seen hs
    else h :: dedup (h :: seen) hs

(* A name is for reading, and past some width it stops being readable however
   much information it carries.  Components are dropped from the right until
   the hint fits, since the leftmost argument is the one a reader recognizes;
   the first is kept whatever its length, because a hint of nothing is worse
   than a long one.  Dropping components can make two hints collide, which is
   exactly the case {!spec_suffix}'s [claim] already handles by adding a
   hash. *)
let hint_width : int = 48

(* Section 30.15.  "Whatever its length" was not a figure of speech: one
   component is one [Mono] argument rendered, and an argument can be a data
   structure that accumulates.  EverParse's CDDL layer builds an environment
   by extending the previous one, so the n-th extension's argument contains
   all n-1 before it, and the emitted C identifier reached 57,361 characters.
   C99 promises 63 significant characters for an internal identifier and 31
   for an external one, so that is well outside what any standard covers, and
   it was quadratic to print besides.  The first component is truncated rather
   than dropped -- a hint of nothing is still worse than a bad one -- and
   truncation can only make two hints collide, which is what {!spec_suffix}'s
   [claim] adds a hash for. *)
let truncate_hint (h:string) : ML string =
  if String.length h <= hint_width then h
  else String.substring h 0 hint_width

let rec fit (budget:int) (hs:list string) : ML (list string) =
  match hs with
  | [] -> []
  | h :: hs ->
    let h = if budget < 0 then truncate_hint h else h in
    let n = String.length h in
    (* [budget < 0] is the marker for "nothing has been kept yet", so that the
       first component goes in whatever its length -- up to [hint_width]. *)
    if budget >= 0 && n > budget then []
    else h :: fit ((if budget < 0 then hint_width else budget) - n - 1) hs

(* The readable half of a specialization's name: every [Mono] argument in
   order, which is what makes two specializations of the same definition
   distinguishable *by their names* rather than by a number whose meaning is
   discovery order (section 12.3). *)
let hint_of_args (st:state) (args:list (int & term)) : ML (option string) =
  match hints_of st 3 (args |> List.map snd) with
  | [] -> None
  | hs -> Some (String.concat "_" (fit (-1) (dedup [] hs)))

(* The suffix that distinguishes one specialization of [lstr] from its
   siblings.  A definition that was not specialized at all keeps its bare
   name; every specialization gets a suffix, even when it turns out to be the
   only one, so that a name means the same thing regardless of how many
   siblings happen to exist.  The readable hint is preferred, and [key]'s
   {!name_hash} is added when it is missing or already taken.  A key that
   mentions a variable or a unification variable contains its index, which
   changes with everything checked before it, so its hash would too: such a
   specialization gets the sequence number [n]. *)
let spec_suffix (st:state) (lstr:string) (key:string) (args:list (int & term)) (n:int)
  : ML (option string) =
  if Nil? args then None
  else
    let claim (s:string) : ML bool =
      let key = lstr ^ "__" ^ s in
      if Some? (HashTable.try_find st.suffixes key) then false
      else (HashTable.add st.suffixes key true; true) in
    (* Section 115.  The fallback is claimed too.  Reserving only the
       *preferred* hint left the fallback spelling free, so a later
       specialization whose preferred hint happened to be that spelling
       claimed it and the two shared a name -- one body survived and answered
       for both calls.  A suffix is a name, so every suffix handed out has to
       be taken out of circulation, whichever branch produced it. *)
    let rec fresh (s:string) (k:int) : ML string =
      if k > 1000 then s
      else if claim s then s
      else fresh (s ^ "_" ^ show k) (k + 1) in
    let tag () : ML string =
      if args |> List.existsb (fun (_, t) ->
           not (is_empty (Free.names t)) || not (is_empty (Free.uvars t)))
      then show n else name_hash key in
    match hint_of_args st args with
    | Some h when claim h -> Some h
    | Some h -> Some (fresh (h ^ "_" ^ tag ()) 1)
    | None -> Some (fresh (tag ()) 1)

(* -------------------------------------------------------------------- *)
(* Effects                                                              *)
(* -------------------------------------------------------------------- *)

let eff_of_comp (st:state) (c:comp) : ML eff = Effects.of_comp (tcenv st) c

(* One step of abbreviation unfolding.  Custard emits an abbreviation as a
   name (section 5.5), but a name is not a shape: to apply arguments to a
   value of an abbreviated function type, or to read the effects of doing so,
   the arrow behind the name has to be recovered. *)
let unfold_abbrev (st:state) (ty:cty) : ML (option cty) =
  match ty with
  | TApp (n, args) ->
    (match HashTable.try_find st.abbrevs (string_of_name n) with
     | Some (ps, body) ->
       let rec zip (ps:list string) (ts:list cty) : list (string & cty) =
         match ps, ts with
         | p :: ps, t :: ts -> (p, t) :: zip ps ts
         | p :: ps, [] -> (p, TAny) :: zip ps []
         | [], _ -> [] in
       Some (subst_cty (zip ps args) body)
     | None -> None)
  | _ -> None

(* Unfold abbreviations until the head is something else.  A builtin rule
   (section 8) dispatches on the *shape* of its argument's type -- section
   8.4's [read] is a [BufRead] on a [TBuf] and a dereference on a [TRef] --
   and an abbreviation hides that shape behind a name.  In a whole-program
   run the abbreviation is usually gone by the time the rule fires; across a
   unit boundary (section 12.6) it is not, because the imported declaration
   keeps the name the upstream unit gave it.  [FStarC.Tactics.Types.ref_-
   proofstate = ref proofstate] is the case that showed this up: read as a
   [TApp] it printed [(ps).(0)], an array index into an OCaml [ref].
   The fuel is against an abbreviation cycle, which F* rejects but a
   hand-built [.cui] could still carry. *)
let rec head_ty (st:state) (ty:cty) (fuel:int) : ML cty =
  if fuel <= 0 then ty
  else match unfold_abbrev st ty with
       | Some ty' -> head_ty st ty' (fuel - 1)
       | None -> ty

(* Every abbreviation unfolded, at every depth: two types the target would
   agree on, [fname] and [string] for [type fname = string], come out equal. *)
let rec unfold_abbrevs (st:state) (fuel:int) (ty:cty) : ML cty =
  if fuel <= 0 then ty else
  let go = unfold_abbrevs st (fuel - 1) in
  match unfold_abbrev st ty with
  | Some ty' -> go ty'
  | None ->
    match ty with
    | TArrow (a, e, b) -> TArrow (go a, e, go b)
    | TTuple cs -> TTuple (List.map go cs)
    | TBuf c -> TBuf (go c)
    | TRef (k, c) -> TRef (k, go c)
    | TInline c -> TInline (go c)
    | TApp (n, args) -> TApp (n, List.map go args)
    | _ -> ty

(* [t] and [u] with their arrows' effects joined, if they are otherwise the
   same type.  The effect on an arrow does not change the closure's
   representation. *)
(* [loose] is set when an arrow's result is [any] on one side only, and the
   other side's result is taken: a reified [Tac] match whose arms are
   [fun ps -> fv] and a [raise] typed [ps -> any] is a closure returning an
   [fv], and Cherry wraps the second arm to say so ({!Simplify}'s conformance
   pass coerces it to the match's type).  Calling the match [any] instead
   left the application of it to the proofstate with no arrow to go by. *)
let rec join_arrow_effs (loose:ref bool) (cod:bool) (t u:cty) : ML (option cty) =
  let both (xs ys:list cty) (cods:list bool) : ML (option (list cty)) =
    if List.length xs <> List.length ys then None else
    List.fold_right (fun ((x, y), c) acc ->
      match acc with
      | None -> None
      | Some acc -> (match join_arrow_effs loose c x y with
                     | Some z -> Some (z :: acc)
                     | None -> None))
      (List.zip (List.zip xs ys) cods) (Some []) in
  let flat (xs:list cty) : ML (list bool) = List.map (fun _ -> false) xs in
  if t = u then Some t else
  match t, u with
  | TAny, _ when cod -> loose := true; Some u
  | _, TAny when cod -> loose := true; Some t
  | TArrow (a, e, b), TArrow (a', e', b') ->
    (match both [a; b] [a'; b'] [false; true] with
     | Some [a; b] -> Some (TArrow (a, join_eff e e', b))
     | _ -> None)
  | TTuple xs, TTuple ys ->
    (match both xs ys (flat xs) with Some zs -> Some (TTuple zs) | None -> None)
  | TBuf x, TBuf y ->
    (match join_arrow_effs loose false x y with Some z -> Some (TBuf z) | None -> None)
  | TRef (k, x), TRef (k', y) when k = k' ->
    (match join_arrow_effs loose false x y with Some z -> Some (TRef (k, z)) | None -> None)
  | TApp (n, xs), TApp (n', ys) when n = n' ->
    (match both xs ys (flat xs) with Some zs -> Some (TApp (n, zs)) | None -> None)
  | _ -> None

(* [ty] with every arrow it returns made [E_Impure]: what a value of type
   [ty] may do when called, if it may also be a value we know nothing about.
   Argument types are left alone; only what a caller can run is weakened. *)
let rec impure_arrows (ty:cty) : ML cty =
  match ty with
  | TArrow (a, _, b) -> TArrow (a, E_Impure, impure_arrows b)
  | TTuple xs -> TTuple (List.map impure_arrows xs)
  | TBuf x -> TBuf (impure_arrows x)
  | TRef (k, x) -> TRef (k, impure_arrows x)
  | TApp (n, xs) -> TApp (n, List.map impure_arrows xs)
  | _ -> ty

(* Section 125.8.  The type of a node that returns whichever of [arm_tys] runs:
   a [match]'s branches, or a [try]'s body and handlers.  The first arm's type
   is the node's only when the arms agree.  When they do not, the node really
   does return a value of no common representation, and saying otherwise is a
   claim the rest of the pipeline believes: [narrow_rets] reads a body's type
   straight off the node, so a [d:dir -> arg_type d] whose first branch is a
   [bool] came out declared [bool].  Agreement is up to abbreviations:
   [if c then r.file_name else refind r.file_name] has a branch of type
   [file_name] and one of type [string], and calling that [any] made Cherry
   box both arms into a [string] variable. *)
let arms_type (st:state) (arm_tys:list cty) : ML cty =
  let loose = mk_ref false in
  let ty =
    match arm_tys |> List.filter (fun t -> not (TAny? t)) with
    | [] -> TAny
    | t :: ts ->
      if ts |> List.for_all (fun u -> u = t) then t else
      (* Nor do arrows that differ only in their effects: in a [Tac]
         function returning [fun ps -> false] from one branch and a
         closure that calls an impure function from the other, the
         representation is the same closure. *)
      let join (t:cty) (ts:list cty) : ML (option cty) =
        List.fold_left (fun (j:option cty) u ->
          match j with Some j -> join_arrow_effs loose false j u | None -> None)
          (Some t) ts in
      match join t ts with
      | Some j -> j
      | None ->
      let t' = unfold_abbrevs st 100 t in
      match join t' (List.map (unfold_abbrevs st 100) ts) with
      | Some j -> if j = t' then t else j
      | None -> TAny in
  (* An [any] arm set aside above may be a closure that does anything when
     called: in a reified [Tac] match, an arm typed [any] next to a pure
     [fun ps -> ()] made the whole match a pure closure, so its application
     to the proofstate was pure, and dead code if its result was unused --
     the effects of the [any] arm were deleted with it. *)
  if TAny? ty || not (!loose || arm_tys |> List.existsb TAny?) then ty else
  let u = unfold_abbrevs st 100 ty in
  let u' = impure_arrows u in
  if u' = u then ty else u'

(* Applying [n] arguments to something of type [ty] runs the effects of the
   first [n] arrows.  This is how a call through a *variable* -- a function
   parameter, or a local closure -- gets its effect: there is no declaration to
   consult, only the type.  When the type is not arrow-shaped (typically
   [TAny]) we have to assume the worst, or section 7.3 would let us drop a call
   we know nothing about. *)
let rec apply_eff (st:state) (ty:cty) (n:int) : ML eff =
  if n <= 0 then E_Pure
  else
    match ty with
    | TArrow (_, e, r) -> join_eff e (apply_eff st r (n - 1))
    | _ ->
      match unfold_abbrev st ty with
      | Some ty -> apply_eff st ty n
      | None -> E_Impure

let rec apply_result (st:state) (ty:cty) (n:int) : ML cty =
  if n <= 0 then ty
  else
    match ty with
    | TArrow (_, _, r) -> apply_result st r (n - 1)
    | _ ->
      match unfold_abbrev st ty with
      | Some ty -> apply_result st ty n
      | None -> TAny

(* Issue #4803.  A lambda put where an arrow [expected] is wanted -- bound by
   an annotated [let], or passed as an argument -- has to have that arrow's
   arity.  Both come from one F\* type and run the same [Mono.keep_thunk], so
   they normally agree; but the lambda decides from its own body when its
   residual comp is gone, which extraction normalization makes the common
   case, and a Pulse [fn] whose body is all ghost steps erases to a pure [()]
   although its codomain is [stt].  The arrow then keeps the trailing thunk
   that the lambda dropped.

   The repair is the binder: when the arrow has one more [unit] parameter
   after the lambda's own and the body is not itself a function, the lambda
   gets it back.  Nothing else of that shape is well typed, so nothing else is
   touched. *)
let conform_lambda (st:state) (expected:cty) (e:expr) : ML expr =
  match e.e with
  | EFun (bs, body) ->
    let rec peel (n:int) (t:cty) : ML (option cty) =
      if n <= 0 then Some (head_ty st t 10)
      else match head_ty st t 10 with
           | TArrow (_, _, r) -> peel (n - 1) r
           | _ -> None in
    (match peel (List.length bs) expected with
     | Some (TArrow (TUnit, eff, _))
         when not (TArrow? (head_ty st body.ty 10)) && not (TAny? body.ty) ->
       let bs = bs @ [{ b_name = uniq "uu__thunk" (GenSym.next_id ()); b_ty = TUnit }] in
       let rec arrow (bs:list binder) : ML cty =
         match bs with
         | [] -> body.ty
         | [b] -> TArrow (b.b_ty, join_eff eff body.eff, body.ty)
         | b :: bs -> TArrow (b.b_ty, E_Pure, arrow bs) in
       { e with e = EFun (bs, body); ty = arrow bs }
     | _ -> e)
  | _ -> e

(* {!conform_lambda} for each argument of a call through [hd_ty]. *)
let conform_args (st:state) (hd_ty:cty) (args:list expr) : ML (list expr) =
  let rec go (t:cty) (args:list expr) : ML (list expr) =
    match args with
    | [] -> []
    | a :: args ->
      match head_ty st t 10 with
      | TArrow (p, _, r) -> conform_lambda st p a :: go r args
      | _ -> a :: args in
  go hd_ty args

(* -------------------------------------------------------------------- *)
(* Requests                                                             *)
(* -------------------------------------------------------------------- *)

(* Remember an abbreviation's definition so that {!unfold_abbrev} can see
   through it later.  Recorded for imported declarations too: an upstream
   unit's abbreviation is just as opaque to a use site here. *)
let note_abbrev (st:state) (d:decl) : ML unit =
  match d with
  | DType t ->
    (match t.dt_body with
     | TAbbrev body -> HashTable.add st.abbrevs (string_of_name t.dt_name) (t.dt_params, body)
     | _ -> ())
  | _ -> ()

(* Section 3.3, step 3: this is where the demand-driven loop lives. *)
(* Everything, because the point is to finish: delta and [Zeta] so a recursive
   definition over a literal runs, [Primops] so the primitives underneath it
   fold.  [SafePrimops] rather than [Primops] for {!custard_norm_steps}'s
   reason -- a step whose result has no term representation has nothing to
   emit -- which is also why the answer still has to be checked afterwards
   rather than assumed. *)
let compile_time_steps : list TcEnv.step = [
  TcEnv.AllowUnboundUniverses;
  TcEnv.EraseUniverses;
  TcEnv.Beta;
  TcEnv.Iota;
  TcEnv.Zeta;
  TcEnv.SafePrimops;
  TcEnv.Eager_unfolding;
  TcEnv.Inlining;
  TcEnv.Unascribe;
  TcEnv.Unmeta;
  TcEnv.UnfoldUntil S.delta_constant;
]


(* Section 128.2.  The backends that emit C, or C through karamel; the Rust
   one is included because it reaches the same declarations by the same
   route, and a module realized outside F* is realized there too. *)
let is_c_backend () : ML bool =
  let b = Options.codegen_name () in
  b = "C" || b = "Cherry" || b = "KrmlC" || b = "KrmlRust"

(* Section 140.  The backends that emit a [[@@custard_c_static_assert]]
   lemma: direct C and karamel's C.  Elsewhere the lemma is the
   specification it always was, and is erased like any other.  Cherry is
   left out because its pass that makes [&&] and [||] explicit control flow
   would turn the check into statements. *)
let static_assert_backend () : ML bool =
  let b = Options.codegen_name () in
  b = "C" || b = "KrmlC"

(* The type of [l], when [se] declares it with [[@@custard_c_static_assert]]
   and this backend emits it. *)
let static_assert_type (st:state) (l:Ident.lident) (se:sigelt) : ML (option typ) =
  if not (static_assert_backend ()) ||
     not (has_attr PC.custard_c_static_assert_attr (source_attrs se l))
  then None
  else
    match se.sigel with
    | Sig_let {lbs=(_, lbs)} ->
      lbs |> List.tryPick (fun (lb:letbinding) ->
        match lb.lbname with
        | Inr fv when Ident.lid_equals (S.lid_of_fv fv) l -> Some lb.lbtyp
        | _ -> None)
    | Sig_declare_typ {t} -> Some t
    | _ -> None

let is_static_assert_lid (st:state) (l:Ident.lident) : ML bool =
  match TcEnv.lookup_sigelt (tcenv st) l with
  | Some se -> Some? (static_assert_type st l se)
  | None -> false

(* Section 135.  Whether a function value on the heap keeps every binder its
   type has, erased ones as [unit].  OCaml and F\* closures are polymorphic: a
   [list (unit -> unit -> int)] may be handed to code that applies its elements
   at a type variable, so the arity of a closure has to be the arity its F\*
   type spells.  Only a call to a top-level name may drop arguments, and then
   only the ones that definition's own parameters consume (see [CallArity]).
   The C backends have no polymorphic closures and keep dropping erased
   binders everywhere -- except Cherry, whose closures are OCaml's. *)
let heap_closures () : ML bool = not (is_c_backend ()) || Options.custard_cherry ()

let c_realized_header (l:Ident.lident) : ML (option string) =
  Builtins.c_realization_header
    (Builtins.no_fstar_stubs (Ident.ns_of_lid l |> List.map Ident.string_of_id))

let module_inits (md:S.modul) : ML (list Ident.lident) =
  md.declarations |> List.collect (fun (se:S.sigelt) ->
    match se.sigel with
    | Sig_let {lbs=(_, lbs)} ->
      lbs |> List.collect (fun lb ->
        match lb.lbname with
        | Inr fv when not (U.is_pure_or_ghost_effect lb.lbeff) -> [S.lid_of_fv fv]
        | _ -> [])
    | _ -> [])

(* {!instantiate_letrec} gives up. *)
exception LetrecNotInstantiable

let rec request (st:state) (k:spec_key) : ML name =
  Prof.timed "request" (fun () ->
  let k = { k with sk_lid = unstub_lid st k.sk_lid } in
  let key = string_of_key k in
  match HashTable.try_find st.names key with
  | Some nm -> nm
  | None ->
  match import st key with
  | Some nm -> nm
  | None ->
    check_budget st k;
    let l = k.sk_lid in
    let lstr = Ident.string_of_lid l in
    let n = (match HashTable.try_find st.counts lstr with None -> 0 | Some n -> n) in
    HashTable.add st.counts lstr (n + 1);
    let nm = { name_of_lid l with spec = spec_suffix st lstr key k.sk_args n } in
    (* Register before translating: a self-reference must find this name
       rather than loop. *)
    HashTable.add st.names key nm;
    ensure_lid_available st l;
    (* Claimed now, requested once this definition is done: an initializer
       that refers to it must find it emitted, not merely named. *)
    let m = Ident.nsstr l in
    let first = None? (HashTable.try_find st.inits m) in
    if first then HashTable.add st.inits m ();
    let nm = match datacon_owner st l with
    (* An exception constructor is not part of a declaration of [Prims.exn]:
       [exn] is extensible and has no declaration at all, so the constructor
       *is* the declaration.  Section 8.5. *)
    | Some ty_lid when Ident.lid_equals ty_lid PC.exn_lid ->
      let d = extract_exn st l nm in
      HashTable.add st.emitted key d;
      st.order := key :: !st.order;
      nm
    | Some ty_lid ->
      (* A data constructor is part of its inductive's declaration, not a
         declaration of its own: request the type and emit nothing. *)
      let _ = request st { sk_lid = ty_lid; sk_args = []; sk_subst = []; sk_holes = 0 } in
      nm
    | None ->
      let saved = !st.chain in
      let saved_lids = !st.chainlids in
      st.chain := key :: saved;
      st.chainlids := l :: saved_lids;
      (* The chain in [st] is what Custard's own errors report; [with_ctx] is
         what an *internal* failure -- a [failwith] from the normalizer, say --
         reports, and without it such a failure names no definition at all. *)
      let d = E.with_ctx ("While extracting " ^ clip_chain_entry key) (fun () ->
                Prof.timed "extract_lid"
                  (fun () -> extract_lid st l nm k.sk_subst k.sk_holes)) in
      if DExternal? d && Some? (Unit.lookup_foreign st.links key) then begin
        let attrs = match TcEnv.lookup_sigelt (tcenv st) l with
                    | Some se -> source_attrs se l
                    | None -> [] in
        let rule = match Builtins.rule_of_attributes attrs with
                   | Some r -> Some r | None -> Builtins.lookup_rule l in
        let target, header =
          match rule with
          | Some (Builtins.Rule_extern e) -> e.Builtins.x_name, Some? e.Builtins.x_header
          | _ -> None, false in
        HashTable.add st.foreign_choices key (target, header, c_decoration_flags attrs)
      end;
      st.chain := saved;
      st.chainlids := saved_lids;
      HashTable.add st.emitted key d;
      note_abbrev st d;
      st.order := key :: !st.order;
      nm in
    if first then request_inits st m;
    nm)

(* A top-level [let] whose definiens is *effectful* is a module initializer
   ([let _ = clear ()] in [FStarC.Options]).  OCaml runs a module's
   initializers, in order, before those of any module that depends on it, and
   a definition that refers to a module is extracted after it.  So the first
   request into a module requests its initializers, once that definition is
   done, and they come before the requesting definition: [FStarC.SMTEncoding.Encode.prims], computed at
   start-up, reads options that [FStarC.Options]'s initializer has to set
   first.  {!run} requests the rest, of the modules nothing refers to. *)
and request_inits (st:state) (m:string) : ML unit =
  if m = "" then () else begin
    match TcEnv.modules (tcenv st) |> List.tryFind (fun (md:S.modul) ->
            not md.is_interface && Ident.string_of_lid md.name = m) with
    | None -> ()
    | Some md -> module_inits md |> List.iter (fun l ->
        let _ = request st { sk_lid = l; sk_args = []; sk_subst = []; sk_holes = 0 } in ())
  end

(* Section 12.4, rule 1.  A request whose key a linked unit already exports is
   answered by a reference to that unit's definition: it is *not* translated,
   its body is never looked at, and -- the part that makes separate compilation
   worth anything -- the requests its body would have made are never made
   either.  Cutting the traversal off here is the whole mechanism; everything
   else is bookkeeping so that the later passes and the backend agree about
   what the reference denotes.

   The answer is recorded in [st.names] under the same key an ordinary
   translation would have used, so a second request for it takes the fast path
   above and nothing downstream can tell the two apart. *)
and import (st:state) (key:string) : ML (option name) =
  match Unit.lookup st.links key with
  | None -> None
  | Some (u, e) ->
    (* The interface's declaration is post-[Layout] and post-[Rename]: the name
       it carries is the one the upstream unit actually emitted, which is
       exactly what a reference has to spell.  Keeping that name here -- rather
       than minting a fresh one and remembering a mapping -- is what lets every
       later pass treat an import as an ordinary declaration it happens not to
       emit. *)
    let imp = Imported (u, e.ue_home) in
    let d =
      match e.ue_decl with
      | DType dt    -> DType { dt with dt_flags = imp :: dt.dt_flags }
      | DLet dl     -> DLet  { dl with dl_flags = imp :: dl.dl_flags }
      | DExternal dx -> DExternal { dx with dx_flags = imp :: dx.dx_flags }
      | DExn de     -> DExn { de with de_flags = imp :: de.de_flags }
      | DModule dm  -> DModule { dm with dm_flags = imp :: dm.dm_flags }
    in
    let nm = name_of_decl d in
    HashTable.add st.names key nm;
    (* Filed under the same key an ordinary translation would have used, and
       for the same reason: {!callee_sig} and {!callee_eff} read it to type a
       call and to decide whether the call may be dropped or reordered.
       Without this an import answers [TAny] and [E_Pure] -- so a
       dereference of an imported [ref] prints as an array index, and a call
       to an imported effectful function may be optimized away.  It does
       *not* join [st.order], so nothing is emitted for it. *)
    HashTable.add st.emitted key d;
    note_abbrev st d;
    st.imports := (d, e.ue_type) :: !st.imports;
    if Options.custard_dump_specializations () then
      BU.print2 "Custard: %s comes from unit %s\n" key u;
    Some nm

(* Section 3.6: the budget is checked *before* the definition is looked up and
   before its body is normalized, so that a diverging specialization is cut off
   after a negligible amount of work. *)
and check_budget (st:state) (k:spec_key) : ML unit =
  Prof.timed "budget" (fun () ->
  let lstr = Ident.string_of_lid k.sk_lid in
  let n = match HashTable.try_find st.counts lstr with None -> 0 | Some n -> n in
  if n >= Options.custard_max_specializations () then
    custard_error st E.Error_CustardFuelExhausted [
      text ("Custard created " ^ show n ^ " specializations of " ^ lstr ^
            ", which is the limit set by --custard_max_specializations.");
      text "This usually means a definition recurses through a monomorphized \
            binder. Use --custard_dump_specializations to see which \
            definitions are being specialized."
    ];
  st.fuel := !st.fuel - 1;
  if !st.fuel <= 0 then
    custard_error st E.Error_CustardFuelExhausted [
      text ("Custard ran out of specialization fuel while requesting " ^ lstr ^
            "; see --custard_fuel.")
    ])

(* [exception Foo of string] desugars to a data constructor of [Prims.exn],
   which is the one inductive with no [Sig_inductive_typ] to hang fields on:
   its constructors are declared one at a time and a program may add more at
   any point.  So the constructor gets a declaration of its own -- exactly
   what [DExn] is -- and the erased binders go the same way they do for an
   ordinary constructor, so that building one agrees with declaring it. *)
and extract_exn (st:state) (l:Ident.lident) (nm:name) : ML decl =
  let _, ty = TcEnv.lookup_datacon (tcenv st) l in
  let bs, _ = U.arrow_formals_comp ty in
  let bs = drop_flagged (bs |> List.map (Mono.is_erased_binder (tcenv st))) bs in
  (* Section 133.  [@@custard_extern "Not_found"] on an exception names one
     the target already has, so that F* code can raise and catch the very
     exception a realization raises.  Nothing is declared for it. *)
  let extern =
    match TcEnv.lookup_sigelt (tcenv st) l with
    | Some se ->
      (match Builtins.rule_of_attributes se.sigattrs with
       | Some (Builtins.Rule_extern x) -> [Extern (x.Builtins.x_name, x.Builtins.x_header)]
       | _ -> [])
    | None -> [] in
  (* Section 8.2 again, for the one declaration that is not a value and not a
     type.  An exception of a realized module belongs to the hand-written
     OCaml file: [FStarC.Plugins.Base]'s [DynlinkError] is raised by its
     realization's [dynlink_loadfile], so a second [exception DynlinkError]
     declared here is a *different* exception, and the [try ... with
     DynlinkError e] in [FStarC.Plugins] matches nothing.  That failure is
     silent at compile time and total at run time: the raise escapes to the
     top level as an unexpected error.  So the declaration is suppressed and
     every mention resolves to the realization's constructor, exactly as a
     realized type's does. *)
  let realized =
    Builtins.is_realized_module
      (Builtins.no_fstar_stubs (Ident.ns_of_lid l |> List.map Ident.string_of_id)) in
  DExn { de_name = nm;
         de_args = bs |> List.map (fun b -> ty_of_typ st b.binder_bv.sort);
         de_flags = extern @ (if realized then [Realized] else []) }

and datacon_owner (st:state) (l:Ident.lident) : ML (option Ident.lident) =
  match TcEnv.lookup_sigelt (tcenv st) l with
  | Some ({ sigel = Sig_datacon {ty_lid} }) -> Some ty_lid
  | _ -> None

(* -------------------------------------------------------------------- *)
(* OCaml functors (section 133)                                         *)
(* -------------------------------------------------------------------- *)

and functor_path (st:state) (l:Ident.lident) : ML (option string) =
  match TcEnv.lookup_sigelt (tcenv st) l with
  | Some se -> Builtins.attribute_string se.sigattrs PC.custard_functor_attr
  | None -> None

(* The functor application a term denotes, seen through top-level names: the
   functor, its OCaml path, its argument, and the first name followed, which
   is what the instance is called.  Only names are followed, not arbitrary
   computation, so this is cheap enough to ask of every projection. *)
and functor_app (st:state) (t:term)
  : ML (option (Ident.lident & string & term & option Ident.lident)) =
  let rec go (fuel:int) (t:term) (named:option Ident.lident)
    : ML (option (Ident.lident & string & term & option Ident.lident)) =
    if fuel <= 0 then None else
    let hd, args = U.head_and_args_full (U.unascribe (U.unmeta t)) in
    match (SS.compress (U.un_uinst hd)).n with
    | Tm_fvar fv ->
      let l = S.lid_of_fv fv in
      (match functor_path st l, args with
       | Some p, [(a, _)] -> Some (l, p, a, named)
       | Some _, _ ->
         custard_error st E.Error_CustardBadFunctor [
           text ("Custard: the functor " ^ Ident.string_of_lid l ^
                 " is used here with " ^ show (List.length args) ^
                 " arguments.");
           text "A [@@custard_functor] declaration takes exactly one \
                 argument, the record standing for its argument module, and \
                 is only ever used fully applied." ]
       | None, [] ->
         (match TcEnv.lookup_sigelt (tcenv st) l with
          | Some { sigel = Sig_let {lbs = (false, [lb])} } ->
            go (fuel - 1) lb.lbdef (if None? named then Some l else named)
          | _ -> None)
       | None, _ -> None)
    | _ -> None in
  go 20 t None

(* The [DModule] a functor application denotes, emitted the first time it is
   asked for.  Instances are interned by the functor and its argument, which
   is what makes OCaml's generative application agree with F*'s applicative
   one: two F* names for the same application are the same F* types, so they
   have to be the same OCaml module. *)
and functor_instance (st:state) (scrut:term) : ML (option name) =
  match functor_app st scrut with
  | None -> None
  | Some (fl, path, arg, named) ->
    (* Keyed on the argument's normal form, like a specialization (section
       3.7), not on the term as written.  A dictionary reaches the argument
       as the instance's name where a type mentions the application, but as
       the record it unfolds to inside a body specialized on it (section
       3.3); keyed raw, the two are separate OCaml modules whose types do
       not agree.  See section 133.5. *)
    let karg = match norm_optional st key_norm_steps arg with
               | Some a -> a
               | None -> arg in
    let key = "<functor>" ^ Ident.string_of_lid fl ^ "#" ^ key_of_term karg in
    match HashTable.try_find st.names key with
    | Some nm -> Some nm
    | None ->
    (* An instance a linked unit already made is that unit's module: OCaml
       functor application is generative, so a second instance here would
       have types incompatible with every upstream type mentioning the first
       (issue #4689). *)
    match import st key with
    | Some nm -> Some nm
    | None ->
      if Options.codegen () <> Some Options.OCaml then
        custard_error st E.Error_CustardBadFunctor [
          text ("Custard: " ^ Ident.string_of_lid fl ^ " is an OCaml functor \
                 (" ^ path ^ "), and functors exist only on the OCaml \
                 backend.") ];
      if Cons? (elems (Free.names arg)) then
        custard_error st E.Error_CustardBadFunctor [
          text ("Custard: the argument of this application of " ^
                Ident.string_of_lid fl ^ " mentions local variables.");
          text "A functor instance is a top-level OCaml module, so its \
                argument must be closed.  Bind the application with a \
                top-level [let]." ];
      let nm = match named with
               | Some l -> name_of_lid l
               | None ->
                 let lstr = Ident.string_of_lid fl in
                 let n = match HashTable.try_find st.counts lstr with None -> 0 | Some n -> n in
                 HashTable.add st.counts lstr (n + 1);
                 { name_of_lid fl with spec = Some (show n) } in
      HashTable.add st.names key nm;
      let d = functor_module st nm fl path arg in
      HashTable.add st.emitted key d;
      st.order := key :: !st.order;
      Some nm

(* The argument structure.  A field whose sort is a type is a type member and
   the rest are value members; each value is compiled as a top-level
   definition of its own, so that the module needs no expression syntax and
   every pass sees the code in it. *)
and functor_module (st:state) (nm:name) (fl:Ident.lident) (path:string) (arg:term)
  : ML decl =
  let ctor_of (t:term) : ML (option (Ident.lident & args)) =
    let hd, args = U.head_and_args_full (U.unascribe (U.unmeta t)) in
    match (SS.compress (U.un_uinst hd)).n with
    | Tm_fvar fv when Some? (datacon_owner st (S.lid_of_fv fv)) ->
      Some (S.lid_of_fv fv, args)
    | _ -> None in
  let whnf (t:term) : ML term =
    match norm_optional st [TcEnv.AllowUnboundUniverses; TcEnv.EraseUniverses;
                            TcEnv.Beta; TcEnv.Iota; TcEnv.Zeta; TcEnv.Weak;
                            TcEnv.HNF; TcEnv.UnfoldUntil S.delta_constant] t with
    | Some t -> t
    | None -> t in
  let c, cargs =
    match ctor_of arg with
    | Some r -> r
    | None ->
      match ctor_of (whnf arg) with
      | Some r -> r
      | None ->
        custard_error st E.Error_CustardBadFunctor [
          text ("Custard: the argument of " ^ Ident.string_of_lid fl ^
                " does not reduce to a record.");
          text "A functor's argument becomes an OCaml structure, so it has \
                to be known at compile time." ] in
  let n_params = datacon_params st c in
  let _, ctyp = TcEnv.lookup_datacon (tcenv st) c in
  let bs, _ = U.arrow_formals_comp ctyp in
  let rec go (bs:binders) (args:args) (subst:list subst_elt) (i:int)
             (tys:list (string & cty)) (vals:list (string & name))
    : ML (list (string & cty) & list (string & name)) =
    match bs, args with
    | b :: bs, (a, _) :: args ->
      let subst' = NT (b.binder_bv, a) :: subst in
      if i < n_params then go bs args subst' (i + 1) tys vals else
      let f = Ident.string_of_id b.binder_bv.ppname in
      let sort = SS.subst subst b.binder_bv.sort in
      let b' = { b with binder_bv = { b.binder_bv with sort = sort } } in
      if Mono.is_type_binder (tcenv st) b' then begin
        if Cons? (fst (U.arrow_formals sort)) then
          custard_error st E.Error_CustardBadFunctor [
            text ("Custard: the type member " ^ f ^ " of the argument of " ^
                  Ident.string_of_lid fl ^ " is higher-kinded.");
            text "Only type members of kind [Type] are supported in a \
                  functor argument." ];
        go bs args subst' (i + 1) (tys @ [(f, ty_of_typ st a)]) vals
      end
      else if Mono.is_erased_binder (tcenv st) b' then
        go bs args subst' (i + 1) tys vals
      else begin
        let vnm = { nm with id = nm.id ^ "__arg_" ^ f } in
        let key = "<functor-arg>" ^ string_of_name vnm in
        let saved = !st.cur in
        let saved_lid = !st.cur_lid in
        st.cur := vnm;
        st.cur_lid := None;
        Builtins.set_current_decl (Some vnm);
        let body = expr_of_term st a in
        st.cur := saved;
        st.cur_lid := saved_lid;
        Builtins.set_current_decl (Some saved);
        let d = DLet { dl_name = vnm; dl_typars = []; dl_binders = [];
                       dl_ret = ty_of_typ st sort; dl_eff = E_Pure;
                       dl_body = body; dl_flags = [] } in
        HashTable.add st.emitted key d;
        st.order := key :: !st.order;
        go bs args subst' (i + 1) tys (vals @ [(f, vnm)])
      end
    | _ -> (tys, vals) in
  let tys, vals = go bs cargs [] 0 [] [] in
  DModule { dm_name = nm; dm_functor = path; dm_types = tys;
            dm_values = vals; dm_flags = [] }

and datacon_params (st:state) (c:Ident.lident) : ML int =
  match TcEnv.lookup_sigelt (tcenv st) c with
  | Some { sigel = Sig_datacon {num_ty_params} } -> num_ty_params
  | _ -> 0

and projector_field (st:state) (l:Ident.lident)
  : ML (option (Ident.lident & Ident.ident)) =
  match TcEnv.lookup_sigelt (tcenv st) l with
  | Some se -> se.sigquals |> List.tryPick (function
                 | S.Projector (c, f) -> Some (c, f)
                 | _ -> None)
  | None -> None

(* A projection out of a functor instance: the instance, the member, and the
   projector's own binders past the record, instantiated at this use, with
   the arguments that go with them. *)
and functor_projection (st:state) (l:Ident.lident) (xs:args)
  : ML (option (name & string & binders & comp & args)) =
  let args = xs in
  match projector_field st l with
  | None -> None
  | Some (c, f) ->
    let n = datacon_params st c in
    if List.length args <= n then None else
    let pre, rest = List.splitAt (n + 1) args in
    match functor_instance st (fst (List.last pre)) with
    | None -> None
    | Some inst ->
      match lookup_lid_typ st l with
      | None -> None
      | Some ((_, ty), _) ->
        let bs, comp = U.arrow_formals_comp ty in
        if List.length bs < n + 1 then None else
        let bpre, brest = List.splitAt (n + 1) bs in
        let subst = List.map2 (fun (b:S.binder) (a, _) -> NT (b.binder_bv, a)) bpre pre in
        Some (inst, Ident.string_of_id f,
              SS.subst_binders subst brest, SS.subst_comp subst comp, rest)

(* A value member: an external spelled as the module's member, declared once
   per instance and member, and applied here like any other external. *)
and functor_member_app (st:state) (l:Ident.lident) (xs:args) : ML (option expr) =
  match functor_projection st l xs with
  | None -> None
  | Some (inst, f, bs, c, rest) ->
    let key = "<functor-member>" ^ string_of_name inst ^ "." ^ f in
    let flags = Mono.keep_thunk (tcenv st) bs c
                  (Mono.erased_binders (tcenv st) (U.arrow bs c)) in
    let nm =
      match HashTable.try_find st.names key with
      | Some nm -> nm
      | None ->
        let nm = { inst with id = inst.id ^ "__" ^ f } in
        HashTable.add st.names key nm;
        let typars = bs |> List.collect (fun (b:S.binder) ->
                       if Mono.is_type_param (tcenv st) b
                       then [name_of_bv b.binder_bv] else []) in
        let res = ty_of_typ st (Effects.result_typ (tcenv st) c) in
        let e = eff_of_comp st c in
        let bty (b:S.binder) : ML cty =
          if Mono.is_erased_binder (tcenv st) b then TUnit
          else ty_of_typ st b.binder_bv.sort in
        let rec build (bs:binders) : ML cty =
          match bs with
          | [] -> res
          | [b] -> TArrow (bty b, e, res)
          | b :: bs -> TArrow (bty b, E_Pure, build bs) in
        let d = DExternal { dx_name = nm; dx_typars = typars;
                            dx_ty = build (drop_flagged flags bs);
                            dx_target = None; dx_header = None;
                            dx_flags = [Member (inst, f)] } in
        HashTable.add st.emitted key d;
        st.order := key :: !st.order;
        nm in
    let rec split (bs:binders) (flags:list bool) (sp:args)
                  (tys:list cty) (vs:list expr) : ML (list cty & list expr) =
      match bs, sp with
      | b :: bs, (a, _) :: sp ->
        let fl, flags = (match flags with
                         | x :: xs -> (x, xs)
                         | [] -> (false, [])) in
        let tys = if Mono.is_type_param (tcenv st) b
                  then tys @ [ty_of_typ st a] else tys in
        let vs = if fl then vs
                 else if Mono.is_erased_binder (tcenv st) b then vs @ [unit_expr]
                 else vs @ [expr_of_term st a] in
        split bs flags sp tys vs
      | [], _ -> (tys, vs @ List.map (fun (a, _) -> expr_of_term st a) sp)
      | _, [] -> (tys, vs) in
    let tys, vs = split bs flags rest [] [] in
    let hd_ty = callee_sig st key tys in
    let hd = mk (EQual (nm, tys)) hd_ty E_Pure in
    match vs with
    | [] -> Some hd
    | _ ->
      let e = List.fold_left (fun e (a:expr) -> join_eff e a.eff)
                (callee_eff st key (List.length vs)) vs in
      Some (mk (EApp (hd, vs)) (apply_result st hd_ty (List.length vs)) e)

(* A type member: an abstract type spelled as the module's member. *)
and functor_type_member (st:state) (hd:term) (xs:args) : ML (option cty) =
  match (SS.compress (U.un_uinst hd)).n with
  | Tm_fvar fv ->
    (match functor_projection st (S.lid_of_fv fv) xs with
     | None -> None
     | Some (inst, f, bs, _, rest) ->
       let key = "<functor-type>" ^ string_of_name inst ^ "." ^ f in
       let nm =
         match HashTable.try_find st.names key with
         | Some nm -> nm
         | None ->
           let nm = { inst with id = inst.id ^ "__" ^ f } in
           HashTable.add st.names key nm;
           let d = DType { dt_name = nm;
                           dt_params = bs |> List.mapi (fun i _ -> "a" ^ show i);
                           dt_body = TAbstract;
                           dt_flags = [Member (inst, f); NoNewtype] } in
           HashTable.add st.emitted key d;
           st.order := key :: !st.order;
           nm in
       Some (TApp (nm, rest |> List.map (fun (a, _) -> ty_of_typ st a))))
  | _ -> None

(* -------------------------------------------------------------------- *)
(* Binder classification                                                *)
(* -------------------------------------------------------------------- *)

(* Section 3.1.  Computed once per definition and cached: it is a property of
   the definition, not of a call site. *)
and binder_classes (st:state) (l:Ident.lident) : ML (list bclass) =
  Prof.timed "binder_classes" (fun () ->
  let key = Ident.string_of_lid l in
  match HashTable.try_find st.classes key with
  | Some cs -> cs
  | None ->
    ensure_lid_available st l;
    let attrs = match TcEnv.lookup_sigelt (tcenv st) l with
                | Some se -> se.sigattrs
                | None -> [] in
    (* Section 34.2.  Here rather than at the use sites because this is
       computed once per definition and cached, so the report is not
       repeated once per call. *)
    (match TcEnv.lookup_sigelt (tcenv st) l with
     | Some se -> check_decl_attrs l se
     | None -> ());
    let cs =
      (* Section 30.14.  Classify the body that is *compiled*, not the body
         that was written.  [extract_as] replaces one with the other, and the
         two need not mention the same parameters: [Anf.tick]'s specification
         is [fun s n -> n] and its implementation prints [s].  Reading
         liveness off the specification deletes the argument the
         implementation needs. *)
      match TcEnv.lookup_sigelt (tcenv st) l
            |> Option.map (fun se -> fixup_extract_as (fixup_normalize_for_extraction st se)) with
      | Some se ->
        (match se.sigel with
         | Sig_let {lbs=(_, lbs)} ->
           (match lbs |> List.tryFind (fun lb ->
                    match lb.lbname with
                    | Inr fv -> Ident.lid_equals (S.lid_of_fv fv) l
                    | Inl _ -> false) with
            | Some lb ->
              (* Section 3.2d: which [Mono] binders have a function type.
                 Recorded beside the classification, for [split_mono_args]. *)
              let soft = Mono.soft_binders (tcenv st) lb.lbtyp (Some lb.lbdef) in
              (* An external has no body to specialize, so its function
                 arguments are passed at run time: the attribute is dropped
                 before classifying, so that rule 5 does not make the types
                 they mention [Mono] either.  [FStar.List.Tot.Base] is
                 compiled under Cherry and realized for OCaml. *)
              let ext = List.existsb (fun b -> b) soft && is_external_value st l se in
              let lb = if ext then strip_soft_mono soft lb else lb in
              let soft = if ext then [] else soft in
              if List.existsb (fun b -> b) soft
              then HashTable.add st.bflags ("soft:" ^ key) soft;
              (* Section 19.4: [lbdef] is what makes the classification as
                 long as the definition really is.  [lbtyp] stops at an
                 abbreviation in the codomain; the lambda does not. *)
              Mono.classify_def (tcenv st) (se.sigattrs @ lb.lbattrs)
                                lb.lbtyp (Some lb.lbdef)
                                (compile_time_demanded st lb.lbdef)
            | None -> [])
         (* An [assume val] has no body, so rule 4c has nothing to say about
            it.  Section 85's rule 4d used to (section 138). *)
         | Sig_declare_typ {t} ->
           Mono.classify_def (tcenv st) se.sigattrs t None []
         | _ -> [])
      | None -> []
    in
    (* Section 19.2.  An empty classification is not "everything is [Poly]":
       [split_mono_args] short-circuits on it and hands the *whole* spine
       through unfiltered, so an erased argument is passed at runtime to a
       callee that deleted the parameter -- the section 18.1 failure, reached
       by the other path.

       [lookup_sigelt] is the narrower of the two lookups this module has.  It
       misses whenever the declaration is not a [Sig_let] or [Sig_declare_typ]
       the environment will hand back whole, which [try_lookup_lid] -- what
       {!binder_flags} has always used for the unit and erased flags -- still
       answers.  The two disagreeing is what let the spine and the flags be
       computed from different declarations.  Attributes are only on the
       sigelt, so a fallback classification cannot see a [@@monomorphize]; it
       does see every erased binder, which is the one that miscompiles. *)
    let cs =
      if Cons? cs then cs
      else match lookup_lid_typ st l with
           | Some ((_, ty), _) -> classify (tcenv st) attrs ty
           | None -> [] in
    HashTable.add st.classes key cs;
    cs)

(* -------------------------------------------------------------------- *)
(* Types                                                                *)
(* -------------------------------------------------------------------- *)

(* The constructor a name projects a field out of, if it is a projector at
   all.  Section 30.5 uses it to decide whether a stuck type application is a
   field selection worth reducing. *)
and projector_of (st:state) (l:Ident.lident) : ML (option Ident.lident) =
  match TcEnv.lookup_sigelt (tcenv st) l with
  | Some se -> se.sigquals |> List.tryPick (function
                 | S.Projector (c, _) -> Some c
                 | _ -> None)
  | None -> None

and ty_of_typ (st:state) (t:typ) : ML cty =
  Prof.timed "ty" (fun () ->
  let t = SS.compress t in
  match t.n with
  | Tm_bvar b -> TVar (name_of_bv b)
  (* A name of higher kind binds no target type parameter, so there is nothing
     for a [TVar] to refer to; uniform compilation says [any] instead. *)
  | Tm_name b ->
    if Prof.timed "is_type_param" (fun () -> Mono.is_type_param (tcenv st) (S.mk_binder b))
    then TVar (name_of_bv b) else TAny

  | Tm_uinst (t, _) -> ty_of_typ st t

  (* As with {!erasable_app}, a non-informative type is collapsed *before* its
     head is requested.  Requesting it would emit its whole definition -- and
     recursively that of every type it mentions -- for a value that cannot
     exist at runtime; [Pulse.Lib.HashTable.Spec.repr_t] and its [Seq]/[nat]
     entourage are the motivating example. *)
  | Tm_fvar _
  | Tm_app _ when Prof.timed "must_erase" (fun () ->
                    TcUtil.must_erase_for_extraction (tcenv st) t) -> TUnit

  | Tm_fvar fv -> ty_of_fv st fv []

  | Tm_arrow _ ->
    let bs, c = U.arrow_formals_comp t in
    (* Section 7.5: a reifiable codomain is replaced by its representation
       type, which for [Tac a] is [ref_proofstate -> Dv a].  The arrow that
       *returns* it is then pure -- applying the function yields a closure and
       runs nothing -- and the effect reappears on the representation's own
       arrow, which [ty_of_typ] reads off it like any other. *)
    let res, e =
      if Effects.is_reifiable (tcenv st) (U.comp_effect_name c)
      then ty_of_typ st (Effects.reify_comp (env_for_comp (tcenv st) c) c), E_Pure
      else
        (* Section 7.2: a codomain of the form [stt b p q] contributes [b] as
           the result type and promotes the arrow to [E_Impure]. *)
        ty_of_typ st (Effects.result_typ (tcenv st) c), eff_of_comp st c in
    (* [keep_thunk] for the same reason [Mono.classify] applies it to a
       definition's own binders: an arrow all of whose binders are erased would
       stop being an arrow, and a value is not what a caller of it holds.  The
       two have to agree -- one describes what a definition *is*, the other
       what its type *says* -- so they run the same rule. *)
    let bs = if heap_closures () then bs else
             Prof.timed "erased_binders" (fun () ->
               drop_flagged (Mono.keep_thunk (tcenv st) bs c
                               (Mono.erased_binders (tcenv st) t)) bs) in
    (* Section 135: on a heap-closure backend every binder stays, and an
       erased one is a [unit]. *)
    let bty (b:S.binder) : ML cty =
      if heap_closures () && Mono.is_erased_binder (tcenv st) b then TUnit
      else ty_of_typ st b.binder_bv.sort in
    (* The effect belongs to the last arrow only; the intermediate ones are the
       pure arrows a curried function is made of. *)
    let rec build (bs:binders) : ML cty =
      match bs with
      | [] -> res
      | [b] -> TArrow (bty b, e, res)
      | b :: bs -> TArrow (bty b, E_Pure, build bs)
    in
    build bs

  | Tm_app _ ->
    (match Prof.timed "impure_result" (fun () ->
             Effects.impure_effect_result (tcenv st) t) with
     (* Section 7.2, rule 1: [stt b p q] is represented by [b]. *)
     | Some a -> ty_of_typ st a
     | None ->
       let hd, args = U.head_and_args_full t in
       (* Section 133.  Before section 30.5's projection case, which would
          unfold the instance's name and find nothing to reduce. *)
       match functor_type_member st hd args with
       | Some c -> c
       | None ->
       (match (U.un_uinst hd).n with
        (* An abbreviation with a binder the target's type language cannot
           hold -- [restricted_t (a:Type) (b:a -> Type)], whose [b] is
           higher-kinded -- loses that argument at its *definition*: the body
           [x:a -> b x] compiles to [a -> any], and every use of the name
           inherits the [any] however concrete its own arguments were.
           [FStar.Set.set a = restricted_t a (fun _ -> bool)] is the case that
           showed this up: named, it is [a -> Obj.t], and [union]'s [||] on
           two of those does not typecheck.  Unfolding this one head recovers
           it, because the argument is then in hand: the body beta-reduces to
           [x:a -> bool].  Only heads of this shape are unfolded, and each
           step removes one, so this terminates. *)
        | Tm_fvar fv when has_unrepresentable_param st (S.lid_of_fv fv) ->
          let t' = norm_bounded st "a higher-kinded type abbreviation"
                     [TcEnv.AllowUnboundUniverses; TcEnv.EraseUniverses;
                      TcEnv.Beta; TcEnv.Iota;
                      TcEnv.UnfoldOnly [S.lid_of_fv fv]] t in
          if U.term_eq t' t then TAny else ty_of_typ st t'
        (* A beta-redex in *type* position, which is how a higher-kinded
           [Mono] argument arrives.  [FStarC.SMTEncoding.Pruning] is the case:
           its state monad is [st a = ctxt -> ML (a & ctxt)], and a [monad st]
           dictionary specializes [bind : m a -> (a -> m b) -> m b] with
           [m := fun a -> ctxt -> ML (a & ctxt)] -- rule 5 of section 3.1
           makes the higher-kinded [m] [Mono], since the dictionary's type
           mentions it.  {!specialize} substitutes that into the binder sorts
           and the result comp with [SS.subst], which does not reduce, so
           every [m a] becomes [(fun a -> ...) a].  Only the *body* is
           normalized, so the redex survives in the signature alone, and the
           head is a [Tm_abs] rather than a name: without this it fell through
           to [any], and the state monad's whole plumbing came out as [Obj.t]
           with an [Obj.magic] at every bind.

           Beta alone, and only when the head really is a lambda, so this
           cannot loop: each step removes one. *)
        | Tm_abs _ ->
          let t' = norm_bounded st "a type-level beta-redex"
                     [TcEnv.AllowUnboundUniverses; TcEnv.EraseUniverses;
                      TcEnv.Beta] t in
          if U.term_eq t' t then TAny else ty_of_typ st t'
        (* Section 30.5.  A [Type0] *field* projected out of a record whose
           construction is known: [b1.impl_type] where [b1] has been
           substituted by {!specialize} into [Mkbundle U8.t f].  Nothing else
           here reduces it -- a projector is not a type constructor, so the
           [Tm_fvar] case below hands it to {!ty_of_fv} and gets [any] -- and
           the CDDL bundles reach it through every one of their combinators.

           Unfolding the projector and letting [Iota] meet the constructor
           gives the ground type.  The *scrutinee* has to unfold too, and by
           delta rather than by name: the record is as often a top-level
           definition -- [leaf_bundle] -- as a literal constructor
           application, and a name is something [Iota] cannot see through.
           [Zeta] as well, because the builder is as often *recursive* -- the
           CDDL bundles are built by structural recursion over a grammar
           derivation -- and that is what {!norm_optional} is for: a recursive
           unfolding need not terminate, and giving up has to mean the [any]
           this would have produced anyway, not error 365.  As with the two cases above, this only
           fires when the redex is really there: if the scrutinee is still a
           variable the term comes back unchanged and the fallthrough to [any]
           stands, which is the honest answer.  Each step removes one
           projector, so this terminates. *)
        | Tm_fvar fv when Some? (projector_of st (S.lid_of_fv fv)) ->
          (match norm_optional st
                   [TcEnv.AllowUnboundUniverses; TcEnv.EraseUniverses;
                    TcEnv.Beta; TcEnv.Iota; TcEnv.Zeta; TcEnv.Weak;
                    TcEnv.HNF; TcEnv.UnfoldUntil S.delta_constant] t with
           | None -> TAny
           | Some t' -> if U.term_eq t' t then TAny else ty_of_typ st t')
        (* Section 18.2: a value-indexed arity is a type parameter, so an
           application of one is the parameter itself.  The arguments are
           values and values are erased from types, so [b h] and [b h'] are
           the same target type -- which is what made [b] representable in
           the first place.  Without this the field types of [dtuple2] name
           [b] only under an application and so came out [any]. *)
        | Tm_name bv when Mono.is_value_indexed_arity (tcenv st) bv.sort ->
          TVar (name_of_bv bv)
        (* Section 56.  A type-level *function*: a [let] whose kind takes a
           *value* binder, applied to a value.  [carrier (ds:list req) : Type0]
           matching on [ds] is the shape, and Kuiper's [c_shmems] is the case
           that showed it up.

           The [Tm_fvar] case below treats every named head as a type
           constructor, and uniform compilation (section 5.0) drops a value
           index from the target type: [vec n] is one [vec] whatever [n] is.
           For an *inductive* that is right.  Here it is fatal, because the
           dropped argument is not an index at all -- it is the thing that
           computes the type.  Dropping it leaves [TApp (carrier, [])], a
           request for a declaration whose body is a [match] on a scrutinee
           that is no longer there, and so [any].

           So a type-level function is *reduced* rather than requested.  Two
           details matter.  [UnfoldOnly [l]] rather than delta, so that names
           the result is entitled to keep -- an abbreviation the target
           declares -- are still named; a chain through a *different* type
           function reduces when the recursion below reaches it and this case
           fires again for that name.  And the reduction is **full**, not
           [Weak]/[HNF] as the case below uses: head normal form is exactly
           the bug, since it computes the head of [U32.t & carrier ds] and
           leaves the [carrier ds] inside it stuck, which is the reported
           symptom -- one level unfolded, everything under it [any].

           Budgeted, because a type-level function need not terminate, and
           giving up has to mean the [any] that would have stood anyway rather
           than error 365. *)
        | Tm_fvar fv when computes_type_from_values st (S.lid_of_fv fv) args ->
          let l = S.lid_of_fv fv in
          (match norm_optional st
                   [TcEnv.AllowUnboundUniverses; TcEnv.EraseUniverses;
                    TcEnv.Beta; TcEnv.Iota; TcEnv.Zeta;
                    TcEnv.UnfoldOnly [l]] t with
           | None -> TAny
           | Some t' -> if U.term_eq t' t then TAny else ty_of_typ st t')
        (* Section 69.  An external type whose target is a template keeps
           *every* argument, type and value alike, because the template is
           what gives a value argument somewhere to go.  This is the same
           exception {!keeps_param} makes for a realized type and for the same
           reason: the target declaration is hand-written, so its arity is not
           Custard's to choose. *)
        | Tm_fvar fv when Some? (extern_template st (S.lid_of_fv fv)) ->
          let l = S.lid_of_fv fv in
          let args = args |> List.mapi (fun i (a, _) -> template_arg st l i a) in
          TApp (request st { sk_lid = l; sk_args = []; sk_subst = []; sk_holes = 0 },
                args)
        | Tm_fvar fv ->
          (* A type constructor's arguments survive into the [cty] exactly when
             they are types: an index like the [n] of [vec n] has no
             counterpart in the target's type language. *)
          let l = S.lid_of_fv fv in
          let keep = match lookup_lid_typ st l with
                     | Some ((_, k), _) ->
                       fst (U.arrow_formals k)
                       |> List.map (fun b -> not (keeps_param st l b))
                     | None -> [] in
          let r = ty_of_fv st fv (drop_flagged keep args |> List.map fst) in
          (* Section 30.8.  Only once [ty_of_fv] has given up: the head is a
             name applied to arguments and there is no type constructor behind
             it, so it is an ordinary *function returning a type* --
             [get_bundle_impl_type b], the accessor EverParse uses in place of
             the projection section 30.5 handles.  There is no reason for the
             two spellings to differ, and reducing is the same move, with the
             same discipline: it fires only when it changes something, and it
             is allowed to run out of budget, since what it recovers is
             precision over the [any] that would otherwise stand.

             The reduct is fully normal, so a second pass through here cannot
             reduce further and the recursion is one level deep. *)
          if not (TAny? r) then r
          else (match norm_optional st
                        [TcEnv.AllowUnboundUniverses; TcEnv.EraseUniverses;
                         TcEnv.Beta; TcEnv.Iota; TcEnv.Zeta; TcEnv.Weak;
                         TcEnv.HNF; TcEnv.UnfoldUntil S.delta_constant] t with
                | None -> TAny
                | Some t' -> if U.term_eq t' t then TAny else ty_of_typ st t')
        | _ -> TAny))

  (* Section 18.2: the argument supplied for a value-indexed arity, which the
     source writes as a lambda -- [dtuple2 header (fun h -> payload h)].  The
     binders are values, and a value cannot reach a [cty], so the body's own
     translation is the answer; if it does depend on its index the body is a
     [match] or a name and falls through to [any] on its own. *)
  | Tm_abs _ when (let bs, _, _ = U.abs_formals t in
                   bs |> List.for_all (fun (b:S.binder) ->
                           not (Mono.is_type_binder (tcenv st) b))) ->
    let _, body, _ = U.abs_formals t in
    ty_of_typ st body

  | Tm_refine {b} -> ty_of_typ st b.sort
  | Tm_ascribed {tm} -> ty_of_typ st tm
  | Tm_meta {tm} -> ty_of_typ st tm

  (* A type in type position: this is where a higher-kinded or dependent type
     would land.  M1 does not represent those. *)
  | Tm_type _
  | _ -> TAny)

(* A binder of a type constructor's kind that is a type but not a *type
   parameter* -- one of higher kind, such as the [b:a -> Type] of
   [restricted_t] -- has no counterpart in the target's type language, and so
   is dropped both from the constructor's parameters and from every use of it.
   For an inductive that is exactly right, uniform compilation being the
   design (section 5.0), and [FStar.Pervasives.dtuple4] -- whose [b], [c] and
   [d] are all of higher kind -- has to keep coming out as a [dtuple4].  For
   an *abbreviation* it is not, because the body is a type the target does
   write down; see the use in {!ty_of_typ}. *)
and has_unrepresentable_param (st:state) (l:Ident.lident) : ML bool =
  match TcEnv.lookup_sigelt (tcenv st) l with
  | Some { sigel = Sig_let _ } ->
    (match lookup_lid_typ st l with
     | None -> false
     | Some ((_, k), _) ->
       let bs, _ = U.arrow_formals k in
       Prof.timed "is_type_param" (fun () ->
         bs |> List.existsb (fun b ->
           is_type_binder (tcenv st) b && not (Mono.is_type_param (tcenv st) b))))
  | _ -> false

(* Section 56.  Is [l] a type-level *function* -- a [let] returning a type
   whose kind takes value binders -- rather than a type constructor?  The test
   is on the binders actually applied: a value argument is one the target type
   language cannot hold, so {!ty_of_fv} would drop it, and for a [let] that
   means dropping the scrutinee its body matches on.  An inductive is excluded
   by construction, being a [Sig_inductive_typ]; so is an unapplied name,
   which is a type constructor's job and reduces to nothing anyway. *)
and computes_type_from_values (st:state) (l:Ident.lident) (args:S.args) : ML bool =
  match args with
  | [] -> false
  | _ ->
    match TcEnv.lookup_sigelt (tcenv st) l with
    | Some { sigel = Sig_let _ } ->
      (match lookup_lid_typ st l with
       | None -> false
       | Some ((_, k), _) ->
         let bs, _ = U.arrow_formals k in
         let n = List.length args in
         Prof.timed "is_type_param" (fun () ->
           bs |> List.mapi (fun i b -> (i, b))
              |> List.existsb (fun (i, b) ->
                   i < n && not (is_type_binder (tcenv st) b))))
    | _ -> false

(* Which of a type constructor's binders become parameters of the target type.
   Normally only the *type parameters*: a value index like the [n] of [vec n],
   and a binder of higher kind like the [b:a -> Type] of [dtuple4], have no
   counterpart in the target's type language, and uniform compilation (section
   5.0) is free to drop them.

   A *realized* type (section 8.2) is the exception, and it has to be: its
   OCaml declaration is the hand-written one, so its arity is not Custard's to
   choose.  [FStar.Pervasives.dtuple4] is [('a,'b,'c,'d) dtuple4] in
   [FStar_Pervasives.ml] and every use of it has to be applied to four
   arguments -- the three of higher kind simply come out as [any], which is
   what a value of them has no representation *means*. *)
and keeps_param (st:state) (l:Ident.lident) (b:S.binder) : ML bool =
  Prof.timed "is_type_param" (fun () ->
  if is_realized_type st l
  then is_type_binder (tcenv st) b
  else Mono.is_type_param (tcenv st) b)

and is_realized_type (st:state) (l:Ident.lident) : ML bool =
  match Builtins.lookup_rule l with
  | Some Builtins.Rule_realized -> true
  | _ -> false

(* Section 93.  Whether the head of a type has a built-in *representation*
   rule -- the table that says [Pulse.Lib.Array.Core.array t] is a pointer and
   not the record it is defined as.

   Such a rule is read off the head fvar, so it survives exactly as long as
   the name does.  That makes it a floor for any reduction whose result
   Custard is going to compile: unfolding past it does not reveal more of the
   type, it destroys the only thing that says how the type is represented. *)
and has_builtin_type_rule (st:state) (t:term) : ML bool =
  Cons? (builtin_type_rules st t)

(* Section 106.  Every such rule mentioned *anywhere* in a type, and not only
   at its head.

   The head was the whole of it for as long as the type carrying the rule was
   the argument itself.  It is not: [option (array uint32)] has [option] for a
   head, no rule, and an [array] one level down whose element type is the only
   thing telling the two specializations apart.  Read at the head, the guard
   below did not fire, the reduced form [option array'] became the key for
   both, and [option (array uint32)] and [option (array bool)] shared one
   projection -- which C then refused to call on the second, the two structs
   being different types.

   A rule is destroyed by reduction wherever it sits, so the floor has to be
   read wherever it sits. *)
(* Section 109.  And not only where the *written* syntax shows it.  A type
   abbreviation is exactly what makes the name absent: [type pack a = option
   (array a)] mentions no rule at either endpoint of the reduction, the rule
   having been introduced by unfolding [pack] and erased by unfolding [array]
   within the same normalization, so a before/after comparison of what is
   written sees nothing on either side.

   So the walk unfolds as it goes, and stops where a rule is: at a
   rule-carrying head the rule is recorded and the arguments are walked, and
   at any other name the name is unfolded and the result walked instead.
   [UnfoldOnly [l]] unfolds the one name in hand, as section 88 does for the
   same reason, so a chain through a second abbreviation reaches this case
   again for that name -- which is what the fuel is for.  An fvar that does
   not unfold, an inductive being the usual case, falls through to its
   arguments exactly as before.  So does a *value* definition: only a type
   abbreviation can hide a rule, and unfolding a value -- a typeclass
   dictionary builder, typically -- was most of the extraction time on
   OCamlGraph's Pack (see {!has_type_definition}).

   This is the partially normalized form the programmer could have written by
   hand, which is why spelling [option (array element)] out was the
   reporter's working control: the walk now reaches the same place from the
   abbreviation. *)
and builtin_type_rules (st:state) (t:term) : ML (list string) =
  builtin_rules_at st 10 t

and builtin_rules_at (st:state) (fuel:int) (t:term) : ML (list string) =
  let t0 = U.unmeta (U.unascribe t) in
  let sub (args : list (term & S.aqual)) : ML (list string) =
    args |> List.collect (fun (a, _) -> builtin_rules_at st fuel a) in
  match (SS.compress t0).n with
  (* A refinement says nothing about representation and its subject says all
     of it: [(a: array t { live a })] is an array. *)
  | Tm_refine {b} -> builtin_rules_at st fuel b.sort
  | _ ->
    let hd, args = U.head_and_args_full t0 in
    match (U.un_uinst (SS.compress hd)).n with
    | Tm_fvar fv ->
      let l = S.lid_of_fv fv in
      (match Builtins.lookup_rule l with
       | Some (Builtins.Rule_type _) -> Ident.string_of_lid l :: sub args
       | _ ->
         let unfolded =
           if fuel > 0 && has_type_definition st l && FStarC.Syntax.CheckLN.is_ln t0
           then match norm_optional_open st
                        [TcEnv.AllowUnboundUniverses; TcEnv.EraseUniverses;
                         TcEnv.Beta; TcEnv.Iota; TcEnv.UnfoldOnly [l]] t0 with
                | Some t' -> if U.term_eq t' t0 then None else Some t'
                | None -> None
           else None in
         match unfolded with
         | Some t' -> builtin_rules_at st (fuel - 1) t'
         | None -> sub args)
    | _ -> sub args

(* Section 69.  The target spelling of an external type, split into pieces,
   when that spelling is a *template* -- that is, when it mentions any of the
   type's arguments.

   A target with no placeholder is not a template and is not returned here:
   its arguments are invisible to the target and are dropped, which is what an
   external type with a fixed C spelling wants and what every existing one
   relies on. *)
(* Section 138.  The names a declaration's *signature* writes into a
   template-id: the free names of every argument, at a position the target
   spelling mentions, of an application of an external template that occurs
   syntactically in [ts].

   This used to be rule 4d (section 85), which made those names a
   monomorphization demand on every definition, and which unfolded type
   abbreviations to find applications hidden behind them (section 88).  That
   scan ran on every definition of every program, and on EverParse --- which
   declares no template at all --- it was most of the extraction time.  A
   template index is now monomorphized only when the author says so, with
   [@@@monomorphize] on the binder, and rule 5 carries that to the callers as
   for any other [Mono] binder.

   What remains is the one question that still needs the answer: whether a
   [Mono] value binder of an *external* is exempt from error 376 because the
   signature substitutes it into a template-id (section 85.3).  That is asked
   of one signature, so the scan is syntactic: an application hidden behind an
   abbreviation in an external's own signature is not seen, and the binder
   gets 376. *)
and template_index_names (st:state) (ts:list term) : ML (list bv) =
  let acc : ref (list bv) = mk_ref [] in
  ts |> List.iter (fun t ->
    let _ = Visit.visit_term false (fun t ->
      (match (SS.compress t).n with
       | Tm_app _ ->
         let hd, args = U.head_and_args_full t in
         (match (U.un_uinst (SS.compress hd)).n with
          | Tm_fvar fv ->
            (match extern_template st (S.lid_of_fv fv) with
             | Some ps ->
               let mentioned (i:int) : ML bool =
                 ps |> List.existsb (fun p -> match p with
                                              | TP_arg j -> j = i
                                              | TP_lit _ -> false) in
               args |> List.iteri (fun i (a, _) ->
                 if mentioned i && not (Mono.is_type_term (tcenv st) a)
                 then acc := FlatSet.elems (Free.names a) @ !acc)
             | None -> ())
          | _ -> ())
       | _ -> ());
      t) t in
    ());
  !acc

(* Section 89, as revised by section 138.  The names of a declaration's
   parameters, in the order {!binder_classes} classifies them, so that error
   390 can say which of them is [Mono].  [None] when there is no declaration
   to look at, which is the lifted-local case. *)
and decl_param_names (st:state) (l:Ident.lident) : ML (option (list string)) =
  let names (bs:binders) : ML (list string) =
    bs |> List.map (fun (b:S.binder) -> Ident.string_of_id b.binder_bv.ppname) in
  match TcEnv.lookup_sigelt (tcenv st) l
        |> Option.map (fun se -> fixup_extract_as (fixup_normalize_for_extraction st se)) with
  | Some se ->
    (match se.sigel with
     | Sig_let {lbs=(_, lbs)} ->
       (match lbs |> List.tryFind (fun lb ->
                match lb.lbname with
                | Inr fv -> Ident.lid_equals (S.lid_of_fv fv) l
                | Inl _ -> false) with
        | Some lb -> let bs, _, _ = U.abs_formals lb.lbdef in Some (names bs)
        | None -> None)
     | Sig_declare_typ {t} ->
       Some (names (fst (Mono.arrow_formals_unfold (tcenv st) t)))
     | _ -> None)
  | None -> None

and extern_template (st:state) (l:Ident.lident) : ML (option (list tmpl_piece)) =
  (* Both routes, as everywhere a rule is wanted: the attribute on the
     declaration itself, and the built-in table for the names ulib does not
     annotate. *)
  let rule = match TcEnv.lookup_sigelt (tcenv st) l with
             | Some se ->
               (match Builtins.rule_of_attributes se.sigattrs with
                | Some r -> Some r
                | None -> Builtins.lookup_rule l)
             | None -> Builtins.lookup_rule l in
  match rule with
  | Some (Builtins.Rule_extern x) ->
    (match x.Builtins.x_name with
     | Some s -> let ps = template_of_string s in
                 if is_template ps then Some ps else None
     | None -> None)
  | _ -> None

(* A template's *value* argument, reduced to the constant the target will see.

   The reduction is the compile-time one (section 26), because that is what
   this is: a C++ non-type template argument is required to be a constant
   expression, so an argument that does not reduce to a constant is not an
   argument the target can take, and saying so here is better than emitting a
   template-id the C++ compiler rejects.

   The wrappers peeled afterwards are the ones an index normally arrives in.
   [Ghost.hide] because a size index is usually erased -- it is erased in
   *F**, which is exactly why it can be a compile-time argument -- and
   [uint_to_t] because a machine-integer index reduces to that and not to a
   literal.  The width is dropped with the wrapper: a template argument is
   spelled by its value, and the parameter's declared type is the template's
   business, not the argument's. *)
and const_of_arg (st:state) (t:term) : ML (option constant) =
  (* Section 86.  [unlazy_emb] for the reason {!expr_of_term} gives: a closed
     arithmetic expression comes back from the normalizer as an *embedding*
     rather than as a constant, so the reduct of [SZ.v (uint_to_t 16)] is a
     [Tm_lazy] and not a [Tm_constant].  Without this the recogniser says
     there is no constant while [show] -- which forces the thunk -- prints
     [16], and the diagnostic contradicts itself. *)
  let t = U.unmeta (U.unascribe (U.unlazy_emb t)) in
  let h, args = U.head_and_args_full t in
  (* The [()] a precondition leaves behind is not an argument to look in.
     [uint_to_t] is [x:nat{fits x} -> Pure t ...], so on this compiler its
     application is [uint_to_t 16 ()] and its *last* argument -- which is what
     the wrappers below peel -- is the squash witness.  [const_of_arg] then
     reported the index of [std::bitset<16>] as [()] and raised error 390
     about a template argument the source never wrote. *)
  let args = args |> List.filter (fun (a, _) ->
    match (SS.compress (U.unmeta (U.unascribe (U.unlazy_emb a)))).n with
    | Tm_constant Const_unit -> false
    | _ -> true) in
  (* Section 92.  [X.v] is the inverse of [X.uint_to_t], and after a local
     [let] is delta-reduced the constant comes back spelled as the pair
     rather than as the lazy embedding above: [FStar.SizeT.v
     (FStar.SizeT.uint_to_t 16)].  Recognising the *pair* rather than [v]
     alone is what makes this sound -- [v] applied to anything else is a
     projection out of a value and not a constant, and a bare integer
     literal is not an inhabitant of the machine-integer type [v] takes. *)
  let inverse_pair (a:term) : ML bool =
    let ih, _ = U.head_and_args_full
                  (U.unmeta (U.unascribe (U.unlazy_emb a))) in
    match (SS.compress ih).n with
    | Tm_fvar ifv ->
      let inm = Ident.string_of_lid (S.lid_of_fv ifv) in
      FStarC.Util.ends_with inm ".uint_to_t" ||
      FStarC.Util.ends_with inm ".int_to_t" ||
      FStarC.Util.ends_with inm ".__uint_to_t" ||
      FStarC.Util.ends_with inm ".__int_to_t"
    | _ -> false in
  match (SS.compress h).n with
  | Tm_constant c -> constant_of_sconst c
  | Tm_fvar fv ->
    let nm = Ident.string_of_lid (S.lid_of_fv fv) in
    (match List.rev args with
     | (a, _) :: _ when nm = "FStar.Ghost.hide" || nm = "FStar.Ghost.reveal" ||
                     FStarC.Util.ends_with nm ".uint_to_t" || FStarC.Util.ends_with nm ".int_to_t" ||
                     FStarC.Util.ends_with nm ".__uint_to_t" || FStarC.Util.ends_with nm ".__int_to_t" ->
       const_of_arg st a
     | (a, _) :: _ when (FStarC.Util.ends_with nm ".v" ||
                         FStarC.Util.ends_with nm ".__v") &&
                        inverse_pair a ->
       const_of_arg st a
     | _ -> None)
  | _ -> None

(* Section 89, as corrected by section 91.  The part of error 390 that says
   *why* the index is still a runtime value.

   The message already said what the argument reduced to and which
   declaration it was reached from, and that was enough to establish that
   something was wrong and not enough to establish what.  A free variable in
   the reduct means some declaration has the index as a runtime parameter, and
   there are four ways for that to happen.  Three concern a declaration's
   parameters -- the enclosing one's, demanded or not, and the external's own
   -- and the fourth is a name that is a parameter of neither, left behind by
   a definition that was inlined into this one.

   §89 had only the first three and decided between them by *absence*: a name
   not among the enclosing declaration's parameters was taken to be the
   external's.  That is not evidence.  A nullary root -- which is how a
   whole-program entry point is often written -- has no parameters at all, so
   every 390 raised under one came out as the external's fault by
   construction.  The external's binders are now looked up and the membership
   is positive, which is what makes the fourth case visible rather than
   silently absorbed into the third.

   Section 138: the enclosing declaration's parameter is now told apart by its
   classification, since a template index is [Mono] only when the author
   marks it so. *)
and extern_binder_names (st:state) (l:Ident.lident) : ML (list string) =
  match TcEnv.lookup_sigelt (tcenv st) l with
  | Some ({ sigel = Sig_declare_typ {t} }) ->
    let bs, _ = Mono.arrow_formals_unfold (tcenv st) t in
    bs |> List.map (fun (b:S.binder) -> Ident.string_of_id b.binder_bv.ppname)
  | _ -> []

(* The declaration whose *type* is being compiled where the error was raised:
   the innermost request, which is not in general the definition being
   extracted.  It is the one whose codomain can carry the template, and so the
   only one whose binders it is meaningful to ask about.  [None] when it *is*
   the enclosing definition, in which case there is no second declaration and
   the third case cannot apply. *)
and compiled_decl (st:state) : ML (option Ident.lident) =
  match !st.chainlids with
  | h :: _ ->
    (match !st.cur_lid with
     | Some c when Ident.lid_equals c h -> None
     | _ -> Some h)
  | [] -> None

(* What Custard already knows about a name it could not reduce away.  A free
   variable is not an opaque thing: the extractor is standing inside the
   definition that binds it, and the three maps it keeps while it walks say
   which kind of binding it is.  Saying so costs nothing and is the difference
   between "somewhere" and a place to look. *)
and name_provenance (st:state) (v:bv) : ML string =
  let key = show v.index in
  if Some? (HashTable.try_find st.defbinders key)
  then " (a binder of the definition being extracted)"
  else match HashTable.try_find st.letdefs key with
       | Some d -> " (a local let, bound to: " ^ show d ^ ")"
       | None ->
         if Some? (HashTable.try_find st.effletdefs key)
         then " (a local let bound to an effectful computation)"
         else " (not a binder of this definition, not a local let: it comes \
               from a definition that was inlined away)"

and template_scan_diagnosis (st:state) (l:Ident.lident) (a:term)
  : ML (list Pprint.document) =
  let freev = FlatSet.elems (Free.names a) in
  let free = freev |> List.map (fun (v:bv) -> Ident.string_of_id v.ppname) in
  if Nil? free then [] else
  let dedup (xs:list string) : ML (list string) =
    List.fold_left (fun acc x -> if List.mem x acc then acc else acc @ [x])
                   [] xs in
  let names = String.concat ", " (dedup free) in
  let provenance : list Pprint.document =
    freev |> List.map (fun (v:bv) ->
      text ("  " ^ Ident.string_of_id v.ppname ^ name_provenance st v)) in
  match !st.cur_lid with
  | None ->
    [text ("The index mentions " ^ names ^ ", and it is reached from a \
           lifted local function, which has no declaration to mark: only a \
           top-level declaration's parameters can be [@@@monomorphize].")]
  | Some cur ->
    match decl_param_names st cur with
    | None -> []
    | Some params ->
      (* Section 91.  Absence from the enclosing declaration's parameters is
         not evidence that the *external* has the name, so the external's own
         binders are looked up and the membership is positive. *)
      let rec mono_in (n:string) (ps:list string) (cs:list bclass) : ML bool =
        match ps, cs with
        | p :: ps, c :: cs -> (p = n && Mono? c) || mono_in n ps cs
        | _ -> false in
      let cs = binder_classes st cur in
      let is_mono (n:string) : ML bool = mono_in n params cs in
      let dl = compiled_decl st in
      let ext = match dl with
                | Some d -> extern_binder_names st d
                | None -> [] in
      let owned  = free |> List.filter (fun n -> List.mem n params) in
      let inext  = free |> List.filter (fun n -> not (List.mem n params) &&
                                                 List.mem n ext) in
      let orphan = free |> List.filter (fun n -> not (List.mem n params) &&
                                                 not (List.mem n ext)) in
      let missing = owned |> List.filter (fun n -> not (is_mono n)) in
      if Cons? orphan
      then
        (* The name belongs to neither declaration, which leaves only one
           place it can have come from: a definition that was inlined into
           this one, whose binder survived the inlining as a free variable
           here.  It is not a declaration's parameter, so no annotation can
           reach it. *)
        [text ("The index mentions " ^ String.concat ", " (dedup orphan) ^
               ", which is a parameter of neither " ^
               Ident.string_of_lid cur ^ " nor " ^
               (match dl with
                | Some d -> "the declaration whose type is being compiled, " ^
                            Ident.string_of_lid d
                | None -> "any other declaration: nothing else is being \
                           compiled here") ^ ".");
         text "So it came from a definition that was inlined into this one \
               and whose binder outlived the inlining.  Only a parameter of \
               a declaration can be [@@@monomorphize], and this is not one \
               of either.";
         text "What Custard knows about the name:"]
        @ provenance
      else if Cons? inext
      then
        [text ("The index mentions " ^ String.concat ", " (dedup inext) ^
               ", which is a parameter of " ^
               (match dl with Some d -> Ident.string_of_lid d | None -> "?") ^
               ", the declaration whose type is being compiled here: its own \
               codomain writes its own parameter into the template-id.");
         text "So the index was never substituted, and the caller's \
               specialization cannot help: an external that writes its own \
               parameter into a template-id has to have that parameter \
               marked [@@@monomorphize] on its own declaration."]
      else if Nil? missing
      then
        [text ("The index mentions " ^ names ^ ", which is \
               [@@@monomorphize] in " ^ Ident.string_of_lid cur ^ ".");
         text "So this declaration is monomorphic in it, and the value that \
               is not constant was supplied by a caller rather than left \
               behind here.  The request chain below is where to look."]
      else
        [text ("The index mentions " ^ String.concat ", " (dedup missing) ^
               ", which is a runtime parameter of " ^
               Ident.string_of_lid cur ^ ".");
         text "Custard does not infer that a template index has to be known \
               at extraction time: mark the parameter [@@@monomorphize], and \
               its callers will be specialized on the value they pass."]

and template_arg (st:state) (l:Ident.lident) (i:int) (a:term) : ML cty =
  if Mono.is_type_term (tcenv st) a then ty_of_typ st a
  else
    let a' = match norm_optional st compile_time_steps a with
             | Some t -> t
             | None -> a in
    (* Also here, and not only inside [const_of_arg]: the error below prints
       [a'], and the printer and the recogniser have to be shown the same
       term or the message describes a term nobody rejected. *)
    let a' = U.unlazy_emb a' in
    (* Section 92.  A local [let] is not a runtime parameter, it is a name for
       a value section 3.2b can already see through -- but [unfold_lets] was
       only ever run on a monomorphization argument, and a template index took
       a different path here.  So an index bound to a constant one line above
       its use reduced to a free variable and was rejected as unknown, while
       the message built for it resolved the very same binding to report where
       the name came from.  Tried second, and only if the argument is not
       already constant, so nothing that used to work pays for it. *)
    let a' = match const_of_arg st a' with
             | Some _ -> a'
             | None ->
               let u = unfold_lets st false 100 a' in
               if U.term_eq u a' then a'
               else (match norm_optional st compile_time_steps u with
                     | Some t -> U.unlazy_emb t
                     | None -> U.unlazy_emb u) in
    match const_of_arg st a' with
    | Some c -> TConst c
    | None ->
      custard_error st E.Error_CustardBadTemplateArg ([
        text ("Custard: argument " ^ show i ^ " of the external type " ^
              Ident.string_of_lid l ^
              " is a value, and it does not reduce to a constant.");
        text "The target spelling of this type is a template, so its \
              arguments are written into a template-id; a non-type template \
              argument has to be a constant expression, and one that is only \
              known at run time is not.";
        text ("What it reduced to was: " ^ show a');
        (* Section 72.3.  The request chain below says which specializations
           led here, and on a whole-module run it can be empty or a single
           root -- neither of which identifies the *declaration* that still
           has the index as a runtime parameter, which is the only thing the
           reader can act on.  [st.cur] is that declaration, and it costs one
           line to say so. *)
        text ("It is reached while extracting " ^ string_of_name !st.cur ^
              ", which is where the index is still a runtime value.");
      ] @ template_scan_diagnosis st l a' @ [
        text "Either make the argument compile-time known, or drop the \
              placeholder for it from the [@@custard_extern] string, which \
              makes the argument invisible to the target." ]);
      TAny

(* Type constructors are compiled uniformly in their parameters (section 5.0),
   so an inductive is never specialized: it is always requested with an empty
   key. *)
and ty_of_fv (st:state) (fv:fv) (args:list term) : ML cty =  let l = S.lid_of_fv fv in
  if Ident.lid_equals l PC.unit_lid then TUnit
  else
    let args = List.map (ty_of_typ st) args in
    (* Section 8: a type with a custom rule has a representation fixed outside
       F*, so it is never requested and its F* definition is never seen. *)
    match Builtins.lookup_rule l with
    | Some (Builtins.Rule_type f) -> f args
    | _ -> TApp (request st { sk_lid = l; sk_args = []; sk_subst = []; sk_holes = 0 }, args)

(* -------------------------------------------------------------------- *)
(* Terms                                                                *)
(* -------------------------------------------------------------------- *)

and constant_of_sconst (c:sconst) : ML (option constant) =
  match c with
  | Const_unit -> Some CUnit
  | Const_bool b -> Some (CBool b)
  (* The base is kept here, unlike in a key: a literal written [0xFF] should
     come out [0xFF] in the generated C.  It is not part of the value, which
     is why [Const_int] and [CInt] both carry the two separately. *)
  | Const_int (v, b) -> Some (CInt (v, b, None))
  | Const_machine_int (v, b, sg, w) ->
    Some (CInt (v, b, Some (sg, iwidth_of_width w)))
  | Const_char c -> Some (CChar c)
  | Const_string (s, _) -> Some (CString s)
  | _ -> None

and ty_of_constant (st:state) (c:constant) : ML cty =
  let prim (l:Ident.lident) : ML cty = TApp (request st { sk_lid = l; sk_args = []; sk_subst = []; sk_holes = 0 }, []) in
  match c with
  | CUnit -> TUnit
  | CBool _ -> prim PC.bool_lid
  | CInt (_, _, None) -> prim PC.int_lid
  | CInt (_, _, Some sw) -> TInt sw
  | CFloat (_, fw) -> TFloat fw
  | CChar _ -> prim PC.char_lid
  | CString _ -> prim PC.string_lid

and is_data_ctor (fv:fv) : ML bool =
  match fv.fv_qual with
  | Some Data_ctor
  | Some (Record_ctor _) -> true
  | _ -> false

(* Section 30.10.  The head of an application, when it is a name that has
   asked for its applications to be evaluated rather than compiled. *)
and compile_time_head (st:state) (t:term) : ML (option Ident.lident) =
  let hd, _ = U.head_and_args_full t in
  match (U.un_uinst (SS.compress hd)).n with
  | Tm_fvar fv ->
    let l = S.lid_of_fv fv in
    ensure_lid_available st l;
    if TcEnv.fv_has_attr (tcenv st) fv PC.custard_compile_time_attr
    then Some l else None
  | _ -> None

and expr_of_term (st:state) (t:term) : ML expr =
  Prof.timed "expr" (fun () ->
  (* [unlazy_emb] before anything else: reducing a closed arithmetic
     expression leaves the result as an *embedding* rather than as a
     constant, so [-1] arrives as a [Tm_lazy] and would otherwise fall
     through to the erasure catch-all below and become [()]. *)
  let t = SS.compress (U.unlazy_emb t) in
  (* Section 30.10.  Custard does not evaluate closed terms on its own
     initiative: a program that computes something at run time means to.  But a
     definition may say that it exists only to produce a constant, and then
     evaluating it is the whole of its compilation.

     The promise is checked, not assumed.  If the head survives reduction the
     argument was not known after all, and saying so names the definition and
     the chain that reached it -- far better than quietly compiling a
     [list char] into a C program, which is what happens without the
     attribute. *)
  let t =
    match compile_time_head st t with
    | None -> t
    | Some l ->
      (* The promise is checked before it is used, and the check is on the
         term as written rather than on the reduct.  Unfolding removes the
         head whether or not anything was computed -- [string_length s] for an
         unknown [s] reduces to the [match] in its body, which is headed by
         nothing at all -- so a head test after the fact would pass exactly
         the case it exists to catch.  What decides the question is whether
         the arguments are known, and that is visible up front. *)
      let free = Free.names t in
      if not (FlatSet.is_empty free) then
        custard_error st E.Error_CustardNotCompileTime [
          text (Ident.string_of_lid l ^ " is marked [@@custard_compile_time], but this application of it depends on a runtime value.");
          text ("The attribute is a promise that every application is known at extraction time; this one is not, because it mentions " ^
                String.concat ", " (List.map (fun (b:bv) -> show b.ppname) (FlatSet.elems free)) ^ ".");
          text "Either the definition should be compiled rather than evaluated, in which case remove the attribute, or the caller should be applying it to a constant."
        ]
      else
      let t' = norm_bounded st ("an application of " ^ Ident.string_of_lid l)
                            compile_time_steps t in
      (match compile_time_head st t' with
       | Some _ ->
         (* Closed and still stuck: a definition it needs was hidden behind an
            interface, so delta had nothing to unfold. *)
         custard_error st E.Error_CustardNotCompileTime [
           text (Ident.string_of_lid l ^ " is marked [@@custard_compile_time], but this application of it does not reduce, although its arguments are all known.");
           text "Some definition it needs is abstract in the interface it was loaded through."
         ]
       | None -> SS.compress (U.unlazy_emb t')) in
  match t.n with
  | Tm_constant c ->
    (match constant_of_sconst c with
     | Some c -> mk (EConst c) (ty_of_constant st c) E_Pure
     | None -> unit_expr)

  | Tm_bvar b
  | Tm_name b ->
    (match lifted_ref st b with
     | Some e -> e
     | None ->
       let ty = ty_of_typ st b.sort in
       let ty =
         if TAny? ty then
           match HashTable.try_find st.lettys (show b.index) with
           | Some ty' -> ty'
           | None -> ty
         else ty in
       mk (EVar (name_of_bv b)) ty E_Pure)

  | Tm_uinst (t, _) -> expr_of_term st t

  | Tm_fvar fv -> app_of_fv st fv []

  | Tm_abs _ ->
    let bs, body, rc = U.abs_formals t in
    (* Section 7.5: reify the body against the lambda's own residual effect,
       before translating it.  After this the body is a term of the effect's
       representation type -- a function expecting the proofstate -- and the
       lambda is pure. *)
    (* Whether the lambda's *codomain* is impure, read off the residual effect
       before the reification below erases the evidence.  A reified [Tac] body
       is a function of the proofstate and so is pure, which is the honest
       answer about the term in hand and the wrong one for the guard further
       down: what that guard asks is whether a caller can be holding the arrow
       this lambda's last binder stands in front of, and [Mono.keep_thunk]
       answers it from the unreified comp.  The two have to agree -- the call
       site filters its spine by [Mono.erased_binders_unfold], which is
       [keep_thunk] over the local's sort -- or a saturated call goes out with
       one argument more than the lambda has binders. *)
    let reified_codomain =
      match rc with
      | Some rc -> Effects.is_reifiable (tcenv st) rc.residual_effect
      | None -> false in
    let body =
      match rc with
      | Some rc ->
        reify_in (tcenv st) body rc.residual_effect
      | None -> body in
    let body = expr_of_term st body in
    let flags =
      let flags = bs |> List.map (Mono.is_erased_binder (tcenv st)) in
      (* Same guard as [Mono.keep_thunk], and both of its clauses.  A lambda
         whose binders all vanish stops being a lambda: its effects then run
         where it is built rather than where it is applied -- and, even when
         there are none, whatever it is passed to is still expecting a
         function.  A reified [let] whose bound variable is a proof is exactly
         that: the continuation [fun (tok:squash p) -> k] is [tac_bind]'s
         second argument, and [tac_bind] is polymorphic, so nothing there
         drops an argument to match.

         Section 127.  And a lambda that loses its *last* binder in front of
         an impure body stops being the arrow a partial application of it was
         holding.  The purity read here is the body's own, which is Custard's
         answer and not F*'s -- the same distinction [Mono.impure_codomain]
         makes on a comp, arrived at by having already translated the body --
         together with [reified_codomain], which is that same question asked
         of the effect the reification consumed. *)
      let flags =
        let all_erased = Cons? flags && List.for_all (fun b -> b) flags in
        let last_erased = (match List.rev flags with
                           | f :: _ -> f | [] -> false) in
        (* And [keep_thunk]'s third condition, which is the one the arrow is
           filtered by: only an *explicit* last binder can be the one a
           partial application stopped in front of, because F* instantiates an
           implicit at every application site.  Without it the two sides part
           company on a Pulse [fn] whose last binder is an erased implicit --
           [l2r_leaf_writer]'s [#v: erased bytes] -- where the arrow deletes
           it and the lambda keeps it, and karamel rejects the local whose
           annotation has one binder fewer than its value. *)
        let last_explicit =
          match List.rev bs with
          | b :: _ -> not (S.is_bqual_implicit_or_meta b.binder_qual)
          | [] -> false in
        if last_erased
           && (all_erased || ((reified_codomain || not (is_pure body.eff))
                              && last_explicit))
        then (match List.rev flags with
              | _ :: r -> List.rev (false :: r)
              | [] -> flags)
        else flags in
      (* Section 135: a lambda is a heap closure, and keeps them all. *)
      if heap_closures () then List.map (fun _ -> false) flags else flags in
    (* Section 5.2's rule, as in [branch_of_branch] and [extract_letbinding]:
       a binder dropped here is one the body may still name, and its erased
       occurrences sit where the erasure left [unit], so [()] is the closure
       the body is owed.

       Only a binder the body actually names, though.  The rebinding is a
       repair and not a rule: every one of these costs the body its shape,
       and a definition whose body stops being a single field access stops
       being inlined at its call sites.  That is not academic --
       [__proj__Mkrec_t__item__fld] and [__proj__Mkht_t__item__hashf] drop
       erased binders here and name none of them, and binding them anyway
       turned both projectors into top-level functions that their call sites
       then reached by *partial* application: an error 368 for the C backend,
       and a [Mkht_t] in the OCaml output where a field access belonged. *)
    let body =
      List.fold_right (fun (b:S.binder) acc ->
        { acc with e = ELet (name_of_bv b.binder_bv, TUnit, unit_expr, acc) })
        (keep_flagged flags bs |> List.filter (fun b ->
           occurs (name_of_bv b.binder_bv) body)) body in
    let bs = drop_flagged flags bs in
    (* Section 72.2, as in [extract_letbinding]: a binder the guard above put
       back is there for the arity and carries nothing, so [unit] is its type
       and not whatever its sort says. *)
    let bs = bs |> List.map (fun b ->
      { b_name = name_of_bv b.binder_bv;
        b_ty = if Mono.is_erased_binder (tcenv st) b then TUnit
               else ty_of_typ st b.binder_bv.sort }) in
    (match bs with
     | [] -> body
     | _ ->
       (* Give the lambda an arrow type: it is what tells a caller reached
          through a variable which effects applying it will run (section 7.3). *)
       let ty = List.fold_right (fun b (ty, e) -> (TArrow (b.b_ty, e, ty), E_Pure))
                                bs (body.ty, body.eff) |> fst in
       mk (EFun (bs, body)) ty E_Pure)

  | Tm_app _ ->
    let hd, args = U.head_and_args_full t in
    (match (U.un_uinst hd).n with
     | Tm_fvar fv -> app_of_fv st fv args

     (* Section 7.5: a [reify e] that survived the normalizer -- typically
        because it was written by hand, as the tactic library does -- is
        performed here.  It is not a function and has no value of its own; the
        result is [e]'s representation, applied to whatever [reify e] was
        applied to. *)
     | Tm_constant (Const_reify (Some l)) when Cons? args ->
       let e0 = args |> List.hd |> fst in
       let e = reify_in (tcenv st) e0 l in
       expr_of_term st (S.mk_Tm_app (TcUtil.remove_reify e) (List.tl args) t.pos)

     | _ ->
       let hd_term = hd in
       let erasable = match (SS.compress hd_term).n with
                      | Tm_name bv -> erasable_result st bv.sort args
                      | _ -> false in
       if erasable then unit_expr else
       let hd = expr_of_term st hd in
       (* No declaration to consult, so the filter has to come from the head's
          own type; a head we cannot type is left alone. *)
       (* Unfolding, not the plain [erased_binders]: this filters a *call
          spine*, and a call runs straight through an abbreviation that the
          local's sort stops at.  Section 18.1. *)
       let sort = match (SS.compress hd_term).n with
                  | Tm_name bv -> Some bv.sort
                  | _ -> None in
       let flags = match sort with
                   | Some t -> Mono.erased_binders_unfold (tcenv st) t
                   | None -> [] in
       (* Section 127.  A binder [keep_thunk] put back is still a binder, and
          the argument for it is [()] -- exactly as [value_args] supplies one
          for a top-level call.  Dropping it instead would make a *saturated*
          call partial, which is the mirror image of the miscompilation that
          rule exists to prevent, and the C backend reports it as a partial
          application with no representation. *)
       let ufs = match sort with
                 | Some t -> drop_flagged flags (Mono.unit_binders (tcenv st) t)
                 | None -> [] in
       (* A head with no type to consult -- a [match], a lambda left over from
          beta-reducing a specialized definition -- still must not be given
          the arguments its callee has no binder for.  That is
          [is_erased_term] and not just [is_type_term]: a proof-irrelevant
          argument is deleted by exactly the same rule as a type, and one left
          behind is emitted as an unbound term variable.  Section 80.  A
          position [ufs] speaks for is exempt: it is kept deliberately, and
          the term the source wrote for it is not consulted. *)
       let rec keep (ufs:list bool) (sp0:S.args) : ML S.args =
         match ufs, sp0 with
         | true :: ufs, a :: sp -> a :: keep ufs sp
         | _ :: ufs, a :: sp ->
           if Mono.is_erased_term (tcenv st) (fst a)
           then keep ufs sp else a :: keep ufs sp
         | [], a :: sp ->
           if Mono.is_erased_term (tcenv st) (fst a)
           then keep [] sp else a :: keep [] sp
         | _, [] -> [] in
       (* [ufs] has to be narrowed with the spine, or the [()] would land at
          the wrong index once an erased argument before it has gone. *)
       let rec narrow (ufs:list bool) (sp0:S.args) : ML (list bool) =
         match ufs, sp0 with
         | u :: ufs', a :: sp ->
           if not u && Mono.is_erased_term (tcenv st) (fst a)
           then narrow ufs' sp else u :: narrow ufs' sp
         | _ -> [] in
       let args =
         if heap_closures () then
           (* Section 135.  Calling a heap closure: nothing is dropped, and
              an erased argument is passed as [()]. *)
           let ufs = match sort with
                     | Some t -> Mono.unit_binders (tcenv st) t
                     | None -> [] in
           heap_args st ufs args
         else
           let args0 = drop_flagged flags args in
           let ufs = narrow ufs args0 in
           let args = keep ufs args0 in
           conform_args st hd.ty (value_args st ufs args) in
       (match args with
        | [] -> hd
        | _ ->
          let n = List.length args in
          let e = List.fold_left (fun e a -> join_eff e a.eff)
                                 (join_eff hd.eff (apply_eff st hd.ty n)) args in
          (* A lambda-lifted local ({!lifted_ref}) is its declaration
             partially applied to its captures, and a call to it is a direct
             call taking the captures first, not a closure built only to be
             applied (section 5.10). *)
          let lifted = match (SS.compress hd_term).n with
                       | Tm_name bv -> Some? (lifted_ref st bv)
                       | _ -> false in
          (match hd.e with
           | EApp (f, caps) when lifted && EQual? f.e ->
             mk (EApp (f, caps @ args)) (apply_result st hd.ty n) e
           | _ -> mk (EApp (hd, args)) (apply_result st hd.ty n) e)))

  | Tm_let {lbs=(true, lbs); body} -> lift_letrec st lbs body

  | Tm_let {lbs=(false, [lb]); body} ->
    (match lb.lbname with
     | Inl bv ->
       let bv, body = SS.open_term_bv bv body in
       let bv, body = rename_let_bv t bv body lb.lbattrs in
       if inlinable_local st lb then
         (* Section 5.11: a local function is substituted at its uses rather
            than compiled as a closure, so that each use instantiates its type
            and its [Mono] arguments concretely. *)
         expr_of_term st (norm_bounded st "an inlined local function"
                            local_inline_steps
                                      (SS.subst [NT (bv, U.unmeta lb.lbdef)] body))
       else
       let erased_lb = TcUtil.must_erase_for_extraction (tcenv st) lb.lbtyp &&
                       U.is_pure_or_ghost_effect lb.lbeff in
       let def = U.unmeta lb.lbdef in
       if not erased_lb && Options.codegen_name () = "Cherry" &&
          Tm_abs? (SS.compress def).n &&
          (let xs, _, _ = U.abs_formals def in
           let bs, _ = local_formals st lb.lbtyp (List.length xs) in
           List.length bs >= List.length xs) then begin
         (* Section 5.10: on Cherry, a local function that is not inlined is
            lambda-lifted, just like a local [let rec].  A call to it is then
            a direct call taking its captures as arguments, which allocates
            no closure, and in tail position is a tail call; a closure would
            have to be released after the call returned.  Only when its type
            shows an arrow for each binder of the definiens: the lifted
            declaration's signature comes from the type. *)
         HashTable.add st.letdefs (show bv.index) lb.lbdef;
         lift_locals st [{ lb with lbname = Inl bv; lbdef = def }] body
       end else
       let e1 = if erased_lb then unit_expr else expr_of_term st lb.lbdef in
       (* Section 3.2b: remember what the variable stands for, so that a
          [Mono] argument written as [d] is judged by [d]'s definition rather
          than rejected as a runtime parameter.  Only pure definitions: an
          effectful one is evaluated by the [let] that stays behind, and
          baking it into a specialization as well would run it twice.  The
          test is Custard's own classification (section 7) rather than
          [lbeff], which in an [ML] function reports [ML] for a perfectly pure
          right-hand side. *)
       if e1.eff = E_Pure then
         HashTable.add st.letdefs (show bv.index) lb.lbdef
       else HashTable.add st.effletdefs (show bv.index) ();
       (* The annotation the typechecker left is authoritative when it says
          anything at all; a [--lax] run often leaves nothing, and then the
          right-hand side's own type is the better answer. *)
       (* Section 72.2.  An erased binding has been replaced by [()], so its
          type is [unit] and not the one the annotation carries.  A [ghost fn]
          local is the case that showed this: the annotation is a function
          type, so the [let] was emitted as a function-typed variable holding
          a unit, which the IR accepts and C does not. *)
       let lty = if erased_lb then e1.ty else
                 let lty = ty_of_typ st lb.lbtyp in
                 if TAny? lty then e1.ty else lty in
       let e1 = conform_lambda st lty e1 in
       HashTable.add st.lettys (show bv.index) lty;
       let e2 = expr_of_term st body in
       mk (ELet (name_of_bv bv, lty, e1, e2)) e2.ty (join_eff e1.eff e2.eff)
     | Inr _ ->
       (* A top-level binding cannot appear here. *)
       expr_of_term st body)

  | Tm_match {scrutinee; brs} ->
    let scrut = expr_of_term st scrutinee in
    let brs = brs |> List.map (branch_of_branch st) in
    let e = List.fold_left (fun e (_, g, b) ->
              join_eff e (join_eff b.eff (match g with None -> E_Pure | Some g -> g.eff)))
              scrut.eff brs in
    let ty = arms_type st (brs |> List.map (fun (_, _, (b:expr)) -> b.ty)) in
    mk (EMatch (scrut, brs)) ty e

  | Tm_ascribed {tm} -> expr_of_term st tm
  | Tm_meta {tm} -> expr_of_term st tm

  (* A static quotation is a *value* of type [term]: the syntax tree it
     quotes has to be rebuilt at runtime.  Reflection already knows how --
     embed the term's view and apply [pack_ln] to it -- so the quotation is
     turned into that ordinary term and extracted like any other, exactly as
     [FStarC.Extraction.ML.Term] does.  A bound variable is either a genuine
     [Tv_BVar] node of the quoted syntax or an antiquotation hole, in which
     case what fills it is a term of the *enclosing* program. *)
  | Tm_quoted (_, { qkind = Quote_dynamic }) ->
    mk (EAbort "Custard: cannot evaluate open quotation at runtime") TAny E_Impure

  | Tm_quoted (qt, { qkind = Quote_static; antiquotations = (shift, aqs) }) ->
    let repack (tv:term) : ML expr =
      expr_of_term st
        (U.mk_app (RC.refl_constant_term RC.fstar_refl_pack_ln) [S.as_arg tv]) in
    (match R.inspect_ln qt with
     | RD.Tv_BVar bv ->
       if bv.index < shift
       then repack (EMB.embed (RD.Tv_BVar bv) t.pos None EMB.id_norm_cb)
       else expr_of_term st (S.lookup_aq bv (shift, aqs))
     | tv ->
       repack (EMB.embed #_ #(RE.e_term_view_aq (shift, aqs)) tv t.pos None
                 EMB.id_norm_cb))

  (* A lazy node stands for a value the compiler holds natively.  Most of them
     do have syntax and [unfold_lazy] produces it: an embedded [fv] unfolds to
     the [pack_fv [\"FStar\"; ...]] that rebuilds it, which is code and extracts
     like any other.  [unlazy_emb] at the top of this function has already
     handled the [Lazy_embedding] kind, so this is the rest; unfolding is tried
     exactly once, because [unfold_lazy] hands back what it was given when
     there is nothing to unfold and looping is the other failure mode.

     What is left over is a value with no syntax at all -- an OCaml object some
     primitive step produced.  There is nothing to emit for it, and quietly
     emitting [()] instead is a miscompilation that typechecks only by
     accident, which is how {!custard_norm_steps} came to drop [Primops]. *)
  | Tm_lazy i ->
    let u = U.unfold_lazy i in
    (match (SS.compress u).n with
     | Tm_lazy _ ->
       custard_error st E.Error_CustardUnrepresentableValue [
         text "Custard reached a value with no syntactic representation.";
         text ("The term was: " ^ truncate_msg (show t));
         text "This is a value produced by a primitive implementation rather than by the program, so there is no code to generate for it."
       ]
     | _ -> expr_of_term st u)

  (* Types and proofs in term position are erased. *)
  | Tm_type _ -> unit_expr
  | _ -> unit_expr)

(* -------------------------------------------------------------------- *)
(* Local functions and [let rec] (section 5.10)                         *)
(* -------------------------------------------------------------------- *)

(* A local [let rec] is lambda-lifted to a declaration of its own rather than
   given an IR node.  Two reasons.  The IR's [ELet] is documented
   non-recursive, and a recursive one would have to be threaded through every
   pass in [Simplify], several of which traverse with a catch-all -- a node
   they did not know about would be silently left untraversed, which is the
   failure mode this whole pipeline exists to avoid.  And a lifted function is
   an ordinary declaration, so it gets specialization, the [scc] pass's
   recursion analysis, and *all three* backends for free; a local [let rec] is
   a closure, and C has no closures.

   The transformation is the textbook one: the variables the definition
   captures from its enclosing scope become extra leading parameters, and every
   reference to the recursive name -- inside the definitions as much as in the
   body -- becomes the lifted name applied to those captures.  The captured
   *type* variables become the declaration's type parameters instead, since
   uniform compilation (section 5.0) passes no types at runtime.

   Nothing is renamed: [open_let_rec] has already made every name unique, and
   a capture keeps its name when it becomes a parameter, so a reference reads
   the same inside the lifted body as outside it. *)
and lifted_ref (st:state) (b:S.bv) : ML (option expr) =
  match HashTable.try_find st.lifted (name_of_bv b) with
  | None -> None
  | Some (nm, tyargs, caps, ty, _) ->
    let hd = mk (EQual (nm, tyargs)) ty E_Pure in
    (match caps with
     | [] -> Some hd
     | _ ->
       let args = caps |> List.map (fun (b:binder) ->
                    mk (EVar b.b_name) b.b_ty E_Pure) in
       let n = List.length args in
       (* A partial application builds a closure, so it runs nothing: the
          lifted function always has at least the binders it was written
          with left over. *)
       Some (mk (EApp (hd, args)) (apply_result st ty n) E_Pure))

and is_type_bv (st:state) (b:S.bv) : ML bool =
  Mono.is_type_binder (tcenv st) (S.mk_binder b)

and lift_letrec (st:state) (lbs:list letbinding) (body:term) : ML expr =
  let lbs, body = SS.open_let_rec lbs body in
  if Options.custard_cherry () && Options.custard_monomorphize_types () then
    match instantiate_letrec st lbs body with
    | Some ([], body) -> expr_of_term st body
    | Some (lbs, body) -> lift_locals st lbs body
    | None -> lift_locals st lbs body
  else lift_locals st lbs body

(* Section 5.10a.  A local [let rec] that binds types of its own is copied once
   per instantiation it is used at, and each copy is lifted on its own.

   Lifted as one declaration it would be polymorphic, and with type
   monomorphization there is nothing left for that to mean: its body would
   build [list@'a] while its caller passes a [list@goal], two layouts that C
   cannot tell apart.  Instantiating it at the term level, before anything is
   extracted, gives every copy concrete types, so the calls it makes into
   specializing definitions are concrete too.

   The instantiations are the type arguments of the uses in [body], and then
   of the recursive calls in each copy -- the same, unless the recursion is
   polymorphic, in which case the worklist finds the new ones.  It is bounded,
   since polymorphic recursion need not reach a fixed point.

   [None] leaves the nest to {!lift_locals} as it is: no member binds a type,
   the members disagree on how many, or a use does not apply the name to its
   type arguments. *)
and instantiate_letrec (st:state) (lbs:list letbinding) (body:term)
  : ML (option (list letbinding & term)) =
  let recbvs = lbs |> List.collect (fun lb ->
                 match lb.lbname with Inl bv -> [bv] | Inr _ -> []) in
  let ntys (lb:letbinding) : ML int =
    let xs, _, _ = U.abs_formals lb.lbdef in
    let rec lead (xs:binders) : ML int =
      match xs with
      | x :: xs when is_type_bv st x.binder_bv -> 1 + lead xs
      | _ -> 0 in
    lead xs in
  let ks = lbs |> List.map ntys in
  match ks with
  | [] -> None
  | k :: _ ->
  if k = 0 || List.length recbvs <> List.length lbs
     || not (ks |> List.for_all (fun k' -> k' = k)) then None else
  let insts : ref (list (list term & list S.bv)) = mk_ref [] in
  let todo : ref (list (list term & list S.bv)) = mk_ref [] in
  let max_insts = 16 in
  let inst (tys:list term) : ML (list S.bv) =
    match !insts |> List.tryFind (fun (tys', _) ->
            List.forall2 (fun t t' -> U.term_eq t t') tys tys') with
    | Some (_, bvs) -> bvs
    | None ->
      if List.length !insts >= max_insts then
        custard_error st E.Error_CustardTypeVarInstantiation [
          text ("Custard: the local recursive function " ^
                Ident.string_of_id (List.hd recbvs).ppname ^ " is used at more than " ^
                show max_insts ^ " type instantiations.");
          text "On Cherry a local function that binds types is copied once per instantiation, so polymorphic recursion cannot be compiled.";
          text "Make the recursion monomorphic, or move the function to the top level."];
      let bvs = List.map2 (fun (bv:S.bv) (lb:letbinding) ->
                  let bs, c = U.arrow_formals_comp lb.lbtyp in
                  if List.length bs <= k then raise LetrecNotInstantiable;
                  let tbs, bs = List.splitAt k bs in
                  let sub = List.map2 (fun (b:S.binder) t -> NT (b.binder_bv, t)) tbs tys in
                  S.gen_bv (Ident.string_of_id bv.ppname) (Some (Ident.range_of_id bv.ppname))
                           (SS.subst sub (U.arrow bs c))) recbvs lbs in
      insts := (tys, bvs) :: !insts;
      todo := (tys, bvs) :: !todo;
      bvs in
  let rec index_of (x:S.bv) (i:int) (l:list S.bv) : option int =
    match l with
    | [] -> None
    | y :: l -> if S.bv_eq x y then Some i else index_of x (i + 1) l in
  let rewrite (t:term) : ML term =
    let t = FStarC.Syntax.Visit.visit_term false (fun t ->
      match (SS.compress t).n with
      | Tm_app _ ->
        let hd, args = U.head_and_args_full t in
        (match (SS.compress hd).n with
         | Tm_name x ->
           (match index_of x 0 recbvs with
            | Some i when List.length args >= k ->
              let tys, rest = List.splitAt k args in
              let x' = S.bv_to_name (List.nth (inst (List.map fst tys)) i) in
              if Nil? rest then x' else S.mk_Tm_app x' rest t.pos
            | _ -> t)
         | _ -> t)
      | _ -> t) t in
    if elems (Free.names t) |> List.existsb (fun (v:S.bv) ->
         Some? (index_of v 0 recbvs))
    then raise LetrecNotInstantiable
    else t in
  try
    let body = rewrite body in
    let out : ref (list letbinding) = mk_ref [] in
    let rec go () : ML unit =
      match !todo with
      | [] -> ()
      | (tys, bvs) :: rest ->
        todo := rest;
        List.iter2 (fun (bv':S.bv) (lb:letbinding) ->
          let xs, dbody, rc = U.abs_formals lb.lbdef in
          let txs, xs = List.splitAt k xs in
          let sub = List.map2 (fun (b:S.binder) t -> NT (b.binder_bv, t)) txs tys in
          let def = U.abs (SS.subst_binders sub xs) (SS.subst sub dbody)
                          (match rc with
                           | Some rc -> Some (SS.subst_residual_comp sub rc)
                           | None -> None) in
          out := { lb with lbname = Inl bv'; lbtyp = bv'.sort; lbdef = rewrite def }
                 :: !out) bvs lbs;
        go () in
    go ();
    Some (List.rev !out, body)
  with
  | LetrecNotInstantiable -> None

(* Lambda-lift the opened local definitions [lbs], which [body] and, for a
   [let rec], the definitions themselves may refer to. *)
and lift_locals (st:state) (lbs:list letbinding) (body:term) : ML expr =
  let recbvs = lbs |> List.collect (fun lb ->
                 match lb.lbname with Inl bv -> [bv] | Inr _ -> []) in
  if List.length recbvs <> List.length lbs then
    (* [Inr] is a top-level name, which cannot occur in term position. *)
    expr_of_term st body
  else begin
    (* The capture set is shared by the whole nest: a mutually recursive group
       is lifted as a group, so every member takes every member's captures and
       a call from one to another needs no adjustment. *)
    let free = lbs |> List.collect (fun lb -> elems (Free.names lb.lbdef)) in
    let free = free |> List.filter (fun (v:S.bv) ->
                 not (List.existsb (fun (r:S.bv) -> S.bv_eq r v) recbvs)) in
    let rec dedup (l:list S.bv) : ML (list S.bv) =
      match l with
      | [] -> []
      | x :: xs -> x :: dedup (List.filter (fun (y:S.bv) -> not (S.bv_eq x y)) xs) in
    (* Sorted, so that the parameter order depends on the term and not on the
       order [Free.names] happened to walk it. *)
    (* A free variable that is itself a lifted local is not a capture: every
       reference to it becomes a call to its top-level name, applied to *its*
       captures ({!lifted_ref}).  Those are what this nest has to receive, so
       they replace it here.  Without this the emitted body would name
       variables no parameter binds.  A nest's captures are expanded before
       they are recorded, so one pass suffices; the fuel guards a cycle that
       should not arise. *)
    let rec expand (fuel:int) (l:list S.bv) : ML (list S.bv) =
      if fuel <= 0 then l
      else
        let hit : ref bool = alloc false in
        let l = l |> List.collect (fun (v:S.bv) ->
                  match HashTable.try_find st.lifted (name_of_bv v) with
                  | Some (_, _, _, _, vs) -> hit := true; vs
                  | None -> [v]) in
        if !hit then expand (fuel - 1) l else l in
    let free = expand 100 free in
    (* A type variable that only the *type* of a capture mentions is captured
       too: [Free.names] does not look into the sorts of the variables it
       finds, and a lifted [fun x -> f sep x] with [sep:'a] and [f:'a -> 'b ->
       _] otherwise declares [f] at a type variable it does not bind. *)
    let rec sort_tyvars (fuel:int) (l:list S.bv) : ML (list S.bv) =
      if fuel <= 0 then l else
      let extra = l |> List.collect (fun (v:S.bv) ->
                    elems (Free.names v.sort) |> List.filter (fun (w:S.bv) ->
                      is_type_bv st w &&
                      not (List.existsb (fun (u:S.bv) -> S.bv_eq u w) l) &&
                      not (List.existsb (fun (r:S.bv) -> S.bv_eq r w) recbvs))) in
      if Nil? extra then l else sort_tyvars (fuel - 1) (l @ dedup extra) in
    let free = sort_tyvars 100 free in
    let free = dedup free |> List.sortWith (fun (x:S.bv) (y:S.bv) -> x.index - y.index) in
    let tyvars, valvars = List.partition (is_type_bv st) free in
    (* Section 116.  A proof-irrelevant capture is not a capture.  The
       partition above separates types from values, and a [squash] or a
       [Ghost.erased] local is a *value* by that test, so it became a
       parameter of the lifted function and an argument at every reference to
       it -- while the enclosing declaration had already deleted the binder
       that would have supplied it, by exactly the rule below.  The reference
       then named a variable nothing bound.

       This is not section 115's case, which was the recursive function's own
       erased *binder*; this is a variable it inherited from its enclosing
       scope.  The two lists have to be filtered by the same predicate because
       they are filled from the same rule. *)
    let valvars = valvars |> List.filter (fun (v:S.bv) ->
                    not (Mono.is_erased_binder (tcenv st) (S.mk_binder v))) in
    (* A higher-kinded one is erased with the rest but is not a parameter the
       target can bind ({!Mono.is_type_param}). *)
    let typars = tyvars |> List.filter (fun (v:S.bv) ->
                   Mono.is_type_param (tcenv st) (S.mk_binder v))
                        |> List.map name_of_bv in
    let tyargs = typars |> List.map (fun v -> TVar v) in
    let caps = valvars |> List.map (fun (v:S.bv) ->
                 { b_name = name_of_bv v; b_ty = ty_of_typ st v.sort }) in
    (* One entry per member, all registered before any body is translated: a
       call from one member to another must find the lifted name, and so must
       a self-call. *)
    let entries = lbs |> List.map (fun lb ->
      let bv = Inl?.v lb.lbname in
      (* A lifted local inherits the *enclosing* specialization's suffix, the
         way {!Monomorphize.with_spec} gives a constructor its type's: it is
         one function per specialization of its enclosing definition, and
         numbering them by discovery order says only that.  This is where the
         great majority of the numeric suffixes came from -- 43 of them for
         [show_list_aux] alone, one per instance [show] was specialized at.
         The counter stays as a tiebreak, for the definition that has two
         locals of the same name in different scopes. *)
      let base = (!st.cur).id ^ "__" ^ Ident.string_of_id bv.ppname in
      let ns = (!st.cur).ns in
      let esp = (!st.cur).spec in
      let ckey = base ^ (match esp with None -> "" | Some s -> "@" ^ s) in
      let n = (match HashTable.try_find st.counts ckey with None -> 0 | Some n -> n) in
      let mk_nm (n:int) : ML name =
        { ns = ns; id = base;
          spec = (match esp, n with
                  | None,   0 -> None
                  | None,   n -> Some (show n)
                  | Some s, 0 -> Some s
                  | Some s, n -> Some (s ^ "_" ^ show n)) } in
      (* The scheme is not injective: the second local of an enclosing
         definition without a suffix and the first of one with suffix [1] both
         get [1].  Two locals of the same name in two lifted functions of the
         same name, the two [check_branches] in [Core.do_check], hit it. *)
      let rec fresh (n:int) : ML int =
        if HashTable.mem st.emitted ("<local>" ^ mangled_name (mk_nm n))
        then fresh (n + 1) else n in
      let n = fresh n in
      HashTable.add st.counts ckey (n + 1);
      let nm = mk_nm n in
      (* Opened exactly once: each [abs_formals] invents *fresh* names for the
         binders it opens, so a second opening would give the body variables
         that no binder here binds. *)
      let xs, def_body, rc = U.abs_formals lb.lbdef in
      (* Section 7.5, exactly as for a lambda ({!expr_of_term}'s [Tm_abs]) and
         for a top-level definition: the body is reified against the effect the
         definiens was written in, before it is translated.  [abs_formals] just
         stripped the lambda, so the [Tm_abs] case will never see this body and
         cannot do it for us -- and a local [let rec] in a tactic is written in
         [Tac] as much as its enclosing function is. *)
      let def_body =
        let ambient () : ML Ident.lident =
          let _, c = U.arrow_formals_comp lb.lbtyp in
          U.comp_effect_name c in
        let eff_name = match rc with
                       | Some rc -> rc.residual_effect
                       | None -> ambient () in
        reify_in (tcenv st) def_body eff_name in
      let ret, eff = local_result st lb.lbtyp xs in
      (* F* generalizes a local [let rec] just as it does a top-level one, so
         the definiens may bind type variables of its own.  They hold no
         runtime value (section 5.0) and no call site passes them, so they
         belong in the declaration's type parameters, not its binders. *)
      let tybs, valbs = List.partition (fun (b:S.binder) -> is_type_bv st b.binder_bv) xs in
      (* Section 115.  And erased *value* binders go too.  Dropping only the
         type binders left a lifted local recursion declaring a parameter that
         no call passes: the call spine is filtered by [is_erased_term], which
         deletes a proof-irrelevant argument by exactly the rule that deletes
         a type, so a [Ghost.erased] parameter made the declaration and every
         one of its calls disagree on arity.  This is that predicate, read on
         the binder. *)
      let valbs = valbs |> List.filter (fun (b:S.binder) ->
                    not (Mono.is_erased_binder (tcenv st) b)) in
      let own_typars = tybs |> List.map (fun (b:S.binder) -> name_of_bv b.binder_bv) in
      (* Section 135.  On a heap-closure backend a local function is a
         closure whatever it is lifted to, and is called like one (the
         variable-headed case of {!expr_of_term}): every binder stays, the
         erased ones -- types included -- as [unit]. *)
      let arg_binders =
        if heap_closures ()
        then xs |> List.map (fun (b:S.binder) ->
               { b_name = name_of_bv b.binder_bv;
                 b_ty   = if Mono.is_erased_binder (tcenv st) b then TUnit
                          else ty_of_typ st b.binder_bv.sort })
        else valbs |> List.map (fun (b:S.binder) ->
                          { b_name = name_of_bv b.binder_bv;
                            b_ty   = ty_of_typ st b.binder_bv.sort }) in
      let binders = caps @ arg_binders in
      let ty = List.fold_right (fun (b:binder) (t, e) -> (TArrow (b.b_ty, e, t), E_Pure))
                               binders (ret, eff) |> fst in
      HashTable.add st.lifted (name_of_bv bv) (nm, tyargs, caps, ty, free);
      (nm, binders, ret, eff, own_typars, def_body)) in
    (* The whole group's signatures go in before any body is extracted: the
       calls that make the group recursive are extracted from those bodies,
       and {!callee_eff} has to find an exact effect for each of them or fall
       back to [E_Impure] (see there).  The placeholder bodies are all
       overwritten by the loop below. *)
    let local_key (nm:name) : ML string = "<local>" ^ mangled_name nm in
    entries |> List.iter (fun (nm, binders, ret, eff, own_typars, _) ->
      HashTable.add st.emitted (local_key nm) (DLet {
        dl_name    = nm;
        dl_typars  = typars @ own_typars;
        dl_binders = binders;
        dl_ret     = ret;
        dl_eff     = eff;
        dl_body    = mk (EAbort "Custard: provisional body") ret eff;
        dl_flags   = [];
      }));
    entries |> List.iter (fun (nm, binders, ret, eff, own_typars, def_body) ->
      (* A local nested inside this one is lifted too, and names itself after
         whatever [st.cur] holds: that must be *this* definition, not the
         top-level one we are somewhere inside of, or every specialization of
         an enclosing local contributes another indistinguishable numbered
         copy of the same inner name. *)
      let saved_cur = !st.cur in
      let saved_cur_lid = !st.cur_lid in
      st.cur := nm;
      st.cur_lid := None;
      Builtins.set_current_decl (Some nm);
      let d = DLet {
        dl_name    = nm;
        dl_typars  = typars @ own_typars;
        dl_binders = binders;
        dl_ret     = ret;
        dl_eff     = eff;
        dl_body    = expr_of_term st def_body;
        (* Provisional, exactly as for a top-level definition: [Simplify.scc]
           recomputes it from the final call graph. *)
        dl_flags   = [Rec (entries |> List.map (fun (nm, _, _, _, _, _) -> nm))];
      } in
      (* Not a specialization of anything -- no source lid names it -- so it
         gets a key of its own, which nothing will ever request. *)
      let key = local_key nm in
      st.cur := saved_cur;
      st.cur_lid := saved_cur_lid;
      Builtins.set_current_decl (Some saved_cur);
      HashTable.add st.emitted key d;
      st.order := key :: !st.order);
    expr_of_term st body
  end

(* Unfold the type abbreviation at the head of [ty], if any.  By hand, since
   under [--lax] the head often lacks its universe instantiation, which the
   normalizer insists on; universes do not matter to extraction. *)
and unfold_typ_abbrev (st:state) (ty:typ) : ML (option typ) =
  let hd, args = U.head_and_args_full ty in
  let hd = SS.compress hd in
  let us = match hd.n with Tm_uinst (_, us) -> us | _ -> [] in
  match (SS.compress (U.un_uinst hd)).n with
  | Tm_fvar fv ->
    (match TcEnv.lookup_definition [TcEnv.Unfold S.delta_constant] (tcenv st)
             (S.lid_of_fv fv) with
     | Some (univs, def) ->
       let us = if List.length us = List.length univs then us
                else List.map (fun _ -> U_zero) univs in
       let _, def = TcEnv.inst_tscheme_with (univs, def) us in
       Some (N.normalize [TcEnv.Beta] (tcenv st) (S.mk_Tm_app def args ty.pos))
     | None -> None)
  | _ -> None

(* The arrows of [ty], the type of a local definition whose definiens has [nx]
   binders.  An abbreviation, [interp : interp_t] or [t0 -> t1 -> result a],
   may hide arrows that the definiens binds. *)
and local_formals (st:state) (ty:typ) (nx:int) : ML (binders & comp) =
  let rec formals (fuel:int) (ty:typ) : ML (binders & comp) =
    let bs, c = U.arrow_formals_comp ty in
    if fuel <= 0 || List.length bs >= nx || not (U.is_total_comp c)
    then bs, c
    else match unfold_typ_abbrev st (U.comp_result c) with
         | None -> bs, c
         | Some r -> let bs', c' = formals (fuel - 1) r in bs @ bs', c' in
  formals 10 ty

(* The result type and effect of a local definition whose definiens has [xs]
   binders.  As at top level (see [extract_letbinding]), the definiens may have
   more binders than its type has arrows, and each extra one consumes an arrow
   -- and with it the effect that a call site actually runs. *)
and local_result (st:state) (ty:typ) (xs:binders) : ML (cty & eff) =
  let bs, c = local_formals st ty (List.length xs) in
  (* The type's binders and the definiens' are different names for the same
     things, and the result type may mention them. *)
  let rec realign (bs:binders) (xs:binders) : ML (list subst_elt) =
    match bs, xs with
    | b :: bs, x :: xs -> NT (b.binder_bv, S.bv_to_name x.binder_bv) :: realign bs xs
    | _ -> [] in
  (* A definiens with fewer binders than its type has arrows, [fun tl -> f
     (tl, s)] at [tl:_ -> t:term -> ML term], returns a function: the arrows
     it does not bind are put back into the result.  [arrow_formals_comp]
     only merges arrows across total results, so applying the definiens to
     its own binders is pure. *)
  let bs, c =
    let nx = List.length xs in
    if List.length bs > nx
    then (let bs1, bs2 = List.splitAt nx bs in
          bs1, S.mk_Total (U.arrow bs2 c))
    else bs, c in
  let c = SS.subst_comp (realign bs xs) c in
  let rec peel (n:int) (e:eff) (t:cty) : ML (eff & cty) =
    if n <= 0 then (e, t)
    else match t with
         | TArrow (_, e', r) -> peel (n - 1) e' r
         | _ -> (e, t) in
  (* Section 7.5: a reifiable result type is replaced by its representation and
     the definition becomes pure, the same trade the top level makes -- what it
     returns is now the closure the representation describes. *)
  let n_extra = List.length xs - List.length bs in
  let eff, ret =
    if Effects.is_erasable (tcenv st) c then (E_Ghost, TUnit)
    else if Effects.is_reifiable (tcenv st) (U.comp_effect_name c)
    then peel n_extra E_Pure
              (ty_of_typ st (Effects.reify_comp (env_for_comp (tcenv st) c) c))
    else peel n_extra (eff_of_comp st c)
              (ty_of_typ st (Effects.result_typ (tcenv st) c)) in
  (ret, eff)

(* Delete the entries flagged [true].  A flag list shorter than the list being
   filtered leaves the surplus entries alone, which is what we want when a
   spine is longer than its head's declared arity.

   Note there is no test on implicit/explicit anywhere in Custard: whether an
   argument was written by the user or inferred says nothing about whether it
   has to exist at runtime, and unlike the ML extraction we have no
   interoperability reason to preserve the source arity. *)
(* The complement of {!drop_flagged}: keep exactly the entries flagged [true].
   A flag list shorter than the list keeps nothing of the surplus. *)
and keep_flagged (#a:Type) (flags:list bool) (xs:list a) : ML (list a) =
  match flags, xs with
  | _, [] -> []
  | [], _ -> []
  | f :: flags, x :: xs ->
    let rest = keep_flagged flags xs in
    if f then x :: rest else rest

and drop_flagged (#a:Type) (flags:list bool) (xs:list a) : ML (list a) =
  match flags, xs with
  | _, [] -> []
  | [], xs -> xs
  | f :: flags, x :: xs ->
    let rest = drop_flagged flags xs in
    if f then rest else x :: rest

(* -------------------------------------------------------------------- *)
(* Call sites                                                           *)
(* -------------------------------------------------------------------- *)

(* The core of monomorphization: split a call's arguments into the [Mono] ones,
   which become part of the specialization key, and the rest, which are passed
   at runtime. *)
and app_of_fv (st:state) (fv:fv) (args:args) : ML expr =
  let l = S.lid_of_fv fv in
  (* The rule table is consulted before the erasability shortcut below.  A
     name a rule interprets is a name whose F* type does not describe what it
     does at runtime, so that shortcut -- which reads exactly that type -- has
     no standing over it.

     [Prims.admit : #a:Type -> unit -> Tot (_:a{False})] is the case that
     makes the difference.  It is total, and at [a = unit] its result is
     non-informative, so the shortcut replaced the call by [()] -- but [admit]
     does not return a value at all, it aborts, and its rule is the one thing
     that says so.  The same holds of [Prims.magic] and of
     [FStar.Pervasives.false_elim].

     This used to be hidden rather than decided.  [admit] was declared in the
     effect abbreviation [Admit a = PURE a (ensures fun _ -> False)], and the
     shortcut asks [U.is_pure_or_ghost_comp], which resolves no abbreviation
     and so answered no.  The call survived for the wrong reason.  With [Tot]
     written honestly in its type the accident is gone, and the order here is
     what replaces it.  [pulse/test/Bug356.c.expected] pins the [abort]. *)
  match heap_eta_app st fv args with
  | Some e -> e
  | None ->
  match Builtins.lookup_rule l with
  | Some (Builtins.Rule_prim (n, f)) -> prim_app st l n f args
  | _ ->
    if erasable_app st (lookup_lid_typ st l) args
    then unit_expr
    else app_of_fv' st fv args

(* Section 135.  A primitive or a constructor is applied with its erased
   arguments deleted, which is a top-level calling convention: a use that
   stops in front of one of them is not a heap closure, which has to take every
   argument its type spells.  So such a use is eta-expanded first, in F*,
   and the lambda and the now saturated application are extracted by their
   own rules.  A top-level definition gets the same treatment from
   {!heap_call}, against its recorded arity. *)
and heap_eta_app (st:state) (fv:fv) (args:args) : ML (option expr) =
  if not (heap_closures ()) then None else
  let l = S.lid_of_fv fv in
  let shape =
    match lookup_lid_typ st l with
    | None -> None
    | Some ((_, ty), _) ->
      if is_data_ctor fv
      then Some (fst (U.arrow_formals_comp ty), ctor_dropped_flags st l)
      else match Builtins.lookup_rule l with
           | Some (Builtins.Rule_prim _) ->
             Some (fst (Mono.arrow_formals_unfold (tcenv st) ty),
                   Mono.erased_binders_unfold (tcenv st) ty)
           | _ -> None in
  match shape with
  | None -> None
  | Some (bs, flags) ->
    let n0 = List.length args in
    if n0 >= List.length bs || n0 >= List.length flags then None
    else if not (List.existsb (fun b -> b) (snd (List.splitAt n0 flags))) then None
    else
      let pre, post = List.splitAt n0 bs in
      let subst = List.map2 (fun (b:S.binder) (a, _) -> NT (b.binder_bv, a)) pre args in
      let post = SS.subst_binders subst post in
      let post_args = post |> List.map (fun (b:S.binder) ->
                        (S.bv_to_name b.binder_bv, U.aqual_of_binder b)) in
      let app = S.mk_Tm_app (S.fv_to_tm fv) (args @ post_args) Range.dummyRange in
      Some (expr_of_term st (U.abs post app None))

(* Section 5.1: a term whose *result* is non-informative is replaced by [()]
   without ever being looked at.  This has to happen before the spine is
   traversed, not after: extracting an erased subterm issues specialization
   requests for everything it mentions, and although the simplifier then
   deletes the reference, the requested declarations have already been emitted.
   That is how the ghost model of a Pulse data structure -- [mk_init_pht],
   [Seq.create], [lift_hash_fun] -- used to follow [Ghost.hide] into the
   output, where it is at best dead weight and at worst rejected by karamel for
   using mathematical integers.

   The effect has to be pure or ghost for this to be sound: an erased *result*
   says nothing about whether the call has side effects to run, so
   [unit -> ML (erased int)] is extracted normally. *)
and erasable_app (st:state) (lookup:option ((universes & typ) & Range.range)) (args:args)
  : ML bool =
  match lookup with
  | None -> false
  | Some ((_, ty), _) -> erasable_result st ty args

and erasable_result (st:state) (ty:typ) (args:args) : ML bool =
  Prof.timed "erasable" (fun () ->
  let bs, c = U.arrow_formals_comp ty in
  (* Over-application leaves an unknown residue, and under-application leaves
     a closure; only an exactly saturated call has a result we can judge. *)
  List.length bs = List.length args &&
  U.is_pure_or_ghost_comp c &&
  (* The result type has to be instantiated first, or a polymorphic signature
     is judged on its *variable*: [Pulse.RuntimeUtils.magic : #a:Type -> unit
     -> GTot a] has result [a], which is informative for all this test can
     tell, and the call survives into the output as a reference to a name no
     realization defines -- it is [GTot], so nothing was ever meant to.  With
     the arguments substituted the result is the [squash] the call site asked
     for, and the call disappears. *)
  (let subst = List.map2 (fun (b:S.binder) (a, _) -> NT (b.binder_bv, a)) bs args in
   TcUtil.must_erase_for_extraction (tcenv st) (SS.subst subst (U.comp_result c))))

(* A primitive is a function in F* but an operator in the IR, so an
   under-applied use has to be eta-expanded rather than passed along. *)
and prim_app (st:state) (l:Ident.lident) (n:int)
             (f : list cty -> list expr -> ML expr) (args:args) : ML expr =
  (* [try_with]'s rule types the [ETry] by its body alone; a handler may
     return a closure with effects the body's does not have, or one the body's
     [any] says nothing about.  Typed like a [match] (section 125.8). *)
  let f (tys:list cty) (xs:list expr) : ML expr =
    let e = f tys xs in
    match e.e with
    | ETry (b, brs) ->
      { e with ty = arms_type st (b.ty :: List.map (fun (_, _, (h:expr)) -> h.ty) brs) }
    | _ -> e in
  let args0 = List.map fst args in
  let decl_ty = match lookup_lid_typ st l with
                | Some ((_, ty), _) -> Some ty
                | None -> None in
  (* [erased_binders_unfold], not [erased_binders]: this filters a *call
     spine*.  A call runs straight through an abbreviation, and -- the reason
     the two differ here -- a rule's arity counts the binder {!Mono.keep_thunk}
     puts back, which is what the arity warning below counts too.  Reading the
     two from different functions is how [FStar.Pervasives.false_elim], whose
     one explicit binder is a [unit{False}] that rule 1 deletes, lost its only
     argument: the rule was then under-applied, eta-expanded, and emitted as a
     function value of unknown representation (error 368). *)
  let flags = match decl_ty with
              | Some ty -> Mono.erased_binders_unfold (tcenv st) ty
              | None -> [] in
  (* A rule that builds a buffer, a null pointer or a cast needs to know at
     which type; the type arguments are erased from the value spine, so they
     are collected separately rather than reconstructed from it. *)
  let tyargs = match decl_ty with
               | Some ty ->
                 keep_flagged (Mono.type_params (tcenv st) ty) args
                 |> List.map fst |> List.map (ty_of_typ st)
               | None -> [] in
  (* A rule may fire for a name the environment cannot type -- [FStar.Custard]
     is not among the modules a whole-program run loads, so [dyn] arrives with
     no declaration at all.  [flags] is then empty and the type arguments would
     survive into the value spine, where the rule takes one of them for its
     own argument and applies the result to the rest: [dyn e] came out as
     [() e].  With nothing to consult, the terms decide, exactly as in the
     application case above. *)
  let args = if None? decl_ty
             then args |> List.filter (fun (a, _) -> not (Mono.is_type_term (tcenv st) a))
             else drop_flagged flags args in
  (* Which of the arguments that survived the filter are there for arity and
     for nothing else -- the ones {!Mono.keep_thunk} put back, and the
     unit-shaped ones.  [app_of_fv'] passes [()] for these ({!call_unit_flags});
     a rule has nowhere to pass them, because a rule replaces the name outright
     rather than calling a definition whose arity has to be preserved.  So they
     are not left over in the sense the warning below means, and applying them
     to the rule's result is how [Pulse.Lib.Array.null #U32.t], whose rule takes
     no argument at all, came out as the C expression [NULL()]. *)
  let unit_kept = if None? decl_ty then []
                  else drop_flagged flags (binder_flags st "u:" l Mono.unit_binders) in
  (* Section 71.  A rule whose arguments are compile-time data gets them
     reduced first.  This has to happen on the *terms*, before extraction:
     [squares 5] extracts to a call, and a call is not a list of elements
     however constant it is. *)
  let args =
    if Builtins.normalizes_arguments l
    then args |> List.map (fun (a, q) ->
           (norm_bounded st ("the compile-time argument of " ^
                             Ident.string_of_lid l)
                         compile_time_steps a, q))
    else args in
  let args = args |> List.map fst |> List.map (expr_of_term st) in
  (* Section 8's rules dispatch on the shape of an argument's type, so an
     abbreviation has to be seen through first; see {!head_ty}. *)
  let args = args |> List.map (fun (e:expr) -> { e with ty = head_ty st e.ty 10 }) in
  (* Section 49.2.  A rule declaring an arity larger than the declaration's
     retained one can never be applied: every use site is eta-expanded, the
     rule's return value becomes a lambda nothing applies, and the simplifier
     deletes it as a dead pure binding -- while any *side effect* the rule
     performed on the way (registering a root, lifting a kernel) has already
     happened.  The output then contains a plausible-looking definition and no
     call to it, with exit code 0.
     The mistake is easy to make because a rule sees the erased implicits in
     the term it is handed while a use site supplies only the retained
     binders, so counting the wrong ones is the natural error.
     Nothing here drops an effectful call; the eta-expansion below is what
     makes the call disappear.  It wraps the rule's effectful result in a
     lambda, and a lambda is a value, so discarding it is sound.  The lambda
     stands for a partial application, but when the source already supplied
     every argument the declaration has, there is none: F\* runs the call
     here, and wrapping it in a lambda delays it forever.

     Issue 4565.  So this is an error whenever the declaration provably ends
     after [retained] binders -- its codomain, effectful or not, is headed by
     a type constant ({!Mono.arrow_spine_exact}), as for a Pulse [fn]'s
     [stt unit pre post] or an [ML unit].  It stays a warning only where the
     count may be an undercount: [arrow_formals_unfold] declines to peel an
     effectful codomain, so a rule for something returning a function through
     an [ML] abbreviation may legitimately exceed the visible count. *)
  (match decl_ty with
   | Some ty ->
     let retained = Mono.erased_binders_unfold (tcenv st) ty
                    |> List.filter (fun b -> not b) |> List.length in
     if n > retained && Mono.arrow_spine_exact (tcenv st) ty then
       custard_error st E.Error_CustardRuleArityExceeded [
         Pprint.doc_of_string
           ("The rule for " ^ Ident.string_of_lid l ^ " declares arity " ^
            show n ^ ", but the declaration retains only " ^ show retained ^
            " binder(s) after erasure, and its result is not a function.");
         Pprint.doc_of_string
           "No use site can supply that many arguments.  Applying the rule \
            anyway would wrap every call in a lambda that nothing applies, \
            and the call would silently vanish from the output.";
         Pprint.doc_of_string
           "A rule's arity counts the arguments that survive erasure: not \
            type arguments, not erased or [squash] binders (including the \
            ones a [requires] clause introduces), but including the trailing \
            unit applications of a Pulse [fn]."]
     else if n > retained then
       custard_warning st E.Warning_CustardRuleArity [
         Pprint.doc_of_string
           ("The rule for " ^ Ident.string_of_lid l ^ " declares arity " ^
            show n ^ ", but the declaration retains only " ^ show retained ^
            " binder(s) after erasure.");
         Pprint.doc_of_string
           "No use site can supply that many arguments, so every use is \
            eta-expanded and the rule's result is a lambda that nothing \
            applies.  Any effect the rule performs still happens, so the \
            output may contain the definitions it produced and no call to \
            them."]
   | None -> ());
  let given, extra =
    if List.length args <= n then args, []
    else List.splitAt n args in
  let extra =
    extra |> List.mapi (fun i e -> (i + n, e))
          |> List.filter (fun (j, _) ->
               not (j < List.length unit_kept && List.nth unit_kept j))
          |> List.map snd in
  let missing = n - List.length given in
  if missing > 0
  then
    (* The eta binders stand for the arguments the source did not supply, so
       their types are the primitive's own remaining binder sorts. *)
    let sorts = match decl_ty with
                | Some ty -> Mono.retained_sorts_inst (tcenv st) ty args0
                | None -> [] in
    (* Section 96.  And their names, for the same reason and from the same
       place: a binder the rule invents is one the reader has to carry, and
       the declaration already says what it is called. *)
    let bnames = match decl_ty with
                 | Some ty -> Mono.retained_names (tcenv st) ty
                 | None -> [] in
    let nth_sort (i:int) : ML cty =
      let j = List.length given + i in
      if j < List.length sorts then ty_of_typ st (List.nth sorts j) else TAny in
    let nth_name (i:int) : ML string =
      let j = List.length given + i in
      if j < List.length bnames
      then (let n = List.nth bnames j in if n = "" then "eta" else n)
      else "eta" in
    let bs = List.mapi (fun i _ -> { b_name = uniq (nth_name i) (GenSym.next_id ());
                                     b_ty = nth_sort i })
                       (repeat_unit missing) in
    let vs = bs |> List.map (fun b -> mk (EVar b.b_name) b.b_ty E_Pure) in
    let body = f tyargs (given @ vs) in
    mk (EFun (bs, body))
       (List.fold_right (fun (b:binder) t -> TArrow (b.b_ty, E_Pure, t)) bs body.ty)
       E_Pure
  else
    let e = f tyargs given in
    match extra with
    | [] -> e
    | _ ->
      (* Section 64.2.  The other direction of the arity mistake, and the one
         that gets further before it is noticed.  Declaring [n] too *large*
         produces a lambda nothing applies, which the check above catches;
         declaring it too *small* leaves arguments over, and they are applied
         to whatever the rule returned.

         When the rule returned a non-function that is not a program.  It is
         also easy to reach without noticing: the trailing unit applications
         of a Pulse [fn] are arguments like any others, so a rule written by
         counting the interesting parameters undercounts by however many
         those are.  The result reaches C as a call through a [custard_unit],
         and the first thing to object is the C compiler -- about generated
         code, in a file the rule author did not write.

         Named here rather than checked in the IR because here we still know
         whose rule it is and what the two numbers were, which is the whole
         content of the diagnosis. *)
      (match head_ty st e.ty 10 with
       | TArrow _ -> ()
       | rty ->
         custard_warning st E.Warning_CustardRuleArity [
           Pprint.doc_of_string
             ("The rule for " ^ Ident.string_of_lid l ^ " declares arity " ^
              show n ^ ", but the use site supplies " ^
              show (List.length args) ^ " argument(s), and the rule's result \
              is not a function: it has type " ^ show rty ^ ".");
           Pprint.doc_of_string
             ("The " ^ show (List.length extra) ^ " left-over argument(s) are \
               applied to that result, which is not something the target can \
               run -- it reaches C as a call through a non-function and is \
               reported there, about generated code.");
           Pprint.doc_of_string
             "A rule's arity counts every argument the declaration retains, \
              including the trailing unit applications of a Pulse [fn], not \
              only the ones the rule reads."]);
      mk (EApp (e, extra)) (apply_result st e.ty (List.length extra))
              (List.fold_left (fun x a -> join_eff x a.eff)
                              (apply_eff st e.ty (List.length extra)) extra)

(* Which of a constructor's arguments do not survive, positionally.

   Two separate reasons.  The leading [num_ty_params] arguments are the
   *inductive's* parameters, which every constructor re-binds but which the
   emitted type does not store -- [extract_inductive] drops all of them, so a
   constructor application and a constructor pattern have to drop exactly the
   same ones or they disagree about the arity.  Erasure alone is not the same
   test: a parameter can be a typeclass dictionary, which is not erased where
   it stands but is still not a field.  The remaining arguments are the real
   fields, and those go by erasure as usual. *)
(* Cached [Mono] binder-flag queries.  The answer depends only on the
   declaration's type, which does not change once its module is loaded, and
   [lookup_lid_typ] has loaded it; a [None] there is not cached, because that
   is the one case that can still change. *)
and binder_flags (st:state) (tag:string) (l:Ident.lident)
                 (f : TcEnv.env -> typ -> ML (list bool)) : ML (list bool) =
  let key = tag ^ Ident.string_of_lid l in
  match HashTable.try_find st.bflags key with
  | Some fs -> fs
  | None ->
    match lookup_lid_typ st l with
    | None -> []
    | Some ((_, ty), _) ->
      let fs = f (tcenv st) ty in
      HashTable.add st.bflags key fs;
      fs

and ctor_dropped_flags (st:state) (l:Ident.lident) : ML (list bool) =
  let n_params = match TcEnv.lookup_sigelt (tcenv st) l with
                 | Some { sigel = Sig_datacon {num_ty_params} } -> num_ty_params
                 | _ -> 0 in
  binder_flags st "e:" l Mono.erased_binders
  |> List.mapi (fun i erased -> erased || i < n_params)

and repeat_unit (n:int) : ML (list unit) =
  if n <= 0 then [] else () :: repeat_unit (n - 1)

and app_of_fv' (st:state) (fv:fv) (args:args) : ML expr =
  Prof.timed "app_of_fv" (fun () ->
  let l = S.lid_of_fv fv in
  ensure_lid_available st l;
  if is_data_ctor fv
  then
    let nm = request st { sk_lid = l; sk_args = []; sk_subst = []; sk_holes = 0 } in
    let flags = ctor_dropped_flags st l in
    let ufs = binder_flags st "u:" l Mono.unit_binders in
    mk (ECtor (nm, value_args st (drop_flagged flags ufs) (drop_flagged flags args)))
       (ctor_result_ty st l args) E_Pure
  else if Ident.lid_equals l plugin_embedding_lid then
    (* Section 13.7. *)
    match args with
    | [(t, _)] -> !embedding_hook st t
    | _ ->
      custard_error st E.Error_CustardUnrepresentableValue [
        text "Custard: plugin_embedding must be applied to exactly its type \
              argument." ]
  else
    (* Section 133. *)
    match functor_member_app st l args with
    | Some e -> e
    | None ->
    let cs = binder_classes st l in
    let margs, msubst, rest, holes = split_mono_args st l cs args in
    (* Unstubbed here as well as in {!request}, which keys [st.emitted] by the
       unstubbed name: {!callee_sig} and {!callee_eff} must look it up under
       the same key, or a call into a stub is typed [any]. *)
    let key = { sk_lid = unstub_lid st l; sk_args = margs; sk_subst = msubst;
                sk_holes = List.length holes } in
    let nm = request st key in
    (* Uniform compilation (section 5.0) deletes the type arguments from the
       value spine, but the karamel backend still needs them: it is karamel's
       own monomorphization that turns a polymorphic Custard declaration into C.
       So they are carried on the [EQual] node instead, as a type application. *)
    let tyargs = call_type_args st l cs args in
    let hd_ty = callee_sig st (string_of_key key) tyargs in
    let hd = mk (EQual (nm, tyargs)) hd_ty E_Pure in
    (* Section 3.2c: the values abstracted out of the [Mono] arguments are
       passed *first*, in the order [specialize] binds them.

       First and not last, because neither end of the spine is otherwise
       stable.  A definition whose result type is an abbreviation hiding an
       arrow -- [f_term : {| lvm m |} -> endo m term], with [endo m a = a -> ML
       (m a)] -- has fewer binders in its type than a saturated call has
       arguments, so holes appended to the spine would land after the ones the
       body's own lambdas bind; and a use that supplies fewer arguments than
       there are [Poly] binders -- [map_optM f_aqual], where [f_aqual]'s own
       argument is the one [map_optM] will pass -- would put them too early.
       Only the front is the same position in both. *)
    let hargs = List.map (fun (v:S.bv) -> expr_of_term st (S.bv_to_name v)) holes in
    if heap_closures ()
    then heap_call st l cs (string_of_key key) hd hd_ty hargs args
    else
    (* [split_mono_args] has already removed the [Mono] and [Dropped]
       arguments, so everything left is passed at runtime.  Extracted only on
       this path: [heap_call] extracts the spine itself, and extracting it
       twice is exponential in the nesting depth of calls. *)
    let rest = value_args st (call_unit_flags st l cs args) rest in
    let rest = conform_args st hd_ty (hargs @ rest) in
    match rest with
    | [] -> hd
    | _ ->
      let e = List.fold_left (fun e a -> join_eff e a.eff)
                             (callee_eff st (string_of_key key) (List.length rest)) rest in
      mk (EApp (hd, rest)) (apply_result st hd_ty (List.length rest)) e)

(* Section 135.  The positions a top-level callee's own parameters consume, and
   which of them are not passed: what {!extract_letbinding} recorded, or, for a
   declaration it did not produce -- an external, a stub -- the classification,
   which is what those are compiled against. *)
and callee_arity (st:state) (cs:list bclass) (key:string) : ML (list bool) =
  let from_cs () = cs |> List.map (fun c -> not (Poly? c)) in
  match HashTable.try_find st.emitted key with
  | Some (DLet d) ->
    (match d.dl_flags |> List.tryFind CallArity? with
     | Some (CallArity a) -> a
     | _ -> from_cs ())
  | _ -> from_cs ()

(* Section 135.  A call to a top-level name on a heap-closure backend.  The
   arguments in the positions the definition consumes are filtered by its
   recorded arity; the rest go to the function value it returns, which is a
   heap closure, so nothing is dropped from them.  A call that stops short of
   a dropped position is not a partial application of the definition --
   OCaml's would still be waiting for the argument that is never passed -- so
   it is eta-expanded into a closure that takes every argument its F* type
   says, and drops the right ones when it is finally applied. *)
and heap_call (st:state) (l:Ident.lident) (cs:list bclass) (key:string)
              (hd:expr) (hd_ty:cty) (hargs:list expr) (spine:args) : ML expr =
  let arity = callee_arity st cs key in
  let k = List.length arity in
  let ub = binder_flags st "u:" l Mono.unit_binders in
  let nth_or (#a:Type) (d:a) (l:list a) (i:int) : ML a =
    if i < List.length l then List.nth l i else d in
  let rec go (i:int) (sp:args) : ML (list expr) =
    match sp with
    | [] -> []
    | (a, _) :: sp ->
      if i < k && List.nth arity i then go (i + 1) sp
      else
        let u = nth_or false ub i ||
                (i >= k && Mono.is_erased_term (tcenv st) a) in
        (if u then unit_expr else expr_of_term st a) :: go (i + 1) sp in
  let rest = hargs @ go 0 spine in
  let n = List.length spine in
  let apply (rest:list expr) : ML expr =
    match rest with
    | [] -> hd
    | _ ->
      let e = List.fold_left (fun e a -> join_eff e a.eff)
                             (callee_eff st key (List.length rest)) rest in
      mk (EApp (hd, rest)) (apply_result st hd_ty (List.length rest)) e in
  let missing = if n < k then List.splitAt n arity |> snd else [] in
  let missing_cs = if n < List.length cs then List.splitAt n cs |> snd else [] in
  if not (List.existsb (fun b -> b) missing) || List.existsb Mono? missing_cs
  then apply rest
  else begin
    (* The supplied arguments are evaluated once, where the source evaluated
       them, and not every time the closure is applied. *)
    let binds, rest =
      rest |> List.map (fun (a:expr) ->
        match a.e with
        | EVar _ | EConst _ | EQual _ -> ([], a)
        | _ ->
          let v = uniq "arg" (GenSym.next_id ()) in
          ([(v, a)], mk (EVar v) a.ty E_Pure))
           |> List.unzip in
    let binds = List.flatten binds in
    (* The kept parameters still to come are the head's next arrows. *)
    let rec peel (n:int) (t:cty) : ML cty =
      if n <= 0 then t
      else match head_ty st t 10 with
           | TArrow (_, _, r) -> peel (n - 1) r
           | t -> t in
    let rec params (t:cty) (ms:list bool) : ML (list (binder & bool)) =
      match ms with
      | [] -> []
      | dropped :: ms ->
        let ty, t =
          if dropped then TUnit, t
          else match head_ty st t 10 with
               | TArrow (a, _, r) -> a, r
               | t -> TAny, t in
        ({ b_name = uniq "eta" (GenSym.next_id ()); b_ty = ty }, dropped)
        :: params t ms in
    let ps = params (peel (List.length rest) hd_ty) missing in
    let vs = ps |> List.collect (fun (b, dropped) ->
               if dropped then [] else [mk (EVar b.b_name) b.b_ty E_Pure]) in
    let body = apply (rest @ vs) in
    let bs = List.map fst ps in
    let ty = List.fold_right (fun (b:binder) (ty, e) -> (TArrow (b.b_ty, e, ty), E_Pure))
                             bs (body.ty, body.eff) |> fst in
    let f = mk (EFun (bs, body)) ty E_Pure in
    List.fold_right (fun (v, (a:expr)) (acc:expr) ->
      mk (ELet (v, a.ty, a, acc)) acc.ty (join_eff a.eff acc.eff)) binds f
  end

(* A constructor application's type is the constructor's result type with the
   inductive's parameters instantiated -- which the spine supplies, since the
   parameters come first.  karamel needs it: [ECons] carries the type of the
   value being built, and an [any] there makes its datatype passes fail. *)
and ctor_result_ty (st:state) (l:Ident.lident) (spine:args) : ML cty =
  match lookup_lid_typ st l with
  | None -> TAny
  | Some ((_, ty), _) ->
    let bs, c = U.arrow_formals_comp ty in
    let rec go (bs:binders) (sp:args) (acc:list subst_elt) : ML (list subst_elt) =
      match bs, sp with
      | b :: bs, (a, _) :: sp -> go bs sp (NT (b.binder_bv, a) :: acc)
      | _ -> acc in
    ty_of_typ st (SS.subst (go bs spine []) (U.comp_result c))

(* A binder whose type is unit-shaped is kept (it may be a thunk) but carries
   no value, so the argument is [()] rather than whatever the source wrote --
   which for a proof obligation can be a [Prims.magic ()] that aborts at
   runtime, or an arbitrarily expensive piece of ghost code. *)
and value_args (st:state) (ufs:list bool) (spine:args) : ML (list expr) =
  match ufs, spine with
  | true :: ufs, _ :: sp -> unit_expr :: value_args st ufs sp
  | _ :: ufs, (a, _) :: sp -> expr_of_term st a :: value_args st ufs sp
  | [], (a, _) :: sp -> expr_of_term st a :: value_args st [] sp
  | _, [] -> []

(* Section 135.  The arguments of a call to a heap closure: every one of them,
   with [()] for a position [ufs] marks and for any argument that is erased in
   its own right (a type, a proof).  Nothing is deleted, so nothing shifts. *)
and heap_args (st:state) (ufs:list bool) (spine:args) : ML (list expr) =
  match ufs, spine with
  | _, [] -> []
  | u :: ufs, (a, _) :: sp ->
    (if u || Mono.is_erased_term (tcenv st) a then unit_expr else expr_of_term st a)
    :: heap_args st ufs sp
  | [], (a, _) :: sp ->
    (if Mono.is_erased_term (tcenv st) a then unit_expr else expr_of_term st a)
    :: heap_args st [] sp

(* [Mono.unit_binders] restricted to the arguments a call actually passes, in
   the order [split_mono_args] leaves them. *)
and call_unit_flags (st:state) (l:Ident.lident) (cs:list bclass) (spine:args) : ML (list bool) =
  Prof.timed "call_unit_flags" (fun () ->
  let ub = binder_flags st "u:" l Mono.unit_binders in
  let rec go (cs:list bclass) (uf:list bool) (sp:args) : ML (list bool) =
    match cs, sp with
    | [], _ -> []
    | c :: cs, _ :: sp ->
      let u, uf = match uf with
                  | u :: uf -> (u, uf)
                  | [] -> (false, []) in
      if Poly? c then u :: go cs uf sp else go cs uf sp
    | _, [] -> [] in
  go cs ub spine)

(* The type arguments of a call, in the order [extract_letbinding] records them
   in [dl_typars]: source order, restricted to the type binders that survived
   as parameters rather than being specialized away. *)
and call_type_args (st:state) (l:Ident.lident) (cs:list bclass) (spine:args) : ML (list cty) =
  Prof.timed "call_type_args" (fun () ->
  let tflags = binder_flags st "t:" l Mono.type_binders in
  let rec go (cs:list bclass) (tf:list bool) (sp:args) : ML (list cty) =
    match cs, tf, sp with
    | c :: cs, t :: tf, (a, _) :: sp ->
      if t && not (Mono? c)
      then ty_of_typ st a :: go cs tf sp
      else go cs tf sp
    | _ -> [] in
  go cs tflags spine)

(* The callee's signature, instantiated at this call site.  It is available
   because requests are depth-first; a recursive call is the exception, and
   falls back to [TAny]. *)
and callee_sig (st:state) (key:string) (tyargs:list cty) : ML cty =
  Prof.timed "callee_sig" (fun () ->
  match HashTable.try_find st.emitted key with
  | Some (DLet d) ->
    let rec zip (ps:list string) (ts:list cty) : list (string & cty) =
      match ps, ts with
      | p :: ps, t :: ts -> (p, t) :: zip ps ts
      | _ -> [] in
    let rec build (bs:list binder) : ML cty =
      match bs with
      | [] -> d.dl_ret
      | [b] -> TArrow (b.b_ty, d.dl_eff, d.dl_ret)
      | b :: bs -> TArrow (b.b_ty, E_Pure, build bs) in
    subst_cty (zip d.dl_typars tyargs) (build d.dl_binders)
  | Some (DExternal d) ->
    (* A type parameter the call site did not supply -- the same shortfall
       {!external_ty} handles for an unspecialized [Mono] binder, seen from
       the other side -- becomes [any] rather than escaping as a free type
       variable, which no backend can print. *)
    let rec zipx (ps:list string) (ts:list cty) : list (string & cty) =
      match ps, ts with
      | p :: ps, t :: ts -> (p, t) :: zipx ps ts
      | p :: ps, [] -> (p, TAny) :: zipx ps []
      | [], _ -> [] in
    subst_cty (zipx d.dx_typars tyargs) d.dx_ty
  | _ -> TAny)

(* Section 3.2: the two ways a call site can fail to be specializable.
   Returns the key arguments, the terms to substitute into the body, and the
   remaining spine. *)
and split_mono_args (st:state) (l:Ident.lident) (cs:list bclass) (spine:args)
  : ML (list (int & term) & list (int & term) & args & list S.bv) =
  Prof.timed "split_mono_args" (fun () ->
  if not (has_mono cs) && not (has_dropped cs) then ([], [], spine, [])
  else
    let n_args = List.length spine in
    let soft = match HashTable.try_find st.bflags ("soft:" ^ Ident.string_of_lid l) with
               | Some fs -> fs
               | None -> [] in
    let is_soft (i:int) : ML bool = i < List.length soft && List.nth soft i in
    let tflags = binder_flags st "t:" l Mono.type_binders in
    let is_ty (i:int) : ML bool = i < List.length tflags && List.nth tflags i in
    let rec go (i:int) (cs:list bclass) (sp:args) (margs:list (int & term))
               (msubst:list (int & term)) (rest:args)
      : ML (list (int & term) & list (int & term) & args) =
      match cs, sp with
      | [], _ -> (List.rev margs, List.rev msubst, List.rev rest @ sp)
      | Poly :: cs, a :: sp -> go (i + 1) cs sp margs msubst (a :: rest)
      (* Section 5.1: an erased argument is deleted, not passed as unit. *)
      | Dropped :: cs, _ :: sp -> go (i + 1) cs sp margs msubst rest
      | Mono :: cs, a :: sp ->
        let soft = is_soft i in
        let a0 = if soft then unfold_soft st (fst a)
                 else unfold_lets st (is_ty i) 100 (fst a) in
        let what = "the argument to binder " ^ show i ^ " of " ^
                   Ident.string_of_lid l in
        (* Section 30.17.  Both reductions are optional.  When neither fits
           in the budget the argument is used as written, which is the only
           form of it guaranteed to be small, being the one the programmer
           typed. *)
        let w_opt = norm_optional st (if soft then soft_subst_norm_steps else subst_norm_steps) a0 in
        let w = match w_opt with Some w -> w | None -> a0 in
        (* Section 30.17.  A key is a full normal form, and computing one
           destroys sharing: a value built by binding its predecessor once and
           reading several of its fields is linear as written and exponential
           once the binding is substituted away.  EverParse's CDDL bundles are
           exactly that, and no budget can help -- ten times the budget buys
           ten times the copying and the same answer.

           But a key only has to *identify*.  Two arguments that key
           differently are compiled twice, which costs code; two that key the
           same are compiled once, which is what must not happen unless they
           really are the same.  So when the full reduction runs out of
           budget, the weak head normal form takes its place: it is already
           computed, it is what will be substituted into the body, and
           identifying a specialization by what goes into it is sound by
           construction.  The cost is that a value written two ways may be
           specialized twice.  A warning says so, because the alternative
           reading -- that Custard silently stopped canonicalizing -- would be
           worth knowing about.

           When even the weak head normal form is out of reach -- the value
           shares subterms all the way down, so unfolding it once already
           doubles it -- what is left is the argument as written.  A name is a
           perfectly good key, and substituting a name preserves exactly the
           sharing that reducing it would have destroyed. *)
        let t =
          match norm_optional st (if soft then soft_key_norm_steps else key_norm_steps) a0 with
          | Some t -> t
          | None ->
            custard_warning st E.Warning_CustardKeyNotReduced [
              text ("Custard could not reduce " ^ what ^
                    " to a normal form within --custard_norm_budget (" ^
                    show (Options.custard_norm_budget ()) ^ " steps).");
              text ("This specialization is identified by " ^
                    (if Some? w_opt
                     then "the weak head normal form of its argument"
                     else "the argument as written") ^
                    " instead, which is correct but may compile the same code more than once. Raising --custard_norm_budget will not help if the argument is a value that shares subterms: reducing it is what destroys the sharing.");
              text ("The argument, before reduction, was: " ^
                    truncate_msg (FStarC.Syntax.Print.term_to_string'
                                    (TcEnv.dsenv (tcenv st)) a0))
            ];
            w in
        (* Section 3.2d.  A bare variable passed to a [Mono] binder of
           function type has no shape to specialize on, and is passed at run time:
           it becomes a hole like any other runtime value, and the argument
           abstracts to the identity skeleton -- exactly what writing
           [FStar.Custard.dyn] at the call site would have done. *)
        let soft_name = soft && Tm_name? (SS.compress t).n in
        if not soft_name then check_mono_arg st l i t;
        (* Full reduction can eliminate a free variable that weak reduction
           leaves behind ([fst (x, 1)]); if that happens the two disagree
           about what is a hole, so use the reduced one for both. *)
        let w = if subset (Free.names w) (Free.names t) then w else t in
        (* Section 93.  A built-in representation rule is a floor.  Both
           reductions unfold delta-constants, and [Pulse.Lib.Array.Core.array]
           is one: it unfolds to the record [array'], whose fields are ghost
           and whose [core_pcm_ref] has no C representation at all.  In binder
           position the rule fires on the name and the type is a pointer; as a
           monomorphization argument the name was gone before anything asked,
           and the same array was rejected by error 368 for being a record
           Custard cannot lay out.  So a type argument that had a rule before
           the reduction and does not have one after keeps the form the
           programmer wrote, for the key and for the substitution alike -- the
           two must agree, and the written form is the one that still says how
           the type is represented. *)
        (* A [Mono] argument of function type is never a type, so
           there is no representation rule to keep; and walking it is not
           free, since every name the walk meets in a partial application is
           unfolded to look for one. *)
        let t, w =
          if soft then t, w else
          let before = builtin_type_rules st a0 in
          let after = builtin_type_rules st t in
          if before |> List.existsb (fun r ->
               not (after |> List.existsb (fun s -> s = r)))
          then a0, a0 else t, w in
        go (i + 1) cs sp ((i, t) :: margs) ((i, w) :: msubst) rest
      | Mono :: _, [] ->
        (* Section 3.2(a): partial application of a specializing definition. *)
        custard_error st E.Error_CustardCannotMonomorphize [
          text ("This use of " ^ Ident.string_of_lid l ^ " supplies only " ^
                show n_args ^ " argument(s), but its binder number " ^ show i ^
                " is monomorphized and so must be given at every call site.");
          text "Eta-expand the use, or drop the [@@monomorphize] attribute."
        ]
      | Poly :: _, []
      | Dropped :: _, [] -> (List.rev margs, List.rev msubst, List.rev rest)
    in
    let margs, msubst, rest = go 0 cs spine [] [] [] in
    (* Section 3.2c: whatever the [Mono] arguments still mention of the
       runtime becomes a parameter of the specialization instead of a reason
       to reject the call. *)
    let holes = mono_holes st l margs msubst in
    match holes with
    | [] -> (margs, msubst, rest, [])
    | _ ->
      (* One shared list of holes across all the [Mono] arguments, so that a
         value occurring in two of them is one parameter and not two. *)
      let abs (t:term) : ML term = U.abs (List.map S.mk_binder holes) t None in
      (List.map (fun (i, t) -> (i, abs t)) margs,
       List.map (fun (i, t) -> (i, abs t)) msubst,
       rest, holes))

(* Section 3.2c: the runtime values a call's [Mono] arguments still mention,
   in a deterministic order.

   Everything here is a *free name* of an already normalized argument, so it
   is a value the enclosing definition receives at runtime and nothing more
   can be learned about it.  Two kinds have to be told apart.  A name whose
   sort is a type cannot become a runtime parameter, because types are erased
   and there would be nothing to pass; that stays the section 3.2b rejection
   it has always been.  Any other name is an ordinary value, and passing it is
   exactly what this does. *)
and mono_holes (st:state) (l:Ident.lident)
               (margs:list (int & term)) (msubst:list (int & term))
  : ML (list S.bv) =
  let names_of (acc:list S.bv) (it:int & term) : ML (list S.bv) =
    List.fold_left (fun acc v ->
                      if List.existsb (S.bv_eq v) acc then acc else acc @ [v])
                   acc (elems (Free.names (snd it))) in
  let vs = List.fold_left names_of [] (margs @ msubst) in
  (* Under --custard_monomorphize_types a type name was rejected by
     [check_mono_arg] before getting here.  Otherwise types are compiled
     uniformly and erased, so a type name is not a parameter but stays a free
     type variable of the specialization. *)
  let vs = vs |> List.filter (fun v -> not (is_type_bv st v)) in
  (* Sorted so that the order cannot depend on the order the arguments happen
     to be visited in, which would make the key unstable. *)
  List.sortWith (fun a b -> a.index - b.index) vs

(* Section 5.11: is this local binding a function that should be substituted
   at its uses instead of lambda-lifted?

   Only functions, and only pure ones.  A local function is the one construct
   that has no top-level identity, so it can be neither specialized nor
   annotated: its type parameters and its [Mono] arguments are whatever its
   single definition site says they are, which is to say runtime-opaque, and
   every call it makes into a specializing definition is a section 3.2b
   rejection.  Substituting it gives each use its own instantiation, which is
   what the caller meant and what a monomorphizing compiler owes it.

   Only the shape of the definition is consulted, not [lbeff]: binding a
   lambda builds a closure and is pure whatever the function itself does, and
   [lbeff] reports the *function's* effect -- [ML] for every local helper in
   an [ML] definition, which is most of them.  For the same reason the shape
   is read through [unmeta]: a local helper in an [ML] definition arrives as
   [Meta_monadic_lift (PURE, ALL)] around its [Tm_abs], the lift of a pure
   *value* into the ambient effect, which carries no computational content and
   would otherwise hide every such helper from this test.  Custard computes
   effects from the IR arrow it builds, not from these markers, so dropping
   them changes nothing about the emitted code.

   A local [let rec] cannot be substituted and is lambda-lifted, like every
   local function that is not inlined (section 5.10). *)
(* Section 5.11.  Only *polymorphic* local functions are inlined, and the
   restriction is not a heuristic -- it is the whole reason the pass exists.
   Inlining is what gives a local function's type arguments a concrete value at
   each use, which a local function cannot get any other way: specialization is
   keyed on a lid and a local function has none.  A local function with no type
   binder has nothing to gain from it.

   Inlining every local lambda instead is not merely wasteful, it does not
   terminate in practice.  A local function used twice is duplicated twice, so
   a body with n nested local helpers each used twice costs 2^n -- and since
   inlining runs on the result of inlining, the helpers nest.  Pointed at
   [FStarC.TypeChecker.Normalize.normalize] this consumed 73GB without
   finishing: the give-away in the trace was that no new specializations were
   being requested at all, so it was not a runaway request loop but the same
   already-named code being re-extracted exponentially often.  Restricted to
   the polymorphic case the same run finishes in minutes. *)
and inlinable_local (st:state) (lb:S.letbinding) : ML bool =
  match (SS.compress (U.unmeta lb.lbdef)).n with
  | Tm_abs _ ->
    let bs, _, _ = U.abs_formals (U.unmeta lb.lbdef) in
    bs |> List.existsb (fun b ->
            match (SS.compress b.binder_bv.sort).n with
            | Tm_type _ -> true
            | _ -> false)
  | _ -> false

(* Replace the local [let]-bound variables of a [Mono] argument by what they
   are bound to, to a fixpoint.

   The normalizer cannot do this.  A [let] is only reducible as part of the
   term that binds it, and by the time an argument is inspected it is the bare
   variable; worse, [custard_norm_steps] carries
   [PureSubtermsWithinComputations] precisely so that pure [let]s are *not*
   substituted into the body, which is what keeps sharing and evaluation order
   intact in the emitted code.  That is the right answer for code and the
   wrong one for a key, so the two are separated here: unfolding happens on
   the way to the key and to the substituted value, and never to the body.

   This is what lets a dictionary assembled on the fly be specialized on --
   [let d = { cmp = f } in sort #a #d], the shape [FStarC.Class.Ord.sort_by]
   is written in.  [d] is not a runtime parameter, it is a name for a value
   that section 3.2b can see through. *)
(* Section 3.2d.  A [Mono] argument of function type is unfolded only when
   its head is the name of a local function, so that [let f x = ... in
   List.map f l] specializes on [f]'s body as [List.map (fun x -> ...) l]
   would.  The head may be applied: Pulse binds a [fn] block as a thunk and
   passes [body ()], which the normalizer then beta-reduces.  The names a lambda mentions stay names, and become holes: a
   function body is large and its local [let]s are shared, so substituting
   them into the key costs time exponential in their nesting and buys a key
   that identifies nothing more. *)
and unfold_soft (st:state) (t:term) : ML term =
  let hd, args = U.head_and_args_full t in
  match (SS.compress hd).n with
  | Tm_name bv ->
    (match HashTable.try_find st.letdefs (show bv.index) with
     | Some d when Tm_abs? (SS.compress (U.unmeta d)).n ->
       if Nil? args then d else S.mk_Tm_app d args t.pos
     | _ -> t)
  | _ -> t

(* Section 3.2c.  In a *type* argument only the local types are unfolded.  A
   value a type mentions sits in a refinement or an index, which the emitted
   type does not keep, so unfolding it identifies nothing new -- and it trades
   the local the programmer named for the variables its definition reads.
   Those become holes, runtime parameters of the specialization, and a local
   function lifted out of the scope (section 5.10) captured the local and not
   them: Pulse's [check_if] binds [g = push_context g ...] and calls
   [try_quietly] at a type mentioning [g] from a local [let rec], whose lifted
   body then passed the outer [g] that nothing bound.  A value whose
   definition unfolds to a closed term is still unfolded: that removes a hole
   rather than adding one, and is what makes [let n = 3 in ... #(vec n)] a
   type with a constant index. *)
and unfold_lets (st:state) (types_only:bool) (fuel:int) (t:term) : ML term =
  if fuel <= 0 then t
  else
    let sub = elems (Free.names t) |> List.collect (fun (bv:S.bv) ->
                match HashTable.try_find st.letdefs (show bv.index) with
                | Some d when types_only && not (is_type_bv st bv) ->
                  let d' = unfold_lets st false (fuel - 1) d in
                  if Nil? (elems (Free.names d')) then [NT (bv, d')] else []
                | Some d -> [NT (bv, d)]
                | None -> []) in
    if Nil? sub then t else unfold_lets st types_only (fuel - 1) (SS.subst sub t)

(* Section 3.2(b): the argument has to be known at specialization time, i.e. it
   must not mention any of the enclosing definition's runtime parameters.  Note
   the check happens *after* canonicalization, so an argument computed out of
   another [Mono] value (a projection out of a dictionary, say) has already
   been reduced to a closed term and is accepted. *)
(* Section 3.2b, narrowed by section 3.2c.  A [Mono] argument may mention
   runtime *values*: those are abstracted out and passed at runtime.  What it
   still may not mention is a runtime *type*, because types are erased and
   there would be nothing to pass at runtime -- the specialization would have
   to be chosen by a value that does not exist in the emitted program. *)
and check_mono_arg (st:state) (l:Ident.lident) (i:int) (t:term) : ML unit =
  let is_type_name (v:S.bv) : ML bool =
    match (SS.compress v.sort).n with
    | Tm_type _ -> true
    | _ -> false in
  (* Without --custard_monomorphize_types every type is compiled uniformly
     (section 5.0), so a runtime type parameter is simply left free in the
     specialization (see [mono_holes]): it is a type variable of the emitted
     code, and that code is the same whatever it is instantiated at. *)
  let uniform = not (Options.custard_monomorphize_types ()) in
  match (SS.compress t).n with
  | Tm_name v when uniform && is_type_name v -> ()
  | _ ->
  (* An argument that is *nothing but* a runtime value has no shape to
     specialize on, and abstracting it would silently turn monomorphization
     into ordinary runtime passing -- which is the performance cliff the
     [Mono] annotation exists to make visible.  Section 3.2c widens what may
     be specialized; it does not remove the guarantee.  So a bare variable is
     still rejected, and it is the case the user can act on: either the value
     should have been static, the binder should not have been marked, or the
     call site asks for runtime passing explicitly with [FStar.Custard.dyn].

     Note that the [dyn] case never reaches here.  [dyn v] is not a name, and
     Custard refuses to unfold it (see [no_specialize_lid]), so [v] becomes an
     ordinary hole and the argument abstracts to [fun h -> dyn h] -- the
     identity skeleton.  Nothing else in the pipeline has to know about it:
     the machinery that already passes a hole at runtime is exactly the
     machinery dictionary passing needs. *)
  (match (SS.compress t).n with
   | Tm_name v ->
     let nm = Ident.string_of_id v.ppname in
     let where = "the monomorphized binder number " ^ show i ^ " of " ^
                 Ident.string_of_lid l in
     (* [dyn] passes the value at runtime, so it is no help at all for a
        *type* argument: under uniform compilation (5.0) there is no runtime
        value to pass.  Only option 2's promotion reaches that case, so do not
        suggest [dyn] for it. *)
     let dynable = match (SS.compress v.sort).n with
                   | Tm_type _ -> false
                   | _ -> true in
     let dyn_hint (lead:string) : list Pprint.document =
       if dynable
       then [text (lead ^ "write [FStar.Custard.dyn " ^ nm ^ "].")]
       else [] in
     (* Whether the name stands for a parameter or for the result of an
        effectful [let] decides what can be done about it, so the two get
        different messages.  Suggesting [@@monomorphize] for a computation's
        result would be advice that cannot be followed. *)
     let msg : list Pprint.document =
       if Some? (HashTable.try_find st.effletdefs (show v.index))
       then
         [ text ("The argument passed to " ^ where ^ " is " ^ nm ^ ", the \
                 result of an effectful computation, so the whole argument is \
                 a hole (section 3.2c) and no skeleton is left to specialize \
                 on.");
           text ("Unlike a runtime parameter, this cannot be fixed by an \
                 annotation: the computation runs when the program runs, so " ^
                 nm ^ " is never known earlier.  What is left is to pass the \
                 value at runtime -- for a typeclass dictionary, ordinary \
                 dictionary passing -- which is the identity-skeleton end of \
                 section 3.2c.") ]
         @ dyn_hint "To ask for that here, "
         @ [ text "It is opt-in, and per call site, because it reintroduces \
                   the indirect calls monomorphization exists to remove: \
                   other calls to this function are still specialized." ]
       else
         [ text ("The argument passed to " ^ where ^ " is the runtime \
                 parameter " ^ nm ^ ", so there is nothing to specialize \
                 on.") ]
         (* Section 32.6.  Binder [i] may be [Mono] because someone asked, or
            because rule 4b had no choice: its type is an existential, and the
            representation of a value of it depends on what is inside.  The
            two want opposite advice, and the second is the one where the
            obvious remedies -- annotate, or drop the annotation -- are both
            unavailable, so saying which field is responsible is the only
            thing worth saying. *)
         @ (match Mono.existential_field (tcenv st) (S.mk_binder v) with
            | Some (c, f) ->
              [ text ("There is no annotation on binder " ^ show i ^ " to \
                      drop: it is monomorphized because its type stores a \
                      Type0 in the field " ^ Ident.string_of_id (Ident.ident_of_lid f) ^
                      " of " ^ Ident.string_of_lid c ^ ", and a later field's \
                      type mentions it (rule 4b, section 30.9).");
                text "That makes the type an existential package: what a \
                      value of it looks like at runtime depends on the type \
                      it carries, so there is no one C representation to pass \
                      it in, and no annotation changes that (section 30.3).";
                text ("What does work is to make the type a *parameter* -- \
                      move it off " ^ Ident.string_of_lid c ^ " and onto the \
                      inductive, so that the type is fixed by the type rather \
                      than by the value -- or to keep the existential out of \
                      runtime data by specializing every use of it.") ]
            | None ->
              (* Section 13.6.  The enclosing definition may be a *root* --
                 an entry point asked for by name, typically by an
                 out-of-tree plugin naming a compiler function it calls from
                 hand-written OCaml.  Then both remedies are unavailable:
                 there is no source to annotate (the signature belongs to
                 the library, not to the caller) and there is no call site to
                 drop the annotation at, because a root is live by fiat and
                 has no caller in this program at all.  What supplies one is
                 an F* wrapper in the plugin, which is M10u's answer to the
                 same question. *)
              (if root_binder_of_enclosing st v
               then
                 [ text (enclosing_name st ^ " is a root: it was asked for by \
                         name, so it has no call site in this program, and a \
                         parameter of a root is a runtime parameter by \
                         construction.");
                   text ("Neither remedy applies -- a root's signature is not \
                         yours to annotate, and there is no call site to drop \
                         the annotation at.  Give it one: write a wrapper in \
                         F* that calls " ^ enclosing_name st ^ " at the \
                         instantiation you need, and root the wrapper instead.");
                   text "Custard will then link against an existing \
                         specialization if the producer has one, or emit a \
                         fresh one into this unit if it does not, and the \
                         wrapper's own name -- which is yours and is stable -- \
                         is what hand-written OCaml calls." ]
               else
                 [ text ("Mark " ^ nm ^ " with [@@monomorphize] in the enclosing \
                         definition so that it, too, is known at specialization \
                         time, or drop the annotation on binder " ^ show i ^
                         " and pass it at runtime.") ]
                 @ dyn_hint "To pass it at runtime at this call site only, \
                             without changing either signature, "))
     in
     custard_error st E.Error_CustardCannotMonomorphize msg
   | _ -> ());
  if uniform then () else
  match elems (Free.names t) |> List.filter is_type_name with
  | [] -> ()
  | v :: _ ->
    custard_error st E.Error_CustardCannotMonomorphize [
      text ("The argument passed to the monomorphized binder number " ^ show i ^
            " of " ^ Ident.string_of_lid l ^ " is not known at specialization \
            time: it mentions the runtime type parameter " ^
            Ident.string_of_id v.ppname ^ ".");
      (if Some? (HashTable.try_find st.defbinders (show v.index))
       then text ("Mark " ^ Ident.string_of_id v.ppname ^ " with \
                  [@@monomorphize] in the enclosing definition so that it, \
                  too, is known at specialization time.  (A runtime *value* \
                  would be passed at runtime instead -- see section 3.2c -- \
                  but a type is erased, so there would be nothing to pass.)")
       (* Section 30.4.  Advice that cannot be followed is worse than none:
          the reader writes the attribute somewhere it is never read and gets
          the same error back with nothing to distinguish the two attempts. *)
       else text (Ident.string_of_id v.ppname ^ " is not a parameter of the \
                  enclosing definition, so there is nowhere to write \
                  [@@monomorphize]: the attribute classifies the arguments of \
                  a function (section 3.2), and writing it on a constructor \
                  field is read by nothing.  A type that arrives as a field \
                  rather than as a parameter makes its record an existential \
                  package, which section 30.3 records as unsupported."))
    ]

(* The effect of a call: we know it exactly, because the callee has already
   been extracted by the time we get here (requests are depth-first). *)
(* A *partially* applied callee is a closure, and building a closure is pure
   however impure calling it will be. *)
(* The exception is a call into a recursion whose declaration is still being
   built.  [extract_letbinding] and the local-[let rec] case both register a
   *provisional* declaration -- the right signature, a placeholder body --
   before extracting a body, so a self-recursive call still gets its exact
   effect.  A call between two members of a mutually recursive group is
   reached through a separate request and does not, and neither does anything
   else that is missing here, so the fallback has to assume the worst: read
   pure, a discarded [scan_stmt cbs s1; ...] is deleted by section 7.3 and the
   recursion silently stops traversing half of its argument. *)
and callee_eff (st:state) (key:string) (n_args:int) : ML eff =
  match HashTable.try_find st.emitted key with
  | Some (DLet l) ->
    let n = List.length l.dl_binders in
    if n_args < n then E_Pure
    else
      (* Over-application is not a curiosity here, it is what section 7.5
         produces: a [Tac] function extracts with a *pure* declaration whose
         result type is the representation [ref_proofstate -> Dv a], so a
         reified call site has one argument more than the declaration has
         binders and the effect that matters is the one on that arrow.  Reading
         only [dl_eff] would call it pure and let section 7.3 delete it. *)
      join_eff l.dl_eff (apply_eff st l.dl_ret (n_args - n))
  (* An external's declared arrow type is the whole contract we have with its
     realization, exactly as for a call through a variable -- and it is the
     same contract the ML pipeline and karamel work from.  Treating every
     external as impure instead would put a barrier around [Prims.op_Addition]
     and every other arithmetic primitive, which are all [Tot].  [apply_eff]
     still answers [E_Impure] when the type is not an arrow, so a symbol we
     genuinely know nothing about ([dx_ty = TAny]) stays opaque. *)
  | Some (DExternal x) -> apply_eff st x.dx_ty n_args
  | _ -> E_Impure

and branch_of_branch (st:state) (br:S.branch) : ML branch =
  let p, g, b = SS.open_branch br in
  let p, freed = pat_of_pat st p in
  (* Section 5.2's rule, one phase earlier.  [Layout] hands back the names
     whose sub-pattern *it* deleted and rebinds each to [()]; [pat_of_pat]
     deletes sub-patterns too, and for the same reason -- the value has no
     runtime representation -- so it owes the body the same closure.  Without
     it the name reaches a backend free: a constructor field whose type is an
     *abbreviation* of [unit] is [Dropped] here rather than erased by
     [Layout], so [match m with X_a_mid cm -> (| A, cm |)] lost [cm] from the
     pattern and kept it in the body.  [Simplify] substitutes these away as
     soon as it sees them; what matters is that the body stays closed in
     between.

     Only a name the body actually mentions, as in [Tm_abs] and
     [extract_letbinding]: an [ELet] the body has no use for is one more
     reason for a later pass not to recognize the shape it has. *)
  let bind (e:expr) : ML expr =
    List.fold_right (fun v acc ->
      { acc with e = ELet (v, TUnit, unit_expr, acc) })
      (freed |> List.filter (fun v -> occurs v e)) e in
  (p,
   (match g with None -> None | Some g -> Some (bind (expr_of_term st g))),
   bind (expr_of_term st b))

(* The variables an F* pattern binds, for the rebinding above.  A
   [Pat_dot_term] binds nothing a body may name: it is an inferred value, and
   the occurrences it stands for are the pattern's own. *)
and pat_bound_vars (p:S.pat) : ML (list string) =
  match p.v with
  | Pat_var bv -> [name_of_bv bv]
  | Pat_cons (_, _, pats) -> pats |> List.collect (fun (p, _) -> pat_bound_vars p)
  | Pat_constant _ | Pat_dot_term _ -> []

and pat_of_pat (st:state) (p:S.pat) : ML (pat & list string) =
  match p.v with
  | Pat_constant c ->
    ((match constant_of_sconst c with
      | Some c -> PConst c
      | None -> PWild), [])
  | Pat_var bv -> (PVar (name_of_bv bv), [])
  | Pat_dot_term _ -> (PWild, [])
  | Pat_cons (fv, _, pats) ->
    (* Which subpatterns survive has to be decided exactly as for a
       constructor *application* (see [app_of_fv']), from the constructor's own
       type -- not from the implicit/explicit marks on the subpatterns.  A
       pattern built by a metaprogram (Pulse's elaboration, for one) marks
       nothing implicit, and the two paths disagreeing produces a constructor
       pattern of the wrong arity. *)
    let l = S.lid_of_fv fv in
    let flags = ctor_dropped_flags st l in
    let gone = keep_flagged flags pats |> List.collect (fun (p, _) -> pat_bound_vars p) in
    let kept = drop_flagged flags pats |> List.map (fun (p, _) -> pat_of_pat st p) in
    (PCtor (request st { sk_lid = l; sk_args = []; sk_subst = []; sk_holes = 0 },
            kept |> List.map fst),
     gone @ (kept |> List.collect snd))

(* Section 70.2.  [@@custard_c_reference]: values of this type are handles, so
   a binding of one aliases rather than copies.  It is a statement about how
   the *target* spells a binding, and so means nothing without a target: on a
   type Custard compiles itself a binding is a binding of Custard's own
   representation, and there is no second object for a write to be lost in. *)
and reference_flags (l:Ident.lident) (attrs:list S.term) (is_extern:bool)
  : ML (list flag) =
  if not (U.has_attribute attrs PC.custard_c_reference_attr) then []
  else begin
    if not is_extern then
      E.log_issue0 E.Error_CustardBadReference [
        text ("Custard: [@@custard_c_reference] is on " ^
              Ident.string_of_lid l ^ ", which is not an external type.");
        text "It says that values of the type are handles, so a binding of \
              one has to alias rather than copy -- which is a statement about \
              how the target spells a binding, and a type Custard compiles \
              itself has no target spelling to differ from.";
        text "Add a [@@custard_extern] target, or drop the attribute." ];
    [CReference]
  end

(* -------------------------------------------------------------------- *)
(* Declarations                                                         *)
(* -------------------------------------------------------------------- *)

(* A [Sig_let] of a realized module that {!extract_lid} turns into an
   external rather than compiling; its comment there says which ones stay. *)
and is_realized_value (st:state) (l:Ident.lident) (se:sigelt) : ML bool =
  Sig_let? se.sigel && not (is_inlinable se)
  && not (is_inline_for_extraction st se)
  && not (Builtins.is_type_only_realized_module
            (Builtins.no_fstar_stubs
               (Ident.ns_of_lid l |> List.map Ident.string_of_id)))

(* The kind of [l], when its declaration [se] can be an external *type*: an
   [assume val], or a type abbreviation.  The second is how a target-tagged
   implementation ([M-c.fst], see doc/ref/targets.md) realizes an abstract
   type of its interface: it has to *define* what [M.fsti] declares, so it
   cannot say [assume val], and the definition it gives is the model the
   module's own bodies are checked against.  Clients only see the interface,
   so nothing outside [M] can have unfolded it. *)
and extern_type_kind (st:state) (l:Ident.lident) (se:option sigelt) : ML (option term) =
  match se with
  | Some { sigel = Sig_declare_typ {t} } ->
    if is_type_sig st t then Some t else None
  | Some { sigel = Sig_let {lbs=(false, lbs)} } ->
    (match lbs |> List.tryFind (fun lb ->
             match lb.lbname with
             | Inr fv -> Ident.lid_equals (S.lid_of_fv fv) l
             | Inl _ -> false) with
     | Some lb when is_type_sig st lb.lbtyp -> Some lb.lbtyp
     | _ -> None)
  | _ -> None

(* Whether the definition [se] of [l] is extracted as an external value. *)
and is_external_value (st:state) (l:Ident.lident) (se:sigelt) : ML bool =
  let rule = match Builtins.rule_of_attributes se.sigattrs with
             | Some r -> Some r
             | None -> Builtins.lookup_rule l in
  match rule with
  | Some (Builtins.Rule_extern _) -> true
  | Some Builtins.Rule_realized -> is_realized_value st l se
  | _ -> false

(* [lb] without [@@@monomorphize] on the binders [soft] marks, in both its
   type and its definition. *)
and strip_soft_mono (soft:list bool) (lb:letbinding) : ML letbinding =
  let strip (bs:binders) : ML binders =
    bs |> List.mapi (fun i (b:S.binder) ->
      if i < List.length soft && List.nth soft i
      then { b with binder_attrs =
               b.binder_attrs |> List.filter (fun a ->
                 not (U.is_fvar PC.monomorphize_attr a)) }
      else b) in
  let bs, body, rc = U.abs_formals lb.lbdef in
  let tbs, c = U.arrow_formals_comp lb.lbtyp in
  { lb with lbdef = U.abs (strip bs) body rc;
            lbtyp = (if Nil? tbs then lb.lbtyp else U.arrow (strip tbs) c) }

and extract_lid (st:state) (l:Ident.lident) (nm:name) (margs:list (int & term))
                (n_holes:int) : ML decl =
  let se = Prof.timed "sigelt"
             (fun () -> TcEnv.lookup_sigelt (tcenv st) l
                        |> Option.map (fun se ->
                             fixup_extract_as (fixup_normalize_for_extraction st se))) in
  (* A rule declared by the definition's own attributes wins over the built-in
     table, so that a program can override a rule it does not like. *)
  let rule = match se with
             | Some se ->
               (match Builtins.rule_of_attributes se.sigattrs with
                | Some r -> Some r
                | None -> Builtins.lookup_rule l)
             | None -> Builtins.lookup_rule l in
  (match se with
   | Some se when Some? (Builtins.attribute_string se.sigattrs PC.custard_functor_attr) ->
     custard_error st E.Error_CustardBadFunctor [
       text ("Custard: the functor " ^ Ident.string_of_lid l ^
             " is used as a value.");
       text "A functor application stands for an OCaml module, and a module \
             is not a value: use its members by projection, as \
             [m.create], and pass the application itself only to binders \
             that are specialized away (section 133)." ]
   | _ -> ());
  let d = (match rule with
  | Some (Builtins.Rule_extern x) when Some? (extern_type_kind st l se) ->
    (* An external *type*: [Spec.Hash.Definitions.hash_alg] is a C enum the
       hand-written HACL headers declare, and [FStar.Bytes.bytes] a struct
       krmllib declares.  There is nothing to emit -- the declaration exists
       only so that uses have a name -- but the arity still has to be right,
       or a use carrying type arguments would not be the same constructor. *)
    let t = Some?.v (extern_type_kind st l se) in
    let bs, _ = U.arrow_formals t in
    (* Section 69.  A template keeps every binder, since a use of it carries
       every argument; without a template only the type parameters survive,
       the rest being invisible to a fixed target spelling. *)
    let tmpl = Some? (extern_template st l) in
    let ps = bs |> List.collect (fun b ->
               if tmpl || Mono.is_type_param (tcenv st) b
               then [name_of_bv b.binder_bv] else []) in
    DType { dt_name = nm; dt_params = ps; dt_body = TAbstract;
            dt_flags = [Extern (x.Builtins.x_name, x.Builtins.x_header); NoNewtype] @
                       (match se with
                        | Some se -> reference_flags l se.sigattrs true
                        | None -> []) }
  | Some (Builtins.Rule_extern x) ->
    (* Section 8.1, kind 4: the F* "definition" is a specification (often
       literally [admit ()]); the real one lives in a hand-written .ml or .c
       file, and all we owe the backend is the type. *)
    let typars, ty, cf = external_ty st l margs in
    DExternal { dx_name = nm; dx_typars = typars; dx_ty = ty;
                dx_target = x.Builtins.x_name; dx_header = x.Builtins.x_header;
                dx_flags = (match se with
                            | Some se -> c_decoration_flags (source_attrs se l)
                            | None -> []) @ cf }
  | _ ->
  let is_opaque = (match rule with Some Builtins.Rule_opaque -> true | _ -> false) in
  let is_realized = (match rule with Some Builtins.Rule_realized -> true | _ -> false) in
  match se with
  | None ->
    custard_error st E.Error_CustardEntryNotFound [
      text ("Custard cannot find a definition for " ^ Ident.string_of_lid l ^ ".")
    ]
  | Some se when is_realized && is_realized_value st l se ->
    (* Section 8.2: a realization replaces the F* module, values included.
       The F* definition is a model -- often written for proof rather than for
       execution, and free to describe a representation the realization does
       not use -- so compiling it would be picking silently between two
       implementations of the same name.

       Three kinds of declaration are not models, and stay compiled:

       - a projector or discriminator, which is derived from the type
         declaration Custard already has, and which section 5's inlining turns
         into the one field read it is;
       - anything [inline_for_extraction], which in a realized module means
         precisely that the realization does *not* define it -- that is what
         [FStarC.PSMap]'s own comment says about its [psmap_*] aliases -- so
         an external would be an unresolved symbol at link time;
       - a type abbreviation, which F* also represents as a [Sig_let]: it is
         a type declaration, and there is no such thing as an external one.
         A realized module's genuine types are handled by [with_realized]
         below. *)
    let typars, ty, cf = external_ty st l margs in
    DExternal { dx_name = nm; dx_typars = typars; dx_ty = ty; dx_target = None;
                dx_header = (if is_c_backend () then c_realized_header l else None);
                dx_flags = (if is_modelled_lid l then [Modelled] else []) @ cf }
  | Some se ->
    let d = Prof.timed "extract_sigelt"
              (fun () -> extract_sigelt st l nm margs n_holes se) in
    let d = if is_opaque || is_realized then with_no_newtype d else d in
    (* [inline_for_extraction] on a type in a realized module means what it
       says: the alias is not in the hand-written .ml, and the realization
       expects to be named through what it stands for.  [FStarC.PSMap.psmap]
       is that; [FStar.Dyn.dyn], which the realization does define, is not.
       [unfold] says the same thing more strongly -- the definition is one
       the normalizer should always expand, so the name is not meant to
       survive anywhere, least of all into a hand-written file.
       [FStar.Stubs.Tactics.V2.Builtins.ret_t] is that case: flagged
       [Realized] it printed a reference to a type its realization has no
       reason to define, and left alone section 5.5 resolves it away. *)
    let inlined = se.sigquals |> List.existsb (fun q ->
                    q = S.Inline_for_extraction ||
                    q = S.Unfold_for_unification_and_vcgen) in
    let d = if not (is_realized && not inlined) then d
            else (match (if is_c_backend () then c_realized_header l else None) with
                  | Some h -> with_c_realized h d
                  | None -> with_realized d) in
    let d = if is_modelled_lid l && not inlined then with_modelled d else d in
    let d = if Builtins.is_no_unfold_lid l then with_no_unfold d else d in
    let d = if is_krml_backend () && is_private_sigelt se then with_private d else d in
    let d = with_no_unfold_attribute l se d in
    if is_inlinable se && not (is_root st l)
    then with_inline d else d) in
  match se with
  | Some se -> with_c_header_declaration l se (with_global_rename l se d)
  | None -> d

(* [@@FStar.ExtractAs.extract_as impl] replaces a definition's body by [impl]
   for extraction.  This is how Pulse hands us its programs: the F* definition
   of a [fn] is a proof term in Pulse's own syntax, and the attribute carries
   the ordinary [Dv] F* term that it elaborates to.  The ML pipeline does the
   same thing in [FStarC.Extraction.ML.Modul.fixup_sigelt_extract_as]; unlike
   it we do not force the result to be recursive, since Custard's [Rec] flag
   drives the emission order and a spurious cycle would be noise.  Pulse's own
   knot-tying makes the recursive uses visible as ordinary occurrences of [l],
   so testing for them is enough. *)
and fixup_extract_as (se:sigelt) : ML sigelt =
  // Check before replacing the body, including definitions loaded from cache.
  ExtractAs.check_extraction_error se;
  match se.sigel, List.tryPick ExtractAs.is_extract_as_attr se.sigattrs with
  | Sig_let {lids; lbs=(is_rec, [lb])}, Some impl ->
    let self = match lb.lbname with
               | Inr fv -> mem (S.lid_of_fv fv) (Free.fvars impl)
               | Inl _ -> false in
    { se with sigel = Sig_let {lids; lbs=(is_rec || self, [{lb with lbdef = impl}])} }
  (* A [val] with the attribute is the case the ML pipeline does not handle,
     because there the implementation is always in scope: [--cmi] loads the
     [.fst] alongside the [.fsti].  Custard meets declarations whose [.fst] was
     never installed -- [Pulse.Lib.Core] is checked into the Pulse plugin and
     only its interface is shipped -- and for those the attribute is the whole
     of what we know.  It is also exactly what it was written for: [as_atomic]
     is an [admit ()] whose [extract_as] says "compile me as the identity". *)
  | Sig_declare_typ {lid; us; t}, Some impl ->
    let fv = S.lid_as_fv lid None in
    let lb = U.mk_letbinding (Inr fv) us t PC.effect_Tot_lid impl [] se.sigrng in
    { se with sigel = Sig_let {lids=[lid];
                               lbs=(mem lid (Free.fvars impl), [lb])};
              sigquals = S.Inline_for_extraction :: se.sigquals }
  | _ -> se

(* The projectors and discriminators F* derives for an inductive are one field
   read or one tag test each; leaving them as calls would make the output
   unreadable and, in C, slow. *)
(* [inline_for_extraction] in a realized module means the realization does not
   define the symbol and expects to be named through what it stands for.  A
   type abbreviation counts as one whether or not it says so: F* represents it
   as a [Sig_let] whose result is a [Type], and a type is not a value. *)
(* The letbinding [TcInductive] would have produced for a projector or a
   discriminator that [@@no_auto_projectors] left as a bare [val].  The shapes
   are copied from that pass, so what Custard extracts here is exactly what it
   extracts for an ordinary projector: the same match, which section 5's
   inlining then collapses into one [EProj] or one [EDiscrim].

   [t] is the declared type: the inductive's parameters and indices, then the
   projectee.  The *constructor*'s binders are those parameters again followed
   by the fields, so a field is looked for past the parameter count.  A
   parameter is matched by a dot pattern, since the scrutinee's type
   determines it and nothing stores it. *)
and assumed_projector_lb (st:state) (se:sigelt) (l:Ident.lident) (t:typ)
  : ML (option letbinding) =
  let env = tcenv st in
  match se.sigquals |> List.tryPick (function
          | S.Projector (c, f) -> Some (c, Some f)
          | S.Discriminator c  -> Some (c, None)
          | _ -> None) with
  | None -> None
  | Some (ctor, field) ->
    let bs, _ = U.arrow_formals_comp t in
    (* The projectee is *not* the last binder.  [arrow_formals_comp] flattens
       the whole spine, and when the projected field's own type is an arrow --
       [impl_validate: U64.t -> bool] -- the spine runs on past the projectee
       into that arrow.  Taking the last binder then scrutinizes the field's
       argument instead of the record, which is a miscompilation and not a
       rejection: [run] came out as [i.contents.impl_validate].  So find it by
       its type instead, as the first binder headed by the inductive that
       [ctor] belongs to; everything before it is a parameter or an index, and
       everything after belongs to the field.

       The trailing binders are kept and the match is applied to them, which
       is verbatim the shape F* itself used to generate for this case and the
       one [Simplify.eta_reduce] exists to clean up.  Dropping them instead
       would leave the definition with fewer binders than its declared type,
       which section 19.4 is about. *)
    let ind = TcEnv.typ_of_datacon env ctor in
    let is_projectee (b:S.binder) : ML bool =
      let hd, _ = U.leftmost_head_and_args (Mono.strip b.binder_bv.sort) in
      match (SS.compress hd).n with
      | Tm_fvar fv -> Ident.lid_equals (S.lid_of_fv fv) ind
      | Tm_uinst ({n=Tm_fvar fv}, _) -> Ident.lid_equals (S.lid_of_fv fv) ind
      | _ -> false in
    let rec split_at_projectee (bs:list S.binder)
      : ML (option (S.binder & list S.binder)) =
      match bs with
      | [] -> None
      | b :: rest ->
        if is_projectee b then Some (b, rest)
        else split_at_projectee rest in
    match split_at_projectee bs with
    | None -> None
    | Some (projectee, post) ->
      let _, cty = TcEnv.lookup_datacon env ctor in
      let all_params, _ = U.arrow_formals cty in
      let ntps = match TcEnv.num_inductive_ty_params env (TcEnv.typ_of_datacon env ctor) with
                 | Some n -> n
                 | None -> 0 in
      let var (x:bv) : ML S.pat = S.withinfo (Pat_var x) Range.dummyRange in
      let fresh (b:S.binder) : ML S.pat =
        var (S.gen_bv (Ident.string_of_id b.binder_bv.ppname) None S.tun) in
      (* [chosen] is the index of the field being projected, absent for a
         discriminator, which looks at the tag and at no field. *)
      let ctor_pat (chosen : option int) : ML S.pat =
        let args = all_params |> List.mapi (fun j b ->
          let imp = S.is_bqual_implicit_or_meta b.binder_qual in
          let p = if imp && j < ntps
                  then S.withinfo (Pat_dot_term None) Range.dummyRange
                  else fresh b in
          (p, imp)) in
        S.withinfo (Pat_cons (S.lid_as_fv ctor None, None, args)) Range.dummyRange in
      let scrut = S.bv_to_name projectee.binder_bv in
      let body =
        match field with
        | None ->
          let pt = ctor_pat None in
          let pf = var (S.new_bv None S.tun) in
          Some (S.mk (Tm_match { scrutinee = scrut; ret_opt = None;
                                 brs = [U.branch (pt, None, U.exp_true_bool);
                                        U.branch (pf, None, U.exp_false_bool)];
                                 rc_opt = None }) Range.dummyRange)
        | Some f ->
          (* By name rather than by index: the projector's own binders say
             nothing about where the field sits in the constructor. *)
          let fname = Ident.string_of_id f in
          match all_params |> List.mapi (fun j b ->
                  if j >= ntps && Ident.string_of_id b.binder_bv.ppname = fname
                  then [j] else []) |> List.flatten with
          | [] -> None
          | j :: _ ->
            let x = S.gen_bv fname None S.tun in
            let args = all_params |> List.mapi (fun k b ->
              let imp = S.is_bqual_implicit_or_meta b.binder_qual in
              let p = if k = j then var x
                      else if imp && k < ntps
                      then S.withinfo (Pat_dot_term None) Range.dummyRange
                      else fresh b in
              (p, imp)) in
            let pat = S.withinfo (Pat_cons (S.lid_as_fv ctor None, None, args))
                                 Range.dummyRange in
            Some (S.mk (Tm_match { scrutinee = scrut; ret_opt = None;
                                   brs = [U.branch (pat, None, S.bv_to_name x)];
                                   rc_opt = None }) Range.dummyRange) in
      match body with
      | None -> None
      | Some body ->
        (* The match returns the field; if the field is itself a function the
           spine had more binders, and they are handed straight back to it. *)
        let body = match post with
                   | [] -> body
                   | _ -> S.mk_Tm_app body
                            (post |> List.map (fun (b:S.binder) ->
                               S.as_arg (S.bv_to_name b.binder_bv)))
                            Range.dummyRange in
        Some (U.mk_letbinding (Inr (S.lid_and_dd_as_fv l None)) []
                t PC.effect_Tot_lid (U.abs bs body None) [] Range.dummyRange)

and is_inline_for_extraction (st:state) (se:sigelt) : ML bool =
  se.sigquals |> List.existsb (fun q -> q = S.Inline_for_extraction)
  || (match se.sigel with
      | Sig_let {lbs=(_, [lb])} ->
        let _, c = U.arrow_formals_comp lb.lbtyp in
        (* Through {!Mono.is_type_binder}, because the result is written
           [eqtype] as often as [Type] and an abbreviation has to be unfolded
           before it can be recognised. *)
        is_type_binder (tcenv st) (S.mk_binder (S.new_bv None (U.comp_result c)))
      | _ -> false)

and is_inlinable (se:sigelt) : ML bool =
  (se.sigquals |> List.existsb (fun q ->
     match q with
     | S.Projector _ | S.Discriminator _ -> true
     | _ -> false))
  (* An [inline_for_extraction] definition given by [extract_as] is a wrapper
     written to disappear: every one of them in ulib and Pulse is an identity
     or a constant.  Left standing they defeat the backends that need to see
     the operation itself -- karamel rejects [let tmp = r[0] <- x in as_atomic
     tmp], because an assignment is a statement and only the inlined form puts
     it in statement position. *)
  || (se.sigquals |> List.existsb (fun q -> q = S.Inline_for_extraction)
      && Some? (List.tryPick ExtractAs.is_extract_as_attr se.sigattrs))
  || U.has_attribute se.sigattrs PC.custard_inline_attr

and with_inline (d:decl) : ML decl =
  match d with
  | DLet l when not (l.dl_flags |> List.existsb Rec?) ->
    DLet { l with dl_flags = Inline :: l.dl_flags }
  | d -> d

(* On the karamel backends, F*'s [private] qualifier and the internal
   [KrmlPrivate] attribute (see {!is_krml_private}) become karamel's [Private],
   as they did with the legacy krml extraction: karamel then emits the
   definition [static] and keeps it out of the header, and drops the flag
   itself if a definition turns out to be used from another file.  The
   direct C backends decide storage from [Root] instead (section 24). *)
and is_krml_backend () : ML bool =
  match Options.codegen_name () with
  | "KrmlC" | "KrmlRust" -> true
  | _ -> false

and is_private_sigelt (se:sigelt) : ML bool =
  List.contains S.Private se.sigquals ||
  se.sigattrs |> List.existsb (fun attr ->
    match (SS.compress attr).n with
    | Tm_constant (Const_string ("KrmlPrivate", _)) -> true
    | _ -> false)

and with_private (d:decl) : ML decl =
  match d with
  | DLet l -> DLet { l with dl_flags = Private :: l.dl_flags }
  | DType t -> DType { t with dt_flags = Private :: t.dt_flags }
  | DExternal x -> DExternal { x with dx_flags = Private :: x.dx_flags }
  | d -> d

(* [@@custard_opaque]: the representation is fixed outside F*, so neither
   erasure nor the newtype collapse of section 5.2 may touch it. *)
and with_no_newtype (d:decl) : ML decl =
  match d with
  | DType t ->
    DType { t with dt_flags = NoNewtype :: List.filter (fun f -> not (Erased? f)) t.dt_flags }
  | d -> d

(* A type of a realized module (section 8.2): the declaration stays, so that
   the passes can see its constructors and fields, but it belongs to the
   hand-written OCaml file and only the backend's reference to it is emitted.
   The flag rides on the declaration; {!with_no_newtype} above has already
   pinned the representation.

   This applies to an abbreviation too, and has to: [FStar.Set.set a = a ->
   prop] is realized by an OCaml [type 'a set], and expanding the F\* model
   instead would give every operation the model's type rather than the
   realization's.  The obligation it puts on a realization is that every type
   its interface names is in the .ml, abbreviations included -- ML extraction
   does not need that, because it prints few type annotations, and Custard
   does, because it prints them all.  See section 8.2. *)
and with_realized (d:decl) : ML decl =
  match d with
  | DType t -> DType { t with dt_flags = Realized :: t.dt_flags }
  | d -> d

(* Section 128.2.  On a C backend, a module realized in C as well has no F*
   shape to keep: the header's declaration is the type, and the F* one is the
   model that was compiled away.  So the declaration becomes abstract and
   carries the header, which is exactly what an [@@custard_extern] type gets.
   [Realized] is deliberately *not* added on top -- it means "hand-written
   OCaml", and here the answer comes from the C side. *)
and with_c_realized (h:string) (d:decl) : ML decl =
  match d with
  | DType t ->
    (* The target name is written down rather than left to the printer's own
       spelling of [dt_name]: on the karamel path a type Custard does not emit
       is still a lident in Custard's namespace, and only an [Extern] carrying
       a name reaches the rename table that strips it. *)
    DType { t with dt_body = TAbstract;
            dt_flags = Extern (Some (mangled_name t.dt_name), Some h)
                       :: NoNewtype :: t.dt_flags }
  | d -> d

(* Section 20.  Unlike {!with_realized} this marks values too: a model's
   operations are karamel's to translate, at their use sites, so Custard must
   emit no declaration for them either.  Everything else about the declaration
   is kept -- the shape, the arity, the polymorphism -- because the passes
   still have to typecheck uses of it. *)
(* Section 77.  [--custard_no_unfold]: keep the abbreviation. *)
and with_no_unfold (d:decl) : ML decl =
  match d with
  | DType t -> DType { t with dt_flags = NoUnfold :: t.dt_flags }
  | d -> d

and with_modelled (d:decl) : ML decl =
  match d with
  | DType t -> DType { t with dt_flags = Modelled :: t.dt_flags }
  | DExternal x -> DExternal { x with dx_flags = Modelled :: x.dx_flags }
  | DLet l -> DLet { l with dl_flags = Modelled :: l.dl_flags }
  | d -> d

and is_modelled_lid (l:Ident.lident) : ML bool =
  Builtins.is_krml_model_name
    (Builtins.no_fstar_stubs (Ident.ns_of_lid l |> List.map Ident.string_of_id))
    (Ident.string_of_id (Ident.ident_of_lid l))

(* The type an external is *used* at.  An external has no body to specialize,
   but its declared type is still polymorphic, and taking it at face value
   would type every call to [FStar.Pervasives.Native.fst] as returning [any] --
   which is how a hand-written realization written polymorphically, as they all
   are, would otherwise poison every program that touches it.

   Nothing about the target changes: OCaml's [fst] really is polymorphic, so
   naming its result type at the instantiation the call site asked for is
   describing the target more precisely, not coercing it.  So the [Mono]
   arguments are substituted into the declared type and their binders dropped,
   exactly as [specialize] does for a definition; the [Poly] binders stay, and
   erasure handles them as usual. *)
and external_ty (st:state) (l:Ident.lident) (margs:list (int & term))
  : ML (list string & cty & list flag) =
  match lookup_lid_typ st l with
  | None -> ([], TAny, [])
  | Some ((_, ty), _) ->
    let cs = binder_classes st l in
    (* The *unfolded* spine, because that is the one [cs] is indexed against
       ({!Mono.classify_demand} takes it) and the one every call site's
       argument list is computed from.  Stopping at an abbreviation in the
       codomain instead makes the declaration and its calls disagree about
       arity: EverParse's [val cbor_det_major_type () : get_major_type_t _]
       has one binder before the abbreviation and two after, so the erased
       [unit] in front was kept here -- there being no later binder to carry
       the thunk -- and dropped at the call, which karamel then rejects as
       [cbor_det_t vs ()].  With the spine unfolded the [unit] is one of two
       binders on both sides and both drop it. *)
    let bs, c = Mono.arrow_formals_unfold (tcenv st) ty in
    (* Section 85.  The names this signature writes into a template-id.  A
       [Mono] value binder among them is exempt from the rule just below, and
       for the reason that rule already gives for a type argument: it is
       substituted into the *signature*, so nothing is discarded and the
       realization does learn what it was -- [wm::frag<16>] says 16.  Decided
       by name rather than by position, because [cs] is indexed against
       [Mono.arrow_formals_unfold]'s spine and the names are collected from
       [U.arrow_formals_comp]'s, and the two differ exactly when an
       abbreviation stands in the codomain (section 74). *)
    let tmpl_names = template_index_names st
                       ((bs |> List.map (fun (b:S.binder) -> b.binder_bv.sort))
                        @ [U.comp_result c]) in
    (* ... but not when exempting it would leave the external with no runtime
       parameter at all in front of an impure codomain.  [Mono.keep_thunk]
       recovers a thunk by *un*-dropping the last binder, which is not
       available here: the whole point of a template index is that it is
       substituted, so it cannot also be retained, and a thunk would have to be
       synthesized rather than recovered.  That is the gap [keep_thunk]'s
       comment already records for a definition all of whose binders are
       [Mono].  Until it is closed, the honest answer is the error that was
       being raised anyway -- [wm::frag<16> f = wm::mk;] is the object-instead-
       of-call miscompilation §32.5 refuses, and reaching it by a new route is
       not a reason to start tolerating it. *)
    let rec has_runtime (bs:binders) (cs:list bclass) : ML bool =
      match bs, cs with
      | [], _ -> false
      | b :: bs, [] ->
        not (Mono.is_erased_binder (tcenv st) b) || has_runtime bs []
      | b :: bs, c :: cs -> Poly? c || has_runtime bs cs in
    let has_runtime_param = has_runtime bs cs in
    let would_be_value = not has_runtime_param && not (U.is_pure_or_ghost_comp c) in
    let is_tmpl_index (b:S.binder) : ML bool =
      not would_be_value &&
      tmpl_names |> List.existsb (fun v -> bv_eq v b.binder_bv) in
    (* A [Mono] binder the call site did not supply is a call that could not be
       specialized; its type variable is not a parameter the caller will
       instantiate, so it becomes [any] here just as it did before, rather
       than escaping as a free variable. *)
    let rec go (i:int) (bs:binders) (cs:list bclass) (subst:list subst_elt)
               (keep:binders) (anys:list string) (gone:binders)
      : ML (binders & list subst_elt & list string & binders) =
      match bs with
      | [] -> (List.rev keep, subst, anys, List.rev gone)
      | b :: bs' ->
        let cs' = match cs with [] -> [] | _ :: cs' -> cs' in
        let cls = match cs with [] -> Poly | c :: _ -> c in
        let sort = SS.subst subst b.binder_bv.sort in
        let b' = { b with binder_bv = { b.binder_bv with sort = sort } } in
        (match cls, margs |> List.tryFind (fun (j, _) -> j = i) with
         | Mono, Some (_, a) when not (is_type_binder (tcenv st) b) &&
                                  not (is_tmpl_index b) ->
           (* Section 32.5.  Specialization works by substituting the argument
              into a *body*.  An external has none, so a [Mono] value argument
              is substituted into nothing: the signature loses the binder, the
              argument is discarded, and the realization -- a single fixed C
              symbol -- never learns what it was.

              What comes out compiles.  [launch ({nblk = 1ul; f = ...})]
              becomes [extern uint32_t kpr_launch;] and [return kpr_launch;],
              which is a silent miscompilation of exactly the kind section 6
              refuses elsewhere; with a capture it becomes [kpr_launch(k)]
              against an object declaration, which at least does not compile.

              A [Mono] *type* argument is a different thing and stays allowed:
              it is substituted into the signature, which is the whole content
              of a type argument, and nothing is lost. *)
           custard_error st E.Error_CustardMonoExternal [
             text ("Custard: binder " ^ show i ^ " (" ^
                   Ident.string_of_id b.binder_bv.ppname ^ ") of " ^
                   Ident.string_of_lid l ^
                   " is monomorphized, but " ^ Ident.string_of_lid l ^
                   " is external.");
             text "Specialization substitutes the argument into the \
                   definition's body, and an external has no body, so the \
                   argument would be discarded and the realization would \
                   never see it.";
             text "Drop the [@@@monomorphize] annotation and pass it at \
                   runtime, or give the definition a body Custard can \
                   compile.  A monomorphized *type* argument is fine: it is \
                   substituted into the signature, which is all a type \
                   argument is.";
             (* Section 68.  The third way out, and for a plugin the usual
                one: the premise here is that specialization would discard the
                argument because there is no body to substitute it into.  A
                rule does not have that premise -- it replaces the call
                outright and is handed the argument's term, which is exactly
                what a target intrinsic with a compile-time operand needs. *)
             text "Or register a rule for it.  A rule replaces the call \
                   rather than specializing a body, and is handed the \
                   monomorphized argument's term, so nothing is discarded -- \
                   which is how a target intrinsic with a compile-time \
                   operand is normally expressed." ]
         | Mono, Some (_, a) -> go (i + 1) bs' cs' (NT (b.binder_bv, a) :: subst) keep anys gone
         (* Section 5.1.  [split_mono_args] deletes a [Dropped] argument
            outright -- it is not even passed as [()] -- so a declaration that
            keeps the binder is one parameter longer than every call to it.
            EverParse's [val cbor_det_major_type () : get_major_type_t _] is
            that: the [unit] is [Dropped], the call passes only the [cbor_det_t]
            and karamel rejects the two against each other.  The parameter is
            gone from the emitted code either way; the only question is whether
            the declaration agrees, and the warning below is what tells the
            author an external's prototype moved.

            A *type* binder is exempt for the reason the [Mono] case gives:
            it leaves the value spine by design and becomes a [dx_typars]
            entry, so dropping it does not shorten the call -- it unbinds the
            variable the signature still mentions.  The Rust backend's
            modelled [Pulse.Lib.Slice.slice t] is that. *)
         | Dropped, _ when not (is_type_binder (tcenv st) b) ->
           go (i + 1) bs' cs' subst keep anys (b' :: gone)
         | Mono, None when is_type_binder (tcenv st) b && is_root st l ->
           (* Section 64.  A root is reached from no F* call site -- that is
              what makes it a root -- so "the call site did not supply it"
              says nothing about whether the instantiation is known.  For a
              root the callers are rule-synthesized [EQual] nodes, which do
              carry type arguments, and collapsing to [any] here throws away
              the only thing that could have used them.

              So the parameter is kept, and the declaration stays
              polymorphic for exactly one more pass: {!Monomorphize} sees
              the instantiations written in the IR and emits one external
              per distinct type vector, which is what the extractor already
              does for an ordinary external through [margs]. *)
           go (i + 1) bs' cs' subst (b' :: keep) anys gone
         | Mono, None when is_type_binder (tcenv st) b ->
           go (i + 1) bs' cs' subst (b' :: keep) (name_of_bv b.binder_bv :: anys) gone
         | _ -> go (i + 1) bs' cs' subst (b' :: keep) anys gone)
    in
    let keep, subst, anys, gone = go 0 bs cs [] [] [] [] in
    let c = SS.subst_comp subst c in
    let typars = keep |> List.collect (fun b ->
                   let n = name_of_bv b.binder_bv in
                   if Mono.is_type_param (tcenv st) b && not (List.mem n anys) then [n] else []) in
    (* Built from [keep] rather than by handing [U.arrow keep c] to
       {!ty_of_typ}: rebuilding the arrow closes its binders, and reopening
       them names them afresh, so the [TVar]s in the result would no longer be
       the ones [typars] lists and a call site's instantiation would miss
       them. *)
    (* Section 7.5, as for any arrow ({!ty_of_typ}): a reifiable codomain is
       its representation, and the external returns that closure purely.  Every
       call site reifies -- [assume val dump : string -> Tac unit] is applied
       to its proof state too -- so a declaration that kept [Tac unit] as
       [unit] would be one argument short of each of its calls. *)
    let res, e =
      if Effects.is_reifiable (tcenv st) (U.comp_effect_name c)
      then ty_of_typ st (Effects.reify_comp (env_for_comp (tcenv st) c) c), E_Pure
      else ty_of_typ st (Effects.result_typ (tcenv st) c), eff_of_comp st c in
    (* Section 128.  [keep_thunk], as a definition's own binders get: an
       external whose every binder is erased in front of an impure codomain
       would otherwise be declared as a *value*, and every call site -- which
       computes its spine from the same F* type and therefore does apply the
       thunk -- would be applying something the declaration says is not a
       function.  Pulse's [new_lock (v:slprop)] is exactly that. *)
    let flags = Mono.keep_thunk (tcenv st) keep c
                  (Mono.erased_binders (tcenv st) (U.arrow keep c)) in
    let vs = drop_flagged flags keep in
    (* Section 49.3.  Erasure is Custard's own business everywhere except here.
       An external's prototype is fixed outside F*, in a header Custard cannot
       see, so dropping a binder changes the emitted call's arity against a
       declaration that did not change with it.  A *pure* [unit -> unit]
       parameter really is a specification and really should be erased -- and
       it is also the shape a CUDA kernel has, since every kernel returns
       void, so it is what a user reaches for first.  Against a variadic
       macro like [KPR_KCALL] the wrong arity even compiles.

       Two exclusions, and both are the author having already said so:
       a type binder leaves the value spine by design and becomes a
       [dx_typars] entry, and a binder whose sort's head carries F*'s own
       [erasable] attribute is a declaration that it carries nothing.  The
       latter is the whole of section 47.2's idiom -- an external type indexed
       by [G.erased nat] -- which would otherwise warn on every correct use.
       What is left is erasure Custard *inferred*, which is the case the
       author has no way to see. *)
    (* Erasure the author *declared* -- [erased t], [squash p], a type
       carrying the [erasable] attribute -- is not news: it is the point of
       writing it that way, and Section 47.2's indexed-external idiom depends
       on it.  Only erasure Custard *inferred* is worth a warning.  Note
       [non_informative] unfolds abbreviations, which a direct check of the
       head fvar's attributes does not: Section 47.2's index type is an
       [unfold] abbreviation whose own name carries no attribute, so the
       sort has to be unfolded first.

       The arrow case must be excluded by hand.  [non_informative] descends
       into an arrow's codomain, so it calls [unit -> unit] non-informative
       -- which is true of its *result* and is exactly the parameter this
       warning exists to report.  A function-typed parameter is never
       "declared erased": what makes it vanish is that it is pure, which is
       an inference, not a declaration. *)
    let declared_erased (b:S.binder) : ML bool =
      let t = N.unfold_whnf (tcenv st) b.binder_bv.sort in
      match (SS.compress t).n with
      | Tm_arrow _ -> false
      | _ -> TcEnv.non_informative (tcenv st) t in
    let dropped = List.zip keep flags
                  |> List.collect (fun (b, e) ->
                       if e && not (is_type_binder (tcenv st) b)
                          && not (declared_erased b)
                       then [Ident.string_of_id b.binder_bv.ppname] else []) in
    (* [gone] is reported by the same rule.  A [Dropped] binder leaves the
       declaration one step earlier than the ones [flags] marks -- [go]
       deletes it, so it is not in [keep] at all -- but it is the same news
       for the same reader: a parameter the C prototype still has is not
       being passed.  Reporting only the late ones would silence exactly the
       case section 49.3 exists for, since a pure [unit -> unit] parameter
       that is not the last binder is [Dropped] rather than thunk-kept. *)
    let dropped = dropped @
                  (gone |> List.collect (fun (b:S.binder) ->
                     if not (declared_erased b)
                     then [Ident.string_of_id b.binder_bv.ppname] else [])) in
    if Cons? dropped then
      custard_warning st E.Warning_CustardExternErasure [
        text ("Custard erased " ^ show (List.length dropped) ^
              " parameter(s) of the external " ^ Ident.string_of_lid l ^
              ": " ^ String.concat ", " dropped ^ ".");
        text "An external's prototype is fixed outside F*, so the generated \
              call now has fewer arguments than the C declaration it is \
              checked against.";
        text "A pure function-typed parameter is the usual cause: \
              [unit -> unit] is a specification and is erased, while \
              [unit -> FStar.All.ML unit] is a computation and is kept.";
        text "If the parameter really carries nothing, write its type as \
              [erased t], which says so and silences this."];


    (* A binder the rule above put back carries nothing -- its argument is
       [()], as [Mono.unit_binders] tells the call site -- so [unit] is its
       type and not whatever its sort says (section 72.2). *)
    let bty (b:S.binder) : ML cty =
      if Mono.is_erased_binder (tcenv st) b then TUnit
      else ty_of_typ st b.binder_bv.sort in
    let rec build (bs:binders) : ML cty =
      match bs with
      | [] -> res
      | [b] -> TArrow (bty b, e, res)
      | b :: bs -> TArrow (bty b, E_Pure, build bs) in
    (typars, subst_cty (anys |> List.map (fun a -> (a, TAny))) (build vs),
     cherry_mode_flags vs)

(* Section 140.  [[@@custard_c_static_assert]]: a lemma about values the C
   build supplies, checked by the C compiler.

   A proof about an [assume val] that C defines -- an offset, a size, a
   configuration macro -- is only as good as the C build's agreement with the
   statement, and nothing else in the pipeline ever compares the two.  This
   turns the statement into a C constant expression and emits it as a static
   assertion, so a build that falsifies it does not compile.

   The translation is deliberately narrow, and sound rather than complete: a
   statement it does not understand is an error naming the subterm, never a
   weaker check.  The connectives map to C's logical operators; integer
   arithmetic is computed at [uint64_t], and every operation also contributes
   a condition under which that computation is exact (no wrap-around, no
   negative intermediate, no zero divisor), conjoined in front of the
   statement.  So the C expression is true only if the guards hold, and
   then it computes the same integers F* means.  A [bool] subterm that is
   not one of [Prims]' integer comparisons is compiled as any other code
   would be, which is how [UInt64.lt x y] and a [@@CMacro] value get in. *)
and static_assert_decl (st:state) (l:Ident.lident) (nm:name) (t:typ) : ML decl =
  let who = Ident.string_of_lid l in
  let refuse (#a:Type) (why:string) : ML a =
    custard_error st E.Fatal_ExtractionUnsupported [
      text ("Custard: " ^ who ^ " is marked [@@custard_c_static_assert], but " ^ why);
      text "A static assertion is checked once, by the C compiler, so its \
            statement can only be built from the connectives, integer \
            arithmetic and comparisons, literals, [v] of an unsigned machine \
            integer, and [bool] terms Custard compiles (see \
            FStar.Attributes.custard_c_static_assert)." ] in
  let strip (t:term) : ML term = U.unmeta (U.unascribe (SS.compress t)) in
  let beta (t:term) : ML term = N.normalize [TcEnv.Beta] (tcenv st) t in
  let is_lid (x:Ident.lident) (t:term) : ML bool =
    match (SS.compress (U.un_uinst (strip t))).n with
    | Tm_fvar fv -> S.fv_eq_lid fv x
    | _ -> false in
  let trivial (p:term) : ML bool =
    is_lid PC.true_lid p ||
    (match U.un_squash (strip p) with
     | Some q -> is_lid PC.true_lid q
     | None -> false) in
  (* The head's name, the explicit arguments and the implicit ones. *)
  let head_args (t:term) : ML (option (string & list term & list term)) =
    let hd, args = U.head_and_args_full (strip t) in
    match (SS.compress (U.un_uinst (strip hd))).n with
    | Tm_fvar fv ->
      Some (Ident.string_of_lid (S.lid_of_fv fv),
            args |> List.collect (fun (a, q) -> if S.is_aqual_implicit q then [] else [a]),
            args |> List.collect (fun (a, q) -> if S.is_aqual_implicit q then [a] else []))
    | _ -> None in

  (* The statement, out of the lemma's type.  Since F* moved specifications
     into result types, [Lemma p] is [unit] refined by [p] (or [squash p]),
     and a [requires] is a trailing [squash] binder: so a binder that is not
     [unit] is either that, which is a precondition, or an argument. *)
  let bs, c = U.arrow_formals_comp t in
  bs |> List.iter (fun (b:S.binder) ->
    let sort = U.unrefine b.binder_bv.sort in
    if is_lid PC.unit_lid sort then ()
    else if Some? (U.un_squash (strip b.binder_bv.sort))
    then refuse "it has a precondition."
    else refuse "it takes an argument that is not [unit].");
  let res = U.comp_result c in
  let stmt = U.refinement_hypothesis res U.exp_unit in
  if trivial stmt || is_lid PC.true_lid stmt
  then refuse "its type states nothing." else

  let u64 = TInt (Unsigned, W64) in
  let w64 = Some (PInt (Unsigned, W64)) in
  let bool_ty = ty_of_constant st (CBool true) in
  let mk_op (o:op) (w:option prim_ty) (ty:cty) (es:list expr) : expr =
    mk (EOp ({ po_op = o; po_ty = w }, es)) ty E_Pure in
  let is_bool (ty:cty) : ML bool =
    match ty, bool_ty with
    | TApp (n1, []), TApp (n2, []) -> string_of_name n1 = string_of_name n2
    | _ -> false in
  let tt (b:bool) : expr = mk (EConst (CBool b)) bool_ty E_Pure in
  let conj (a b:expr) : expr = mk_op And None bool_ty [a; b] in
  let cmp (o:op) (a b:expr) : expr = mk_op o w64 bool_ty [a; b] in
  let max_u64 : int = 18446744073709551615 in
  let lit (n:int) (src:term) : ML expr =
    if n < 0 || n > max_u64
    then refuse ("its statement has the literal " ^ show n ^ ", which is not \
                  representable as a [uint64_t] (in " ^ show src ^ ").")
    else mk (EConst (CInt (n, Dec, Some (Unsigned, W64)))) u64 E_Pure in
  let max_e = mk (EConst (CInt (max_u64, Hex, Some (Unsigned, W64)))) u64 E_Pure in
  let zero = mk (EConst (CInt (0, Dec, Some (Unsigned, W64)))) u64 E_Pure in
  let guards : ref (list expr) = mk_ref [] in
  let guard (g:expr) : ML unit = guards := g :: !guards in

  (* Reducing a closed term to a literal.  [Unascribe] and [Unmeta] because
     a definition such as [let n : nat = 16384 / 8] keeps its ascription. *)
  let const_steps = [TcEnv.AllowUnboundUniverses; TcEnv.EraseUniverses;
                     TcEnv.UnfoldUntil delta_constant; TcEnv.Zeta; TcEnv.Iota;
                     TcEnv.Primops; TcEnv.Beta; TcEnv.Unascribe; TcEnv.Unmeta] in
  (* The definiens of a top-level constant at the head of [t], unfolded by
     hand as [unfold_typ_abbrev] does: under [--lax] the head may lack its
     universe instantiation, which the normalizer insists on. *)
  let unfolds : ref int = mk_ref 0 in
  let unfold_head (t:term) : ML (option term) =
    let hd, args = U.head_and_args_full t in
    match (SS.compress (U.un_uinst hd)).n with
    | Tm_fvar fv ->
      (match TcEnv.lookup_definition [TcEnv.Unfold S.delta_constant] (tcenv st)
               (S.lid_of_fv fv) with
       | Some (univs, def) ->
         let _, def = TcEnv.inst_tscheme_with (univs, def)
                        (List.map (fun _ -> U_zero) univs) in
         Some (N.normalize [TcEnv.Beta] (tcenv st) (S.mk_Tm_app def args t.pos))
       | None -> None)
    | _ -> None in

  (* An unsigned machine integer, widened to [uint64_t].  A closed term that
     reduces to a literal is that literal, so that a constant the proofs
     define need not also exist in C. *)
  let machine (a:term) : ML expr =
    let a' = strip (N.normalize const_steps (tcenv st) a) in
    match a'.n with
    | Tm_constant (Const_machine_int (n, _, Unsigned, _)) -> lit n a
    | _ ->
      let e = expr_of_term st a in
      match e.ty with
      | TInt (Unsigned, W64) -> e
      | TInt (Unsigned, _) -> mk (ECast (e, u64)) u64 E_Pure
      | _ -> refuse ("its statement uses " ^ show a ^ ", which is not an \
                      unsigned machine integer.") in

  (* The operators as this F* names them (FStarC.Parser.Const). *)
  let op_name (l:Ident.lident) : string = Ident.string_of_lid l in

  (* An operation on two translated operands.  Two literals are folded,
     when the result is a [uint64_t]; otherwise the operation is computed in
     C, with the guard that it neither wraps nor divides by zero. *)
  let as_lit (x:expr) : option int =
    match x.e with EConst (CInt (n, _, _)) -> Some n | _ -> None in
  let rec int_tr (t:term) : ML expr =
    let t = strip t in
    match t.n with
    | Tm_constant (Const_int (n, _)) -> lit n t
    | _ ->
    (* A closed term that reduces to a literal is that literal. *)
    match (strip (N.normalize const_steps (tcenv st) t)).n with
    | Tm_constant (Const_int (n, _)) -> lit n t
    | _ ->
    match head_args t with
    | Some (nm, [a; b], _) when nm = op_name PC.op_Plus ->
      arith t Add a b (fun x y -> Some (x + y))
        (fun a b -> cmp Lte a (mk_op Sub w64 u64 [max_e; b]))
    | Some (nm, [a; b], _) when nm = op_name PC.op_Minus ->
      arith t Sub a b (fun x y -> Some (x - y)) (fun a b -> cmp Lte b a)
    | Some (nm, [a; b], _) when nm = op_name PC.op_Star ->
      arith t Mult a b (fun x y -> Some (x * y))
        (fun a b -> mk_op Or None bool_ty [cmp Eq b zero;
                                           cmp Lte a (mk_op Div w64 u64 [max_e; b])])
    | Some (nm, [a; b], _) when nm = op_name PC.op_Slash ->
      arith t Div a b (fun x y -> if y = 0 then None else Some (x / y))
        (fun _ b -> cmp Neq b zero)
    | Some (nm, [a; b], _) when nm = op_name PC.op_Percent ->
      arith t Mod a b (fun x y -> if y = 0 then None else Some (x % y))
        (fun _ b -> cmp Neq b zero)
    | Some (nm, [a], _) when List.mem nm ["FStar.UInt8.v"; "FStar.UInt16.v"; "FStar.UInt32.v";
                                          "FStar.UInt64.v"; "FStar.SizeT.v"] ->
      machine a
    | _ ->
      (* A constant of the proofs that the normalizer did not unfold: its
         definiens is translated in its place. *)
      let budget = !unfolds in
      match unfold_head t with
      | Some def when budget < 64 ->
        unfolds := budget + 1;
        int_tr def
      | _ -> refuse ("its statement has the integer term " ^ show t ^
                     ", which is neither arithmetic nor a value Custard can \
                      name in C.")
  and arith (t:term) (o:op) (a b:term) (f:int -> int -> option int)
            (ok:expr -> expr -> expr) : ML expr =
    let a = int_tr a in
    let b = int_tr b in
    let folded =
      match as_lit a, as_lit b with
      | Some x, Some y ->
        (match f x y with
         | Some n when n >= 0 && n <= max_u64 -> Some (lit n t)
         | _ -> None)
      | _ -> None in
    match folded with
    | Some e -> e
    | None -> guard (ok a b); mk_op o w64 u64 [a; b] in

  (* What an equality is at: the type argument of [==] and [=]. *)
  let eq_at (ty:term) (a b:term) : ML expr =
    let ty = strip (U.unrefine (strip ty)) in
    match head_args ty with
    | Some (nm, [], _) when List.mem nm ["Prims.int"; "Prims.nat"; "Prims.pos"] ->
      cmp Eq (int_tr a) (int_tr b)
    | Some (nm, [], _) when List.mem nm ["FStar.UInt8.t"; "FStar.UInt16.t"; "FStar.UInt32.t";
                                         "FStar.UInt64.t"; "FStar.SizeT.t"] ->
      cmp Eq (machine a) (machine b)
    | _ -> refuse ("its statement compares values of type " ^ show ty ^
                   "; only integers and unsigned machine integers can be \
                    compared.") in

  let rec bool_tr (t:term) : ML expr =
    let t = strip t in
    match t.n with
    | Tm_constant (Const_bool b) -> tt b
    | _ ->
    match head_args t with
    | Some (nm, [a; b], _) when nm = op_name PC.op_And -> conj (bool_tr a) (bool_tr b)
    | Some (nm, [a; b], _) when nm = op_name PC.op_Or ->
      mk_op Or None bool_ty [bool_tr a; bool_tr b]
    | Some (nm, [a], _) when nm = op_name PC.op_Not -> mk_op Not None bool_ty [bool_tr a]
    | Some (nm, [a; b], _) when nm = op_name PC.op_LT -> cmp Lt (int_tr a) (int_tr b)
    | Some (nm, [a; b], _) when nm = op_name PC.op_LTE -> cmp Lte (int_tr a) (int_tr b)
    | Some (nm, [a; b], _) when nm = op_name PC.op_GT -> cmp Gt (int_tr a) (int_tr b)
    | Some (nm, [a; b], _) when nm = op_name PC.op_GTE -> cmp Gte (int_tr a) (int_tr b)
    | Some (nm, [a; b], [ty]) when nm = op_name PC.op_Eq -> eq_at ty a b
    | Some (nm, [a; b], [ty]) when nm = op_name PC.op_notEq -> mk_op Not None bool_ty [eq_at ty a b]
    | _ ->
      let e = expr_of_term st t in
      if is_bool e.ty && is_pure e.eff then e
      else refuse ("its statement has the boolean term " ^ show t ^
                   ", which Custard does not compile to a pure [bool].") in

  let rec prop_tr (t:term) : ML expr =
    let t = strip t in
    match head_args t with
    | Some ("Prims.l_True", [], _) -> tt true
    | Some ("Prims.l_False", [], _) -> tt false
    | Some ("Prims.l_and", [a; b], _) -> conj (prop_tr a) (prop_tr b)
    | Some ("Prims.l_or", [a; b], _) -> mk_op Or None bool_ty [prop_tr a; prop_tr b]
    | Some ("Prims.l_imp", [a; b], _) ->
      mk_op Or None bool_ty [mk_op Not None bool_ty [prop_tr a]; prop_tr b]
    | Some ("Prims.l_iff", [a; b], _) -> mk_op Eq None bool_ty [prop_tr a; prop_tr b]
    | Some ("Prims.l_not", [a], _) -> mk_op Not None bool_ty [prop_tr a]
    | Some ("Prims.b2t", [a], _) -> bool_tr a
    | Some (nm, [a], _) when nm = "Prims.squash" || nm = "Prims.auto_squash" -> prop_tr a
    | Some ("Prims.eq2", [a; b], [ty]) -> eq_at ty a b
    | _ -> refuse ("its statement has the proposition " ^ show t ^
                   ", which has no C counterpart.") in

  let body = prop_tr stmt in
  let body = List.fold_left (fun acc g -> conj g acc) body !guards in
  DLet { dl_name = nm; dl_typars = []; dl_binders = []; dl_ret = bool_ty;
         dl_eff = E_Pure; dl_body = body; dl_flags = [StaticAssert who] }

and extract_sigelt (st:state) (l:Ident.lident) (nm:name) (margs:list (int & term))
                   (n_holes:int) (se:sigelt)
  : ML decl =
  (* Section 130.  Attached here rather than in each producer below, because
     every one of them builds a [DType] from the same sigelt and the question
     -- did the source ask for a ppx? -- is the same for all of them.
     Duplicates are filtered, so the [Sig_bundle] case going round again does
     not add the flag twice. *)
  with_deriving l (deriving_flags (source_attrs se l))
                (extract_sigelt_body st l nm margs n_holes se)

and extract_sigelt_body (st:state) (l:Ident.lident) (nm:name) (margs:list (int & term))
                        (n_holes:int) (se:sigelt)
  : ML decl =
  (* Section 140.  Before anything else: such a lemma is a specification, and
     every route below would erase it. *)
  match static_assert_type st l se with
  | Some t -> static_assert_decl st l nm t
  | None ->
  match se.sigel with
  | Sig_let {lbs=(is_rec, lbs)} ->
    (match lbs |> List.tryFind (fun lb ->
             match lb.lbname with
             | Inr fv -> Ident.lid_equals (S.lid_of_fv fv) l
             | Inl _ -> false) with
     | Some lb ->
       (* A type abbreviation is a [Sig_let] too; it must not become a value. *)
       if is_type_sig st lb.lbtyp
       then (let d = Prof.timed "abbrev" (fun () -> extract_type_abbrev st nm lb) in
             if is_erasable st se || is_prop_sig st lb.lbtyp
             then with_erased_flag d else d)
       else Prof.timed "letbinding"
              (fun () -> extract_letbinding st l nm lb is_rec margs n_holes)
     | None -> DExternal { dx_name = nm; dx_typars = []; dx_ty = TAny; dx_target = None; dx_header = None; dx_flags = [] })

  | Sig_declare_typ {t} ->
    (* An [assume val], or a type whose definition is not available: an
       external symbol, to be realized by the backend or by a custom rule
       (section 8). *)
    if is_type_sig st t
    then
      (* The declaration's arity is its kind's type binders.  It has to be
         written down even though the type has no body: a use of it carries
         those arguments, and a declaration that binds none of them would not
         be the same type constructor. *)
      let bs, _ = U.arrow_formals t in
      let ps = bs |> List.collect (fun b ->
                 if Mono.is_type_param (tcenv st) b then [name_of_bv b.binder_bv] else []) in
      let extern = match Builtins.extern_type_of_lid l with
                   | Some x -> [Extern (x.Builtins.x_name, x.Builtins.x_header); NoNewtype]
                   | None -> [] in
      let refbind = reference_flags l se.sigattrs (Cons? extern) in
      DType { dt_name = nm; dt_params = ps; dt_body = TAbstract;
              dt_flags = extern @ refbind @
                         (if is_erasable st se || is_prop_sig st t
                          then [Erased] else []) }
    else
      (* [@@no_auto_projectors] makes F* declare a type's projectors and
         discriminators without defining them: [TcInductive] emits the [val]
         and stops there.  They are still derived from the type declaration
         and still mean exactly one field read or one tag test, so Custard
         builds the definition F* would have built and extracts that.  Left
         as externals they would be unresolved symbols at link time; Pulse's
         [st_term] carries the attribute, and its projectors are what a
         record update compiles to. *)
      (match assumed_projector_lb st se l t with
       | Some lb -> with_inline (extract_letbinding st l nm lb false margs n_holes)
       | None ->
         (* Section 63.2.  Falling through to an external is right for a
            float module's own axioms, but not for a misspelling of its
            vocabulary, which would only be reported by the linker. *)
         (match Builtins.float_vocabulary_hint l with
          | Some want ->
            E.log_issue0 E.Warning_CustardFloatVocabulary [
              text ("Custard: " ^ Ident.string_of_lid l ^ " is declared in a \
                     floating-point module, but it is not part of the \
                     vocabulary Custard recognizes, so it becomes an \
                     external symbol.");
              text ("Did you mean to name it [" ^ want ^ "]?  Custard spells \
                     IEEE equality [ieee_eq] because [eq] does not say which \
                     equality is meant --- bitwise equality distinguishes the \
                     two zeros and makes a NaN equal to itself, and no C \
                     comparison operator does either.") ]
          | None -> ());
         (* Section 63.3.  Through {!external_ty}, and not [ty_of_typ] on
            [t] directly.  A declaration is the third way an external can
            arise -- the other two are [Rule_extern] and a realized module's
            values -- and it used to be the only one that read its own type
            raw: [margs] was dropped and [dx_typars] left empty, so a
            supplied [Mono] type argument was substituted nowhere and the
            type variable it should have become reached the backend still a
            variable.  That is error 368, reported against the declaration
            and blaming a monomorphization pass that had in fact never been
            asked to do anything.

            The three paths now agree, which is the point: whether a symbol
            is external because a rule said so, because its module is
            realized, or because F* only ever saw a [val], the same code
            decides what its signature is. *)
         let typars, ty, cf = external_ty st l margs in
         (* An [assume val] in a module this run is *compiling* has nowhere to
            be external to.  An external is a reference to [M.f] in the target
            language, and for OCaml that names the file Custard is writing:
            [Bug1485.err_exn] emitted into [Bug1485.ml] is a reference to
            itself, which does not compile.  The former ML backend always emitted
            a stub for this case -- [failwith "Not yet implemented: M.f"] --
            and a stub is the honest translation: the program says the
            definition does not exist, so a call to it is a failure, and the
            failure says which name was missing.

            Only for the backends that have no other answer.  A C [assume val]
            *is* a declaration of a symbol defined elsewhere -- that is how an
            extern is written, and [tests/custard]'s C++ template tests rely
            on it -- so C and Rust keep the external. *)
         if not (is_c_backend ()) &&
            Options.custard_entry_modules () |> List.existsb (fun (m:string) ->
              m = Ident.string_of_lid (Ident.lid_of_ids (Ident.ns_of_lid l)))
         then
           let rec spine (t:cty) : ML (list binder & cty & eff) =
             match t with
             | TArrow (a, e, r) ->
               let bs, ret, e' = spine r in
               ({ b_name = "u__unimpl" ^ show (List.length bs); b_ty = a } :: bs),
               ret, (if Nil? bs then e else e')
             | _ -> [], t, E_Pure in
           let bs, ret, e = spine ty in
           DLet { dl_name = nm; dl_typars = typars; dl_binders = bs;
                  dl_ret = ret; dl_eff = (if Nil? bs then E_Impure else e);
                  dl_body = mk (EAbort ("Not yet implemented: " ^
                                             Ident.string_of_lid l))
                                    ret E_Impure;
                  dl_flags = [] }
         else
         (* Section 45.2.  An [assume val] carries C decorations like any
            other declaration, and [@@CMacro] on one is the whole point of
            the attribute: the symbol the target realizes is a macro, so the
            reference must be spelled as one.  Dropping the flags here left
            the reference looking like a call to a function nothing
            defines. *)
         DExternal { dx_name = nm; dx_typars = typars; dx_ty = ty;
                     dx_target = None; dx_header = None;
                     dx_flags = c_decoration_flags (source_attrs se l) @ cf })

  | Sig_inductive_typ {params} ->
    let d = Prof.timed "inductive" (fun () -> extract_inductive st l nm params) in
    if is_erasable st se then with_erased_flag d else d

  | Sig_datacon _ ->
    (* Reached through a constructor application or pattern: what we actually
       want is the type it belongs to, which the layout analysis (M3) will
       need.  For now record it as external so the name exists. *)
    DExternal { dx_name = nm; dx_typars = []; dx_ty = TAny; dx_target = None; dx_header = None; dx_flags = [] }

  | Sig_bundle {ses} ->
    (match ses |> List.tryFind (fun se ->
             match se.sigel with
             | Sig_inductive_typ {lid} -> Ident.lid_equals lid l
             | _ -> false) with
     | Some se -> extract_sigelt st l nm margs n_holes se
     | None -> DType { dt_name = nm; dt_params = []; dt_body = TAbstract; dt_flags = [] })

  | _ ->
    DExternal { dx_name = nm; dx_typars = []; dx_ty = TAny; dx_target = None; dx_header = None; dx_flags = [] }

(* Section 5.1: a type declared [erasable] has no runtime representation at any
   instantiation, which is what makes it safe to erase uniformly (section
   5.0).  The structural closure -- a type all of whose fields are erased is
   itself erased -- is computed later, by the layout analysis. *)
and is_erasable (st:state) (se:sigelt) : ML bool =
  U.has_attribute se.sigattrs PC.erasable_attr

and with_erased_flag (d:decl) : ML decl =
  match d with
  | DType t -> DType { t with dt_flags = Erased :: t.dt_flags }
  | d -> d

(* [eqtype], [Type0] and friends are all abbreviations, so we have to unfold
   before we can tell a type declaration from a value declaration. *)
and is_type_sig (st:state) (t:typ) : ML bool =
  let _, c = U.arrow_formals_comp t in
  let res = sig_head_norm st (Mono.strip (U.comp_result c)) in
  (* [eqtype] is a refinement of [Type0], so peel refinements too.  [prop] is
     [assume val prop : Type0], i.e. opaque, so the normalizer cannot reduce it
     to a [Tm_type]; but a [prop]-valued definition such as [eq2] or [l_and] is
     a type constructor all the same. *)
  let rec is_type (t:typ) : ML bool =
    match (SS.compress t).n with
    | Tm_type _ -> true
    (* Section 87.  [HNF] is documented not to descend into binder types, so
       the sort of a refinement arrives exactly as it was written.  A
       refinement over an *abbreviation* -- [a: u0 { hasEq a }] where
       [u0 = Type0] -- would then be read as a non-type, which is the one way
       a head normal form can give a different answer here.  Normalizing the
       sort restores it, and only on this path: a refinement in the head
       position of a signature is rare, and its sort is a type rather than
       the proposition section 19.14 is about. *)
    | Tm_refine {b} -> is_type (sig_head_norm st b.sort)
    | Tm_fvar fv -> S.fv_eq_lid fv PC.prop_lid
    | _ -> false
  in
  is_type res

(* Section 87.  What [is_type_sig] and [is_prop_sig] ask is a question about a
   *head*: is the result of this signature a [Type], a refinement of one, or
   [prop]?  Nothing below the head is read.

   Reducing the whole term to answer it is the same waste section 19.14
   describes for refinements, one level up and out of [Mono.strip]'s reach.
   [U.comp_result] of a Pulse computation is an application of an *opaque*
   type constructor -- [stt a pre post] -- so the head does not reduce and
   full normalization goes on to reduce the arguments instead: separation
   logic propositions over an entire heap invariant, computed in full and
   then discarded when [is_type] looks at the fvar.

   [Weak; HNF] asks for what is actually needed.  On EverParse's COSE this
   was 99.5% of extraction: a full C leg went from 33 minutes to 37 seconds,
   the Rust leg from 31 to 20, with the emitted output byte-identical in both
   cases.  It also removes the error 365 that a three-line CDDL spec hit at
   the *default* budget, which had been worked around with
   [--custard_norm_budget 10^9] and was never a budget problem. *)
and sig_head_norm (st:state) (t:typ) : ML typ =
  norm_bounded st "a type signature"
               [TcEnv.Weak; TcEnv.HNF;
                TcEnv.AllowUnboundUniverses; TcEnv.EraseUniverses;
                TcEnv.Beta; TcEnv.Iota;
                TcEnv.UnfoldUntil delta_constant]
               t

(* A [prop]-valued type constructor is by definition non-informative, so we can
   tell the layout analysis so directly instead of waiting for the structural
   closure to (fail to) discover it: these are all opaque. *)
and is_prop_sig (st:state) (t:typ) : ML bool =
  let _, c = U.arrow_formals_comp t in
  (* Section 19.14, exactly as in [is_type_sig]: the result is already stripped
     below, so stripping first only moves the same peel to the cheap side of
     the normalization. *)
  let res = sig_head_norm st (Mono.strip (U.comp_result c)) in
  match (Mono.strip res).n with
  | Tm_fvar fv -> S.fv_eq_lid fv PC.prop_lid
  | _ -> false

and extract_type_abbrev (st:state) (nm:name) (lb:letbinding) : ML decl =
  let bs, body, _ = U.abs_formals lb.lbdef in
  (* An abbreviation may be *under-abstracted*: [let mymon = writer (list
     primitive_step)] has kind [Type -> Type] but no binders at all.  The IR
     has no partial application of a type constructor, so the missing
     arguments have to become binders here; left alone, the abbreviation is
     emitted with fewer parameters than its uses supply, and resolving it
     leaves the *definition's* own parameters free.  Section 5.5. *)
  let bs, body =
    let kbs, _ = U.arrow_formals lb.lbtyp in
    let n = List.length kbs - List.length bs in
    if n <= 0 then bs, body
    else
      let extra = List.splitAt (List.length kbs - n) kbs |> snd
                  |> List.map (fun (b:S.binder) ->
                       S.mk_binder (S.new_bv None b.binder_bv.sort)) in
      let args = extra |> List.map (fun (b:S.binder) -> S.as_arg (S.bv_to_name b.binder_bv)) in
      bs @ extra, U.mk_app body args
  in
  DType {
    dt_name   = nm;
    dt_params = bs |> List.collect (fun b ->
                  if Mono.is_type_param (tcenv st) b then [name_of_bv b.binder_bv] else []);
    dt_body   = TAbbrev (ty_of_typ st body);
    dt_flags  = [];
  }

(* Substitute the [Mono] arguments into the definition and re-abstract over the
   [Poly] ones.  Instead of taking the definition apart we apply it to a
   spine made of the concrete [Mono] arguments and fresh names for the [Poly]
   ones, and let the normalizer do the substitution: that copes uniformly with
   definitions that are eta-short, that have more binders than their type
   shows, or that are not syntactically lambdas at all.

   Applying a definition to a spine and re-abstracting is eta-expansion, and
   eta-expansion is only meaning-preserving when reaching the lambda is pure.
   [FStarC.TypeChecker.Cfg.cached_steps] is the counterexample:

     let cached_steps : unit -> ML prim_step_set =
       let memo = mk_ref (empty_prim_steps ()) in
       fun () -> ...

   The [ref] is allocated once, when the module is initialized, and every call
   shares it.  Eta-expanded to [fun x -> (let memo = ... in fun () -> ...) x]
   it is allocated per call and the memo table is always empty.  So the spine
   is cut at the definition's own lambdas unless the definition is a value,
   in which case duplicating it costs nothing. *)
and eta_safe (t:term) : ML bool =
  match (SS.compress (U.unascribe t)).n with
  | Tm_abs _ | Tm_fvar _ | Tm_name _ | Tm_bvar _
  | Tm_constant _ | Tm_uinst _ | Tm_type _ | Tm_arrow _ -> true
  | Tm_meta {tm} -> eta_safe tm
  | _ -> false

and specialize (st:state) (ty:typ) (def:term) (cs:list bclass) (margs:list (int & term))
               (n_holes:int)
  : ML (term & comp & list bclass & binders) =
  (* Section 3.2c.  Each [Mono] argument arrives abstracted over the same
     [n_holes] runtime values, so they are re-opened under *one* shared set of
     fresh binders -- a value that occurred in two arguments has to stay one
     parameter -- and those binders are appended to the specialization's own.
     The call site passes them in the same order. *)
  let hbs, margs =
    match margs with
    | (_, a0) :: _ when n_holes > 0 ->
      let bs0, _, _ = U.abs_formals a0 in
      let hbs = List.splitAt n_holes bs0 |> fst
                |> List.map (fun (b:S.binder) ->
                     S.mk_binder (S.new_bv None b.binder_bv.sort)) in
      let hargs = hbs |> List.map (fun (b:S.binder) -> S.as_arg (S.bv_to_name b.binder_bv)) in
      (* Only the holes are substituted: [Exclude Zeta], because the
         argument may hold a local [let rec], and unfolding one need not
         terminate (a closure [let go = go' bf in ... List.iter (go false)]
         inside [go'] did not). *)
      let inst (t:term) : ML term =
        norm_bounded st "a monomorphized argument"
                     [TcEnv.AllowUnboundUniverses; TcEnv.Beta;
                      TcEnv.Exclude TcEnv.Zeta]
                     (U.mk_app t hargs) in
      hbs, List.map (fun (i, t) -> (i, inst t)) margs
    | _ -> [], margs
  in
  (* Section 74.  [arrow_formals_unfold] and not [U.arrow_formals_comp],
     because [cs] came from {!Mono.classify_def}, which unfolds -- and the
     indices in [margs] are indices into *that* list.  A [Mono] binder hiding
     behind a codomain abbreviation therefore had a classification, and a call
     site duly removed its argument, while the spine walked here stopped at
     the abbreviation and never reached the binder to substitute it.  The
     binder survived into the emitted signature, so the definition took one
     more parameter than every call supplied, and the argument the
     specialization was keyed on was still a variable in its body. *)
  let bs, c, n_folded, folded_c = Mono.arrow_formals_unfold_folded (tcenv st) ty in
  (* The binders above are the *type*'s, and the definition's own lambda is
     beta-reduced away under the spine below.  When an interface supplies the
     type, binder attributes written on the implementation (such as
     [[@@@cherry_borrowed]]) live only on that lambda, so they are merged in
     by position, as in {!attributed_binders}. *)
  let bs =
    let dbs, _, _ = U.abs_formals def in
    let rec merge (bs:binders) (dbs:binders) : ML binders =
      match bs, dbs with
      | b :: bs, d :: dbs ->
        let extra = d.binder_attrs |> List.filter (fun a ->
                      not (b.binder_attrs |> List.existsb (U.term_eq a))) in
        { b with binder_attrs = b.binder_attrs @ extra } :: merge bs dbs
      | _ -> bs in
    merge bs dbs in
  (* How far the spine may run.  A value may be duplicated freely, so it takes
     the whole arrow; anything else only takes the binders its own lambdas
     absorb.  A [Mono] argument past that point has to be substituted all the
     same -- there is no other way to specialize on it -- and the definition's
     prefix is then re-evaluated per call; that has not come up, and rejecting
     it would rule out eta-short definitions that are pure in practice.

     Section 78.  "The whole arrow" is the arrow the *type* spells, not the
     one unfolding exposes.  Unfolding is here to line the spine up with
     [cs] and [margs] and for nothing else: a definition whose codomain
     abbreviates an arrow is emitted, and called, as a function of the
     binders its signature shows, returning a function.  Cutting at the
     unfolded length instead eta-expanded every such definition, which
     changed its arity without changing any call site's.  So the base is the
     length of the *folded* spine, extended only as far as a [Mono] argument
     actually reaches -- which is exactly, and only, the section 74 case. *)
  let cut =
    let base =
      if eta_safe def then List.length (fst (U.arrow_formals_comp ty))
      else
        let dbs, _, _ = U.abs_formals def in
        List.length dbs
    in
    margs |> List.fold_left (fun n (j, _) -> if j + 1 > n then j + 1 else n) base
  in
  (* Section 79.  The three numbers that decide a specialization's arity, and
     the classification the indices are read against.  Arity is interface, so
     when a definition and its call sites disagree about it -- section 74 and
     section 78 were both that disagreement -- this is the line that says
     which of them is wrong, and it is the only way to see it in a tree the
     compiler's author cannot build. *)
  if Options.custard_dump_specializations () then begin
    let folded = List.length (fst (U.arrow_formals_comp ty)) in
    BU.print5 "Custard: arity of %s: folded=%s unfolded=%s cut=%s eta_safe=%s\n"
      (string_of_name !st.cur) (show folded) (show (List.length bs))
      (show cut) (show (eta_safe def));
    BU.print2 "  classes=[%s] mono_args=[%s]\n"
      (Mono.classes_to_string (tcenv st) bs cs)
      (String.concat "; " (List.map (fun (j, _) -> show j) margs))
  end;
  let rec go (i:int) (bs:binders) (cs:list bclass) (subst:list subst_elt)
             (spine:args) (poly:binders) (polycs:list bclass)
    : ML (args & binders & list bclass & comp) =
    match bs with
    | [] -> (List.rev spine, List.rev poly, List.rev polycs, SS.subst_comp subst c)
    | _ :: _ when i >= cut ->
      (* The residual arrow becomes the result type: the declaration is emitted
         as a value of function type and its callers apply it, which is what
         the source said.  Within the folded prefix, it is rebuilt from the
         folded codomain: an abbreviation that unfolds to an arrow -- realized
         [FStar.Dyn.dyn] is [unit -> value_type_bundle] in its model -- has
         to stay the name the target gives a representation of its own. *)
      let res =
        if i <= n_folded then
          let rest, _ = List.splitAt (n_folded - i) bs in
          (match rest with
           | [] -> SS.subst_comp subst folded_c
           | _ -> S.mk_Total (U.arrow (SS.subst_binders subst rest)
                                       (SS.subst_comp subst folded_c)))
        else S.mk_Total (U.arrow (SS.subst_binders subst bs) (SS.subst_comp subst c)) in
      (List.rev spine, List.rev poly, List.rev polycs, res)
    | b :: bs' ->
      let cls, cs' = match cs with
                     | [] -> Poly, []
                     | c :: cs' -> c, cs' in
      let sort = SS.subst subst b.binder_bv.sort in
      let marg = margs |> List.tryFind (fun (j, _) -> j = i) in
      match cls, marg with
      | Mono, Some (_, a) ->
        go (i + 1) bs' cs' (NT (b.binder_bv, a) :: subst)
           ((a, U.aqual_of_binder b) :: spine) poly polycs
      | _ ->
        (* A [Dropped] binder still has to bind, or the body would have a free
           variable; it is deleted from the emitted signature instead. *)
        let bv = { b.binder_bv with sort = sort } in
        let b' = { b with binder_bv = bv } in
        go (i + 1) bs' cs' subst
           ((S.bv_to_name bv, U.aqual_of_binder b) :: spine) (b' :: poly) (cls :: polycs)
  in
  let spine, poly, polycs, c = go 0 bs cs [] [] [] [] in
  (* Section 79.  These are [specialize]'s own numbers and stop at [cut]: a
     definition whose body is a lambda past it keeps those binders too, and
     for a top-level partial application ([cut] = 0) that is all of them.  So
     section 81 prints the count that is actually emitted, from
     {!extract_letbinding}, where the two are joined. *)
  if Options.custard_dump_specializations () then
    BU.print3 "  abstracted %s parameters of which %s dropped, %s in the spine\n"
      (show (List.length poly))
      (show (List.length (List.filter Dropped? polycs)))
      (show (List.length spine));
  (* Before the [Poly] binders: see the call site in {!app_of_fv'}. *)
  let poly = hbs @ poly in
  let polycs = List.map (fun _ -> Poly) hbs @ polycs in
  let applied = match spine with [] -> def | _ -> U.mk_app def spine in
  let benv = TcEnv.push_binders (tcenv st) poly in
  (* Section 30.8.  A match that takes apart a constructor binding a type has
     to fire here or never: after this, the field is a variable, and a variable
     standing for a type is what error 364 reports.  A syntactic projection is
     already handled -- section 30.5 reduces it in {!ty_of_typ} -- and the only
     difference between the two is how the source happens to spell the field,
     so they should not differ in what they support.

     The extra steps are as narrow as the trigger: [Zeta] and delta for the
     scrutinee heads *this body actually matches on*, and nothing else.  That
     is deliberate -- {!custard_norm_steps} excludes [Zeta] for reasons that
     have not stopped being true, and turning it on wholesale would unfold
     every recursive definition in reach.  Here it is on for a handful of
     named builders, and only when the shape that needs it is present.

     It may also fail, so it is allowed to: on a budget overrun the ordinary
     normalization runs instead, and the program gets whatever diagnostic it
     would have got before rather than a fresh error 365 from a reduction that
     was only ever an attempt to do better. *)
  let extra =
    match type_matched_heads benv applied with
    | [] -> None
    | lids ->
      let steps = custard_norm_steps |> List.filter (fun s ->
                    match s with TcEnv.Exclude TcEnv.Zeta -> false | _ -> true) in
      norm_optional_in benv (steps @ [TcEnv.Zeta;
                                      TcEnv.UnfoldUntil S.delta_constant;
                                      TcEnv.UnfoldOnly lids]) applied in
  (* The chain in the error names the definition, so "a body" is enough. *)
  let body =
    match extra with
    | Some b -> b
    | None -> norm_bounded_in st benv "a definition body" custard_norm_steps applied in
  (U.abs poly body None, c, polycs, poly)

and extract_letbinding (st:state) (l:Ident.lident) (nm:name) (lb:letbinding)
                       (is_rec:bool) (margs:list (int & term)) (n_holes:int) : ML decl =
  let cs = binder_classes st l in
  (* Section 45.2.  Where a source-level C decoration is written. *)
  let src_attrs =
    lb.lbattrs @ (match TcEnv.lookup_sigelt (tcenv st) l with
                  | Some se -> se.sigattrs
                  | None -> []) in
  (* Lifted local functions are named after whatever encloses them. *)
  let saved_cur = !st.cur in
  let saved_cur_lid = !st.cur_lid in
  st.cur := nm;
  st.cur_lid := Some l;
  (* Section 36.3.  A plugin's rule is expanded somewhere inside this
     definition and cannot see where, so this is what a lifted kernel is
     named after. *)
  Builtins.set_current_decl (Some nm);
  let def, c, polycs, poly = Prof.timed "specialize"
    (fun () -> specialize st lb.lbtyp lb.lbdef cs margs n_holes) in
  let bs, body, rc = U.abs_formals def in
  bs |> List.iter (fun (b:S.binder) ->
          HashTable.add st.defbinders (show b.binder_bv.index) ());
  (* [abs_formals] opens the binders under fresh names, but [c] still speaks of
     the ones [specialize] abstracted over.  Left unrelated, the two sets of
     names produce a signature whose result type mentions type variables no
     binder introduces -- fatal in the karamel backend. *)
  let rec realign (ps:binders) (bs:binders) : ML (list subst_elt) =
    match ps, bs with
    | p :: ps, b :: bs -> NT (p.binder_bv, S.bv_to_name b.binder_bv) :: realign ps bs
    | _ -> [] in
  let c = SS.subst_comp (realign poly bs) c in
  (* [U.abs] put the specialized binders first, so [polycs] lines up with the
     head of [bs]; any further binders come from the body's own lambdas and are
     not classified. *)
  let nth_class (i:int) : ML bool =
    let rec go (cs:list bclass) (i:int) : ML bool =
      match cs with
      | [] -> false
      | c :: cs -> if i <= 0 then Dropped? c else go cs (i - 1)
    in
    go polycs i in
  (* Binders past [polycs] come from the body's own lambdas, and have to be
     filtered by the predicate the *call sites* use.

     Section 81.  That predicate is the classification, and it was
     [is_erased_binder] here -- which is [classify]'s rule 1 minus its
     unit-shaped half.  The two agree on everything except a unit binder, so
     nothing showed until a definition had one that was not last, and no
     definition does until [cut] is 0: with [cut] positive the binders in
     question are the ones [specialize] abstracted, and those come from
     [polycs].  [cut] is 0 for a top-level *partial application* -- section
     25.3 declines to eta-expand one, because its body is not free to
     re-evaluate -- so every binder is filtered here, the non-final unit one
     was kept, and the definition was emitted with a parameter no caller
     passes.

     So the classification is consulted wherever it reaches.  Its index is
     [i - n_holes]: [polycs] is the [n_holes] abstracted [Mono] values
     followed by the [cut] classified binders, so binder [i] of [bs] is
     binder [i - n_holes] of [cs], and [n_holes] is 0 in all but the
     specializing case.  Past the end of the classification -- a definition
     with more lambdas than its type has arrows, section 19.4 --
     [is_erased_binder] is still the answer, and is the same one
     [Mono.classify]'s own extension gives. *)
  let n_poly = List.length polycs in
  let n_cs = List.length cs in
  let cs_class (i:int) : ML (option bclass) =
    let j = i - n_holes in
    if j >= 0 && j < n_cs then Some (List.nth cs j) else None in
  let flags = bs |> List.mapi (fun i b ->
                nth_class i ||
                (i >= n_poly &&
                 (match cs_class i with
                  | Some c -> Dropped? c
                  | None -> Mono.is_erased_binder (tcenv st) b))) in
  (* [abs_formals] sees through nested lambdas, so a definition written
     [let f x = fun y -> e] has more binders than its type has arrows.  Each
     such extra binder consumes one arrow of the result type -- and its
     effect, which is the one that matters at a call site.  *Every* extra
     binder does, including the ones [flags] drops: a binder that disappears
     from the emitted signature because it is erased still had an arrow in the
     source type, and leaving that arrow in the result type would make the
     declaration claim a larger arity than its body has (section 13.5). *)
  let n_extra = let n = List.length bs - n_poly in if n > 0 then n else 0 in
  (* Erased type binders carry no value but do parameterize the signature; the
     karamel backend resolves [TVar]s against this list, so they have to be
     recorded even though they take no runtime argument. *)
  let typars = bs |> List.collect (fun b ->
                 if Mono.is_type_param (tcenv st) b then [name_of_bv b.binder_bv] else []) in
  (* Reification and the result-type normalization below both compute the
     universe of a type that may be one of these binders -- [Tac 'b] in
     [FStar.Tactics.Util.map] is the smallest example -- so they have to run in
     an environment that binds them.  [bs] is what [abs_formals] opened and
     what [c] was realigned to, so it is the right set. *)
  let benv = Prof.timed "push_binders" (fun () -> TcEnv.push_binders (tcenv st) bs) in
  (* Section 5.2's rule, as in [branch_of_branch]: a binder dropped here is one
     the body may still name.  Its type is erased and its occurrences sit where
     the erasure left [unit] -- [ASN1.Syntax.mk_gen_items]'s [(pf : squash ...)],
     written into the second component of a [dtuple2] whose field [Layout] has
     already erased to [unit] -- so the closure the body is owed is exactly
     [()].  [Simplify] substitutes these away; what matters is that the body
     never reaches a backend with a free name.

     Only a binder the body actually names, as in [Tm_abs]: the rebinding
     costs the body its shape, and a body that stops being a single field
     access stops being inlined at its call sites. *)
  (* Section 135.  The calling convention on a heap-closure backend: one flag
     per F* argument position this definition's parameters consume, which are
     the [Mono] positions [specialize] substituted away and the binders [bs]
     still has (the holes excepted).  A call drops exactly these and passes
     everything past them to the function value the definition returns.

     And {!Mono.keep_thunk}'s first clause, at *this* arity.  [classify] keeps
     the last binder of the unfolded spine when every one is erased, but the
     definition may stop short of that spine -- a body that is not a lambda
     all the way down -- and then deleting every parameter it does have turns
     it into a value evaluated once at initialization, where the source
     evaluated it at every use.  Only when that matters: a pure body evaluated
     once is the same value, and stays one (section 122.11.1 relies on it). *)
  let body_pure =
    (n_extra = 0 && U.is_pure_or_ghost_comp c) ||
    (match rc with
     | Some rc -> U.is_pure_or_ghost_effect rc.residual_effect
     | None -> false) in
  let call_arity, flags =
    if not (heap_closures ()) then None, flags else
    let mono_idx = List.map fst margs in
    let n_src = List.length bs - n_holes + List.length mono_idx in
    let rec walk (i:int) (j:int) : ML (list (bool & option int)) =
      if i >= n_src then []
      else if List.mem i mono_idx then (true, None) :: walk (i + 1) j
      else (List.nth flags j, Some j) :: walk (i + 1) (j + 1) in
    let pos = walk 0 n_holes in
    match List.rev pos with
    | (true, Some j) :: rest when not body_pure && List.for_all fst rest ->
      Some (List.map fst (List.rev rest) @ [false]),
      List.mapi (fun i f -> if i = j then false else f) flags
    | _ -> Some (List.map fst pos), flags in
  let arity_flags = match call_arity with
                    | Some a -> [CallArity a]
                    | None -> [] in
  let dropped_binders = keep_flagged flags bs in
  let bs = drop_flagged flags bs in
  (* Cherry's [[@@@cherry_owned]] and [[@@@cherry_borrowed]] (cherry.md,
     "Calling convention"), by position: later passes only ever add
     parameters after these. *)
  let cherry_mode_flags = cherry_mode_flags bs in
  (* An *erased* binder that survived [drop_flagged] is the one
     {!Mono.keep_thunk} put back so that the definition does not become a
     value.  It carries nothing at runtime and its callers pass [()]
     ({!Mono.unit_binders}), so [unit] is both its honest type and the one that
     needs no coercion -- typing it by its sort would make a type binder [any]
     and put an [Obj.magic] at every call.

     Section 72.2.  [is_erased_binder] rather than [is_type_binder], which is
     what this said until a [ghost fn] parameter found the difference: an
     erased *value* binder put back the same way kept its function type, its
     callers passed the erased [()], and the C compiler --- not Custard ---
     was the first thing to object.

     Issue 4783.  But "its callers pass [()]" has to be asked of the same
     type the callers ask it of, which is the *declared* one
     ({!call_unit_flags}), not the specialized sort in hand here.  A
     [fallback: nat -> a] specialized at [a := unit] is erased as a
     [nat -> unit], yet every call site -- the recursive one in the body
     included -- passes the closure.  Typing the parameter [unit] then hid a
     counted value behind a unit type, and Cherry emitted [cherry_inc] of
     the [()] that the C printer put in its place.  So where the declared
     type classifies the binder, its unit flag decides.  Binder [i] of [bs]
     past the holes is the [(i - n_holes)]th declared position that
     [specialize] did not substitute away. *)
  let ub = binder_flags st "u:" l Mono.unit_binders in
  let n_ub = List.length ub in
  let mono_idx = List.map fst margs in
  let rec declared_idx (k:int) (j:int) : ML int =
    if List.mem j mono_idx then declared_idx k (j + 1)
    else if k = 0 then j
    else declared_idx (k - 1) (j + 1) in
  let kept_idx =
    List.zip (List.mapi (fun i _ -> i) flags) flags
    |> List.collect (fun (i, dropped) -> if dropped then [] else [i]) in
  let binders = List.map2 (fun (b:S.binder) (i:int) ->
    let j = if i < n_holes then -1 else declared_idx (i - n_holes) 0 in
    let erased =
      if j >= 0 && j < n_ub
      then List.nth ub j
      else Mono.is_erased_binder (tcenv st) b in
    { b_name = name_of_bv b.binder_bv;
      b_ty = if erased then TUnit else ty_of_typ st b.binder_bv.sort }) bs kept_idx in
  (* Section 81.  The arity a caller has to meet, which is the one the
     diagnostics count and is not [specialize]'s "abstracted" number whenever
     the body's own lambdas outlive [cut]. *)
  if Options.custard_dump_specializations () then
    BU.print2 "  emitted %s parameters (%s lambdas past the classification)\n"
      (show (List.length binders))
      (show (let n = List.length bs - n_cs + n_holes in if n > 0 then n else 0));
  (* The effect is the one of the *codomain*: [lbeff] is the effect of
     evaluating the lambda, which is always Tot.

     [head_ty] at *every* step, not only on the way in.  One arrow can hide
     behind an abbreviation whose codomain is another abbreviation, and then a
     peel that unfolds once consumes the first arrow, lands on the second name,
     and stops with binders still to account for -- leaving exactly the
     over-stated result type this whole comment block is about.
     [CDDL.Spec.EqTest.eq_test] is the case: it unfolds to [restricted_t t (fun
     x1 -> eq_test_for x1)], one arrow whose codomain is [eq_test_for], which
     unfolds to a second arrow.  Peeling two binders left one of them standing,
     and the definition was emitted with two parameters and a return type of
     [bool -> bool] over a body of type [bool] (section 26). *)
  let rec peel (n:int) (e:eff) (t:cty) : ML (eff & cty) =
    if n <= 0 then (e, t)
    else match head_ty st t 10 with
         | TArrow (_, e', r) -> peel (n - 1) e' r
         (* Not an arrow even unfolded, so [n] is over-stated by the caller
            and the type is returned as it was written rather than as it
            unfolds -- the abbreviation is the better name for it. *)
         | _ -> (e, t) in
  (* The arrows the extra binders consume can be hidden behind an
     abbreviation: [let st a = ctxt -> ML (a & ctxt)] makes [let get : st ctxt
     = fun s -> (s, s)] a one-binder definition whose declared type is an
     application, not an arrow.  So the peeling runs on the *term*, unfolding
     at each step, rather than on the [cty]: [ty_of_typ] emits an abbreviation
     by name, and a name is not a [TArrow], so a [cty]-level peel stops at the
     first one and leaves the arrows it should have consumed standing in the
     result type while their binders are also emitted -- a definition that
     claims a bigger arity than it has.  One unfolding is not enough either,
     because the abbreviation an unfolding exposes can be another one: Pulse's
     [cont_elab] unfolds to [frame:_ -> continuation_elaborator ...], and that
     is two further arrows behind a second name. *)
  let rec peel_typ (n:int) (e:eff) (t:typ) : ML (eff & cty) =
    if n <= 0 then (e, ty_of_typ st t)
    else
      let t = norm_bounded_in st benv "a result type"
                [TcEnv.AllowUnboundUniverses; TcEnv.Beta; TcEnv.Weak; TcEnv.HNF;
                 TcEnv.UnfoldUntil S.delta_constant]
                t in
      (* Section 19.7, exactly as in [Mono.arrow_formals_unfold]: what comes
         back is an arrow inside the ascription the elaborator wrote.  The
         stripped term is what the rest of this branch works on, and not
         merely what the tag is read off: [arrow_formals_comp] of an
         ascription yields *no* binders, so peeling zero of [n] and recursing
         on the same term is a loop that never ends. *)
      let t = Mono.strip t in
      match t.n with
      | Tm_arrow _ ->
        (* [arrow_formals_comp] flattens the *total* arrows only, so [c'] is
           either the group's own effectful comp or the first non-arrow. *)
        let bs, c' = U.arrow_formals_comp t in
        let k = List.length bs in
        if k > n
        then (E_Pure, ty_of_typ st (U.arrow (List.splitAt n bs |> snd) c'))
        (* Section 7.5, exactly as below: the binders run out on a reifiable
           comp, so what is left is the representation and the definition is
           pure. *)
        (* Section 125.10, and before the reification below: an erasable
           effect is usually defined with a [repr], so it is reifiable too,
           and reifying it produces the representation of a value that does
           not exist.  [MGhost int] reifies to [int repr], which is [int]. *)
        else if k = n && Effects.is_erasable (tcenv st) c'
        then (E_Ghost, TUnit)
        else if k = n && Effects.is_reifiable (tcenv st) (U.comp_effect_name c')
        then (E_Pure, ty_of_typ st (Effects.reify_comp (env_for_comp benv c') c'))
        else peel_typ (n - k) (eff_of_comp st c') (Effects.result_typ (tcenv st) c')
      (* Not an arrow that the term level can see, so what is left is handed
         to the [cty]-level peel -- through {!head_ty}, because the arrows may
         still be behind an abbreviation *there*.  [FStar.Set.set a =
         restricted_t a (fun _ -> bool)] is the case: [restricted_t]'s second
         parameter is a value-indexed arity (section 18.2), so the application
         is a perfectly ordinary [TApp] of a two-parameter abbreviation whose
         body is an arrow -- and a [TApp] is not a [TArrow]. *)
      | _ -> peel n e (head_ty st (ty_of_typ st t) 10) in
  let res_typ = Effects.result_typ (tcenv st) c in
  (* Section 7.5: a reifiable result type is replaced by its representation,
     and the definition itself becomes pure -- what it now returns is the
     closure the representation describes. *)
  let eff, ret =
    (* Section 125.10, before the reification for the same reason as in
       [peel_typ]: an erasable effect has a [repr] to reify through, and the
       representation describes a value the program does not hold. *)
    if Effects.is_erasable (tcenv st) c then (E_Ghost, TUnit)
    else if Effects.is_reifiable (tcenv st) (U.comp_effect_name c)
    then peel n_extra E_Pure
              (ty_of_typ st (Effects.reify_comp (env_for_comp benv c) c))
    else peel_typ n_extra (eff_of_comp st c) res_typ in
  (* The body is reified against the residual effect of the lambdas
     [abs_formals] just opened, which is what actually describes it; [c] only
     agrees with it when there were no extra binders. *)
  let body =
    Prof.timed "reify" (fun () ->
    match rc with
    | Some rc -> reify_in benv body rc.residual_effect
    | None -> reify_in benv body (U.comp_effect_name c)) in
  (* Register the signature before extracting the body, so that a
     self-recursive call inside it finds an exact effect and an exact type
     instead of {!callee_eff}'s and {!callee_sig}'s conservative fallbacks.
     The body is a placeholder: nothing reads it, because [request] overwrites
     the whole declaration below, and this key is not joined to [st.order]. *)
  let () =
    match !st.chain with
    | key :: _ ->
      HashTable.add st.emitted key (DLet {
        dl_name    = nm;
        dl_typars  = typars;
        dl_binders = binders;
        dl_ret     = ret;
        dl_eff     = eff;
        dl_body    = mk (EAbort "Custard: provisional body") ret eff;
        dl_flags   = arity_flags;
      })
    | [] -> () in
  let dl_body =
    let body = expr_of_term st body in
    List.fold_right (fun (b:S.binder) acc ->
      { acc with e = ELet (name_of_bv b.binder_bv, TUnit, unit_expr, acc) })
      (dropped_binders |> List.filter (fun b ->
         occurs (name_of_bv b.binder_bv) body)) body in
  st.cur := saved_cur;
  st.cur_lid := saved_cur_lid;
  Builtins.set_current_decl (Some saved_cur);
  DLet {
    dl_name    = nm;
    dl_typars  = typars;
    dl_binders = binders;
    dl_ret     = ret;
    dl_eff     = eff;
    dl_body    = dl_body;
    (* Provisional: [Simplify.scc] recomputes this from the final call graph,
       which is the only place the answer is knowable -- specialization and
       inlining change it in both directions.  Setting it here at all is just
       so that a self-recursive body is well-formed before then.

       Section 45.2.  The C decorations come from the source.  Both the
       sigelt's attributes and the letbinding's, because a [let] in a
       [let rec] group carries its own: which of the two a reader wrote it on
       is not a distinction the decoration cares about, and it is the one the
       ML extractor makes too.

       Every specialization of a decorated definition gets the decoration,
       which is right for [__global__] -- each specialization is its own
       kernel -- and is the only answer available anyway, since the attribute
       is on the source and the source is what was specialized. *)
    dl_flags   = (if is_rec then [Rec [nm]] else []) @ c_decoration_flags src_attrs
                 @ arity_flags @ cherry_mode_flags;
  }

(* A field whose contents belong in the constructor rather than behind a
   pointer to them (section 5.6).  A tuple is inlined without asking: [| Bar of
   a & b] is how F* source spells a two-argument constructor, and the pair it
   builds is never what the author meant to pay for (issue #4382).  Anything
   else has to say so with [@@@custard_inline_field] on the binder.

   [@@custard_boxed_fields] on the *type* withdraws the uninvited half: a type
   whose representation is an ABI -- marshalled to a file another program
   reads back -- has to be laid out the way the ML extraction lays it out,
   tuple field and all (section 5.7).  An explicit
   request on a field still fires, since that one is the source's.

   The marker rides on the field's *type* so that it survives the passes that
   rewrite field lists without any of them having to know about it;
   [Simplify.inline_fields] strips every one. *)
and is_tuple_name (n:name) : bool =
  n.ns = ["FStar"; "Pervasives"; "Native"] && FStarC.Util.starts_with n.id "tuple"

and field_ty (st:state) (boxed:bool) (b:S.binder) : ML cty =
  let t = ty_of_typ st b.binder_bv.sort in
  let asked = U.has_attribute b.binder_attrs PC.custard_inline_field_attr in
  match t with
  | TApp (n, _) when asked || (is_tuple_name n && not boxed) -> TInline t
  | _ -> t

and extract_inductive (st:state) (l:Ident.lident) (nm:name) (params:binders) : ML decl =
  (* [Sig_inductive_typ] stores its parameters closed, so a parameter whose
     sort mentions an earlier one -- a typeclass dictionary [{| monoid m |}]
     standing after its [m:Type] is the usual case -- still holds a de Bruijn
     index.  Anything that inspects a sort, [is_type_binder] first among them,
     has to see a name there instead. *)
  let params = SS.open_binders params in
  let _, ctors = TcEnv.datacons_of_typ (tcenv st) l in
  let n_params = List.length params in
  let se = TcEnv.lookup_sigelt (tcenv st) l in
  (* Section 5.7.  The type, not the field, says that its layout is an ABI. *)
  let boxed =
    match se with
    | Some se -> U.has_attribute se.sigattrs PC.custard_boxed_fields_attr
    | None -> false in
  let is_class =
    match se with
    | Some se -> U.has_attribute se.sigattrs PC.tcclass_lid
    | None -> false in
  (* Cherry: a counted heap cell; the newtype collapse would undo that. *)
  let cherry_boxed =
    match se with
    | Some se -> U.has_attribute se.sigattrs PC.cherry_boxed_attr
    | None -> false in
  (* Only the *type* parameters become parameters of the target type; a value
     index has no counterpart in the target's type language. *)
  let ty_params = params |> List.collect (fun b ->
                    if keeps_param st l b then [name_of_bv b.binder_bv] else []) in
  let ctor (c:Ident.lident) : ML (name & list (string & cty)) =
    let _, ty = TcEnv.lookup_datacon (tcenv st) c in
    let bs, _ = U.arrow_formals_comp ty in
    (* Drop the inductive's own parameters, which are re-bound by every
       constructor's type under fresh names; the fields' types mention those
       fresh names, so rename them back to the ones the type declaration
       binds. *)
    let bs = if List.length bs >= n_params
             then let pre, bs = List.splitAt n_params bs in
                  let subst = List.map2 (fun (pb:S.binder) (b:S.binder) ->
                                NT (pb.binder_bv, S.bv_to_name b.binder_bv)) pre params in
                  SS.subst_binders subst bs
             else bs in
    (* Section 30.4.  [@@@monomorphize] classifies the binders of a *function*
       (section 3.2); a constructor field never reaches [Mono.classify], so
       the attribute on one is read by nothing at all.  It is worth saying so,
       because the advice attached to error 364 sends a reader here: told to
       mark the offending name, and finding that name is a [Type0] field, the
       obvious thing to try is to write it on the field -- and silence is
       indistinguishable from having fixed it. *)
    bs |> List.iter (fun (b:S.binder) ->
      (* A field of a class is the exception: [mk_class] copies the field's
         attributes onto the method it generates, which is a declaration. *)
      let b = if is_class then { b with binder_attrs = b.binder_attrs |> List.filter
                                   (fun a -> not (has_attr PC.custard_inline_attr [a])) }
              else b in
      check_binder_attrs "the field" (Ident.string_of_lid c) b;
      if U.has_attribute b.binder_attrs PC.monomorphize_attr
      then E.log_issue0 E.Warning_CustardIneffectiveAttribute [
        text ("[@@monomorphize] on the field " ^
              Ident.string_of_id b.binder_bv.ppname ^ " of " ^
              Ident.string_of_lid c ^ " has no effect.");
        text "The attribute selects which *arguments of a function* are known \
              at specialization time (section 3.2).  A constructor field is \
              not an argument of anything, so there is no call site at which \
              a value for it could be known, and nothing reads the attribute.";
        text "A field of kind Type0 whose siblings' types mention it makes the \
              type an existential package rather than an instance of a \
              parameterized type, which section 30.3 records as unsupported. \
              There is no annotation that changes that." ]);
    (* The remaining binders are the constructor's fields; those without
       runtime content are deleted here, matching what [app_of_fv] does to a
       constructor application. *)
    let bs = drop_flagged (bs |> List.map (Mono.is_erased_binder (tcenv st))) bs in
    (name_of_lid c,
     bs |> List.map (fun b ->
       (name_of_bv b.binder_bv, field_ty st boxed b)))
  in
  (* Section 5.5: whether the source said [{ a; b }] or [| C : ... -> t] does
     not decide the target representation -- the layout does -- but it is the
     one thing a *realization* mirrors, so it has to be recorded. *)
  let is_record =
    match se with
    | Some se -> se.sigquals |> List.existsb (fun q -> RecordType? q)
    | None -> false in
  (* Section 33.4.  Recorded, not acted on: the type is rejected anyway, by
     whichever of its fields lost its representation.  The flag is what lets
     the rejection name the reason rather than guess at one. *)
  let existential =
    match Mono.existential_of_lid (tcenv st) l with
    | Some (c, f) -> [Existential (Ident.string_of_lid c,
                                   Ident.string_of_id (Ident.ident_of_lid f))]
    | None -> [] in
  DType {
    dt_name   = nm;
    dt_params = ty_params;
    dt_body   = TVariant (ctors |> List.map ctor);
    dt_flags  = (if is_record then [SourceRecord] else []) @
                (if cherry_boxed then [CherryBoxed; NoNewtype] else []) @ existential;
  }

(* -------------------------------------------------------------------- *)
(* Driving                                                              *)
(* -------------------------------------------------------------------- *)

let dump_specializations (st:state) : ML unit =
  BU.print_string "Custard specializations:\n";
  HashTable.iter st.counts (fun l n ->
    if n > 1 then BU.print2 "  %s -> %s\n" l (show n));
  BU.print1 "  (total: %s)\n" (show (HashTable.fold st.counts (fun _ n acc -> acc + n) 0))

(* {!Mono} runs below the extractor and so cannot read the chain out of a
   [state]; it holds a callback instead, and this is where it is filled in.
   A budget exhausted in a *type-level* normalization -- an arity spine, a
   binder's kind -- otherwise named no definition at all. *)
let install_chain_reporter (st:state) : ML unit =
  Mono.chain_reporter := (fun () -> request_chain st)

(* Whether a top-level definition has anything to extract, judged from its
   declared type alone: a ghost computation has no runtime meaning, and
   neither has one whose result is [prop], [slprop], [squash] or any other
   type the extraction must erase.

   The result test asks only about *pure* computations, and the qualification
   is the whole point of the test rather than a caveat on it.  An uninformative
   result says a pure computation carries nothing back, and a pure computation
   that carries nothing back does nothing at all.  An effectful one does: every
   tactic is [... -> Tac unit], [unit] is uninformative, and without this a
   [--custard_entry_module] over a tactic module quietly rooted nothing.  That
   is how [tests/semiring]'s [canon_semiring_aux] went missing, and how
   EverParse's [Ast.check_reserved_identifier : ident -> ML unit] -- called
   only from hand-written OCaml, so rooted only by its module -- went missing
   from a module that [--custard_entry_module] names. *)
let erased_definition (st:state) (ty:typ) : ML bool =
  let _, c = U.arrow_formals_comp ty in
  U.is_ghost_effect (U.comp_effect_name c) ||
  (U.is_pure_or_ghost_comp c &&
   TcUtil.must_erase_for_extraction (tcenv st) (U.comp_result c))

(* Section 72.1.  Whether a definition is one that cannot be a root at all.

   Specialization is driven by call sites: a type binder is instantiated by
   what a caller passes.  A root has no caller.  So a definition with a type
   binder, rooted on its own, reaches the backend still polymorphic and is
   refused with error 368 --- a refusal that is correct and that nothing the
   user can set will avoid, because the definition was never the thing they
   meant to compile.  A [Mono] binder is the same story one step along, and
   error 364 has been saying so since section 19; only the type-variable form
   was left claiming a Custard bug.

   [--custard_entry_module] is a bulk request --- "whatever of this module is
   code" --- and a polymorphic helper is not code until it is instantiated,
   exactly as a specification is not code at all.  So it is skipped here, on
   the same footing and for the same reason [erased_definition] skips a
   specification, and quietly for the same reason: a module that has some is
   the normal case, not a mistake worth a diagnostic on every module.

   [--custard_entry] names one definition and is still taken at its word.
   What changed there is only the message: section 72.1.

   None of this applies to the OCaml backend.  Error 368 is the *direct*
   backend refusing a polymorphic declaration because C and Rust have nowhere
   to put the type variable; OCaml has, and the Custard IR is polymorphic all
   the way to it.  A module compiled as a library for hand-written OCaml is
   the case that cares: [--custard_entry_module] roots the whole module
   precisely so that hand-written code can refer to what the module defines,
   and a polymorphic helper is as referable as any other.

   A [Mono] binder is a different matter, and on every backend: it is
   substituted away, one copy per argument a caller supplies, and a root has
   no caller to supply one.  [TmplMono.g_gemm]'s [tm] is written into a C++
   template-id ([@@@monomorphize]), so only [dispatch]'s call can emit it; rooted on its
   own it would reach error 390 with [tm] still a runtime parameter.  It used
   to escape only because its result is [unit] and [erased_definition] took it
   for a specification.  Types keep the treatment they had: their binders are
   type parameters, which the test above already covers. *)
let unrootable_definition (st:state) (l:Ident.lident) (ty:typ) : ML bool =
  (is_c_backend () &&
   Mono.type_binders (tcenv st) ty |> List.existsb (fun b -> b)) ||
  (not (is_type_sig st ty) &&
   binder_classes st l |> List.existsb (function Mono -> true | _ -> false))

(* Section 19.11.  The same question asked of an explicit root, before it is
   requested rather than after.

   [--custard_entry_module] skips a specification quietly, because "whatever
   of this module is code" does not include one.  A root named one at a time
   used to be taken at its word, and taking a separation-logic predicate at
   its word means extracting it: [rep : tree -> sizet -> slprop] becomes a
   function whose argument is a recursive datatype, and the direct backend
   rejects that with error 368 -- a true statement about [tree] and a
   thoroughly misleading answer to what was asked, since nothing in the
   program holds a [tree] at runtime and the whole-module path compiles the
   same file.

   So the answer is given here, where the question was asked.  Not silently:
   a name the user typed that turns out to have no runtime content is worth
   saying out loud, which is the same reasoning that makes a misspelled
   [--custard_entry] an error rather than an empty output.

   The predicate is [erased_definition] with types exempted.  [non_info_norm]
   answers yes for [unit], which is right about the value and wrong about the
   definition: [main : unit -> ML unit] returns nothing and is the whole
   program.  A definition is contentless only when its result is
   non-informative *and* computing it does nothing -- a total or ghost
   computation.  An effectful one is called for what it does.

   A *type* is exempt for the same reason it is a legitimate root at all: its
   result is [Type], which is as non-informative as a result gets, and yet a
   type abbreviation named by [--custard_entry] is exactly what a
   hand-written realization needs emitted (see [tests/custard/TypeEntry.fst]). *)
let root_is_erased (st:state) (l:Ident.lident) : ML bool =
  (* Section 140.  A static assertion is a lemma, and is code all the same. *)
  if is_static_assert_lid st l then false else
  let contentless (ty:typ) : ML bool =
    not (is_type_sig st ty) && erased_definition st ty in
  match lookup_lid_typ st l with
  | Some ((_, ty), _) when contentless ty ->
    E.log_issue0 E.Error_CustardEntryNotFound [
      text ("Custard entry point " ^ Ident.string_of_lid l ^
            " is a specification, not code.");
      text "Its result type is erased -- ghost, prop, slprop or squash -- so \
            there is nothing to extract from it.";
      text "Name the function that uses it instead, or use \
            --custard_entry_module, which skips specifications."
    ];
    true
  | _ -> false

(* Section 126.3.  [@@noextract_to "krml"] is the backend-specific half of
   [noextract], and the string it carries is a codegen name.  Custard's own
   names are its [--codegen] values; "krml" is accepted for every
   backend that produces C or Rust, because that is what the attribute has
   always meant in the wild -- FStar.UInt128, FStar.SizeT and FStar.Endianness
   use it to say "this one has a hand-written C implementation", and Custard's
   C backend reaches the same definitions by the same route.  "Custard" names
   every Custard backend at once.

   Unlike the ML extraction, Custard does not treat the krml case specially:
   there is no second pipeline downstream to drop the body later, so the
   definition is simply not a root here. *)
let noextract_to_this_backend (se:S.sigelt) : ML bool =
  let b = Options.codegen_name () in
  let names = "Custard" :: b ::
              (if b = "KrmlC" || b = "KrmlRust" || b = "C" || b = "Cherry"
               then ["krml"; "Krml"] else []) in
  se.sigattrs |> List.existsb (fun attr ->
    let hd, args = U.head_and_args_full attr in
    match (SS.compress hd).n, args with
    | Tm_fvar fv, [(a, _)] when S.fv_eq_lid fv PC.noextract_to_attr ->
      (match EMB.try_unembed a EMB.id_norm_cb with
       | Some (s:string) -> List.contains s names
       | None -> false)
    | _ -> false)

(* Section 131.  A module with an interface has a public surface, and it is
   the interface:
   [FStarC.TypeChecker.Tc.mark_karamel_private] tags every definition the
   interface does not declare with the internal [KrmlPrivate] attribute, which
   is what made the legacy backends emit such a definition as C [static].

   [--custard_entry_module] means "compile this module as a library"
   (section 4.4), and a library's surface is its interface.  Rooting a definition the
   interface hides is not what [--extract_module] did: EverParse's quackyducky
   suite has 77 generated modules whose [.fst]-only [t17_gf]/[t18_fg] convert
   between specification-level types, are used only in ghost position, and
   were dropped by karamel as unreachable privates.  Rooted, they are kept,
   and karamel then reports the specification datatype behind them as a
   garbage-collected type that is not Low*.

   A module without an interface has no such surface, and the question is
   asked of the *module*, not of the attribute: [Tc.mark_karamel_private]
   indeed tags nothing there, but it is not the only thing that writes the
   attribute.  [FStar.Tactics.PrettifyType] stamps [KrmlPrivate] on every
   [left]/[right]/round-trip definition it generates, unconditionally and
   whether or not the module has an interface, so reading the attribute alone
   would un-root section 73's generated conversions in a module that never
   hid anything -- which is what [tests/custard/PrettyUnit] sees.  The
   attribute means "not exported from the generated C"; only where an
   interface exists does that coincide with "not part of the library's
   surface".

   [--ext no_krml_private] turns the tagging off for a build whose generated C
   is meant to be consumed by other C code; there it means the same thing
   here, and the whole module is the surface again. *)
let is_krml_private (st:state) (m:Ident.lident) (se:S.sigelt) : ML bool =
  Dep.module_has_interface st.deps (Options.codegen_target ()) m &&
  se.sigattrs |> List.existsb (fun attr ->
    match (SS.compress attr).n with
    | Tm_constant (Const_string ("KrmlPrivate", _)) -> true
    | _ -> false)

let run (st:state) (roots:list Ident.lident) (bulk:list Ident.lident)
         (main:option Ident.lident)
         (per_module : S.modul -> ML unit) : ML program =
  (* Section 13.9.  An entry-point file serves every backend that builds the
     program: src/custard/entrypoints.txt names the callees of the compiler's
     hand-written OCaml, some of them polymorphic, and the Cherry build of the
     compiler reads it as well.  Such a definition is code for OCaml and not
     for C, where each consumer specializes it for itself; so, as for
     [--custard_entry_module], it is skipped quietly.  A name given with
     [--custard_entry] is still taken at its word. *)
  let roots =
    roots @ (bulk |> List.filter (fun (l:Ident.lident) ->
      Cons? (Loader.candidate_files st.deps (Ident.string_of_lid l)) ||
      (match lookup_lid_typ st l with
       | Some ((_, ty), _) -> not (unrootable_definition st l ty)
       | None -> true))) in
  let mark' (quiet:bool) (f:flag) (l:Ident.lident) : ML unit =
    let key = string_of_key { sk_lid = l; sk_args = []; sk_subst = []; sk_holes = 0 } in
    let _ = request st { sk_lid = l; sk_args = []; sk_subst = []; sk_holes = 0 } in
    (* Mark the root so backends know which symbols must survive.  A type is
       as good a root as a function: a hand-written realization that mentions,
       say, [FStarC_Range.t] needs the abbreviation emitted even though the
       extracted code unfolds it and never refers to it (section 8.2). *)
    match HashTable.try_find st.emitted key with
    | Some (DLet d) ->
      HashTable.add st.emitted key (DLet { d with dl_flags = f :: d.dl_flags })
    | Some (DType d) ->
      HashTable.add st.emitted key (DType { d with dt_flags = f :: d.dt_flags })
    | Some (DExternal d) ->
      HashTable.add st.emitted key (DExternal { d with dx_flags = f :: d.dx_flags })
    | Some _ -> ()
    | None when quiet -> ()
    | None ->
      (* Nothing was emitted for this root.  The driver's own check cannot see
         entry points in modules it has not loaded, so this is where a
         misspelled [--custard_entry] is caught. *)
      E.log_issue0 E.Error_CustardEntryNotFound [
        text ("Custard entry point " ^ Ident.string_of_lid l ^
              " did not produce a declaration.");
        text "It may be misspelled, or erased, or not defined in the module named."
      ] in
  let mark = mark' false in
  (* An entry point may name a *module* rather than a declaration.  That is the
     only way to reach a module that exists purely for its side effects -- 
     [FStarC.Hooks] defines nothing anyone calls and does nothing but install
     callbacks -- which the demand-driven loop would otherwise never load, and
     whose absence turns into a run-time failure ("callback not yet set")
     rather than a compile-time one. *)
  (* Before any of them is marked: a root is reached like anything else, and a
     projector or discriminator that some *other* root gets to first would be
     extracted, marked [Inline] and cached before its own turn came. *)
  roots |> List.iter (fun (l:Ident.lident) ->
    HashTable.add st.roots (Ident.string_of_lid l) true);
  (* Section 64.  A plugin's roots belong in this set too.  They were marked
     alongside [--custard_entry]'s below and described as being treated
     "exactly as [--custard_entry]'s are", but they were missing from the one
     place that records *which* names are roots -- so the two things that ask
     the question, inlining and now [external_ty], answered it wrongly for
     precisely the names a plugin cares about. *)
  Builtins.registered_roots () |> List.iter (fun (l:Ident.lident) ->
    HashTable.add st.roots (Ident.string_of_lid l) true);
  let modroots, roots =
    roots |> List.partition (fun (l:Ident.lident) ->
               Cons? (Loader.candidate_files st.deps (Ident.string_of_lid l))) in
  Prof.timed "run.modroots" (fun () ->
    modroots |> List.iter (fun (l:Ident.lident) ->
      st.env := Loader.ensure_loaded st.deps (tcenv st) (Ident.string_of_lid l)));
  (* [--custard_entry_module M] roots every top-level definition of [M], which
     is what [--extract_module] means for the other backends: the module is
     compiled as a *library*, not as the program reachable from one name.

     Quietly, unlike [--custard_entry].  Naming a definition that extracts to
     nothing is a mistake worth reporting; naming a *module* is not, because a
     module normally holds specifications and proofs alongside the code, and
     the request is "whatever of this is code", not "all of this is code".

     Section 70.1.  Types included, and a *type abbreviation* is the reason.
     "Only values" was the rule until EverParse's §65.4 measured what it
     costs: [CBOR.Pulse.API.Det.Type] is nothing but [let cbor_det_t =
     Raw.cbor_raw] and four more like it, karamel emits a [typedef] for each,
     and Custard emitted none -- so the published C type surface of the
     library became the monomorphized internal names underneath it, up to and
     including [CBOR_Pulse_Raw_Iterator_cbor_raw_iterator__cbor_map_entry].
     EverParse's own shipped [example/main.c] does not compile against that
     header, and does against a five-line [typedef] shim.

     An abbreviation is *not* rooted by the definitions that use it, which is
     the whole difficulty: Custard unfolds it, so nothing in the extracted
     code refers to the name and it is dead by construction.  Only being a
     root keeps it, which is exactly what [--custard_entry] on a type already
     did ([tests/custard/TypeEntry.fst], §8.2); this extends the same answer
     to the module form, where a library's interface is actually named.

     Rooted quietly and by the same test as everything else here: an
     abbreviation of an erased type carries [Erased] from
     [extract_type_abbrev] and is not printed, so a module's proof-level type
     definitions do not become header noise.  An inductive or a record is
     still rooted by its uses -- it has a definition of its own and cannot be
     unfolded away.  A projector or a discriminator is derived rather than
     written, and comes along with its type. *)
  Prof.timed "run.entry_modules" (fun () ->
    Options.custard_entry_modules () |> List.iter (fun (m:string) ->
      st.env := Loader.ensure_loaded st.deps (tcenv st) m;
      match TcEnv.modules (tcenv st)
            |> List.tryFind (fun (md:S.modul) -> Ident.string_of_lid md.name = m) with
      | None ->
        E.log_issue0 E.Error_CustardEntryNotFound [
          text ("Custard entry module " ^ m ^ " was not loaded.");
          text "It may be misspelled, or not among the input files."
        ]
      | Some md ->
        md.declarations |> List.iter (fun (se:S.sigelt) ->
          match se.sigel with
          (* Section 140.  A [[@@custard_c_static_assert]] lemma is part of
             what the module provides: the check on the C build that its
             proofs rely on.  Rooted although it is a specification, which is
             the one thing the rules below exist to skip. *)
          | Sig_let {lbs=(_, lbs)}
            when not (noextract_to_this_backend se) &&
                 lbs |> List.existsb (fun (lb:letbinding) ->
                   match lb.lbname with
                   | Inr fv -> Some? (static_assert_type st (S.lid_of_fv fv) se)
                   | Inl _ -> false) ->
            lbs |> List.iter (fun (lb:letbinding) ->
              match lb.lbname with
              | Inr fv -> mark' true Root (S.lid_of_fv fv)
              | Inl _ -> ())
          | Sig_declare_typ {lid}
            when not (noextract_to_this_backend se) &&
                 Some? (static_assert_type st lid se) ->
            mark' true Root lid
          | Sig_let {lbs=(_, lbs)}
            when not (se.sigquals |> List.existsb (function
                        | NoExtract | Projector _ | Discriminator _ -> true
                        | _ -> false)) &&
                 not (noextract_to_this_backend se) &&
                 not (is_krml_private st md.name se) ->
            lbs |> List.iter (fun lb ->
              match lb.lbname with
              (* A specification is a definition too.  [Null.live r : slprop]
                 and [Null.null_or_live] are proof-level, and rooting them
                 puts a function returning [unit] and doing nothing into the
                 output.  Nothing calls them, so only being a root keeps them
                 alive; asking whether the result has a runtime meaning is
                 what tells them apart from a genuine [unit] function. *)
              | Inr fv when (not (erased_definition st lb.lbtyp) ||
                             is_type_sig st lb.lbtyp) &&
                            not (unrootable_definition st (S.lid_of_fv fv) lb.lbtyp) ->
                mark' true Root (S.lid_of_fv fv)
              | _ -> ())
          (* An [assume val] is part of what the module provides, and a module
             that is nothing but [assume val]s -- a compile-time flag module,
             a set of target primitives -- is precisely a library whose
             interface is its externals.  Rooted nothing, it compiled to an
             empty unit, and a consumer that reads both that unit and one
             where the same declarations survived as imports gets whichever
             of the two its linker happened to keep.

             Values only.  An abstract type's declaration is its [val], so
             rooting those would put every opaque type of an entry module
             into the output whether or not anything mentions it; a type that
             is used is rooted by its use, and one that is realized in the
             target says so with [@@custard_extern].

             C-emitting backends only.  There an external is the ordinary way
             to name something the target provides, and the declaration is
             all the target needs from us.  The OCaml backend has no such
             story: an unrealized external is a [failwith] that runs when the
             module is initialized, so emitting one nobody calls turns a
             working plugin into one that aborts on load. *)
          | Sig_declare_typ {lid; t}
            when is_c_backend () &&
                 not (se.sigquals |> List.existsb (function
                        | NoExtract | Projector _ | Discriminator _ -> true
                        | _ -> false)) &&
                 not (noextract_to_this_backend se) &&
                 not (is_krml_private st md.name se) &&
                 not (erased_definition st t) &&
                 not (is_type_sig st t) &&
                 not (unrootable_definition st lid t) ->
            mark' true Root lid
          | _ -> ())));
  Prof.timed "run.roots" (fun () ->
    roots |> List.iter (fun l -> if not (root_is_erased st l) then mark Root l);
    (* Section 36.2.  A plugin's roots, which are the runtime entry points its
       rules will synthesize calls to.  Marked exactly as [--custard_entry]'s
       are, and after them, so that a plugin cannot quietly change what a
       user asked for.  Not [mark'], because a plugin naming something that
       extracts to nothing has made the same mistake [--custard_entry] would
       report. *)
    Builtins.registered_roots () |> List.iter (fun l ->
      if not (root_is_erased st l) then mark Root l));
  Prof.timed "run.main" (fun () ->
    (* [--custard_main M] may name a module, whose top-level effects are then
       the program: it is already a root, and there is no definition to mark. *)
    match main with
    | Some l when Cons? (Loader.candidate_files st.deps (Ident.string_of_lid l)) -> ()
    | Some l -> mark Entrypoint l
    | None -> ());
  (* A top-level [let] whose definiens is *effectful* is a module initializer:
     [let _ = clear ()] in [FStarC.Options], [let _ = register_pass ...] in
     [FStarC.Syntax.Resugar].  Nothing in the program refers to it, so the
     demand-driven loop never reaches it, and dropping it silently changes what
     the program does -- the registration never happens.  So once the closure
     is complete, every module it pulled in contributes its initializers, and
     that may pull in more modules, hence the fixpoint.

     Order: the first request into a module requests its initializers
     ({!request_inits}), so they come before anything that refers to the
     module, as in OCaml; those of a module nothing refers to are requested
     here, after everything they can call, so they land at the end of
     [st.order], and OCaml runs the emitted [let]s in the order they appear.  Across a split, the linker runs each unit's in
     dependency order.  What is *not* guaranteed is the order of two
     initializers in unrelated modules; F* gives no meaning to that either. *)
  let seen_inits : HashTable.t string unit = HashTable.create 100 in
  let rec inits (fuel:int) : ML unit =
    if fuel <= 0 then () else
    (* A module the program knows only by its interface -- one it merely
       opens, as the compiler's drivers open [FStarC.Hooks] -- still has its
       implementation linked, and initialized, by OCaml.  So load that
       implementation, when the dependency graph has one and it was checked,
       to see its initializers; one realized by hand stays an interface
       ({!Loader}). *)
    Prof.timed "inits.load" (fun () ->
      TcEnv.modules (tcenv st) |> List.iter (fun (md:S.modul) ->
        let m = Ident.string_of_lid md.name in
        if md.is_interface && not (Loader.module_is_loaded st.deps (tcenv st) m)
           && Loader.impl_is_checked st.deps m
        then st.env := Loader.ensure_loaded st.deps (tcenv st) m));
    let mods = TcEnv.modules (tcenv st) in
    let fresh = mods |> List.collect (fun (md:S.modul) ->
      let m = Ident.string_of_lid md.name in
      if md.is_interface && mods |> List.existsb (fun (md':S.modul) ->
           not md'.is_interface && Ident.lid_equals md'.name md.name)
      then [] else
      match HashTable.try_find seen_inits m with
      | Some () -> []
      | None -> HashTable.add seen_inits m (); [md]) in
    if Nil? fresh then () else begin
      Prof.timed "inits" (fun () ->
       fresh |> List.iter (fun (md:S.modul) ->
        (* An initializer may erase to nothing at all, which is fine and is
           not the user naming a missing entry point. *)
        module_inits md |> List.iter (mark' true Root)));
      (* Section 13: the same fixpoint carries the generated declarations,
         because generating one is itself a source of requests and so of newly
         loaded modules -- a plugin registration refers to the interpretation
         functions, whose module the program may otherwise never mention. *)
      Prof.timed "regemb" (fun () -> fresh |> List.iter per_module);
      inits (fuel - 1)
    end in
  Prof.timed "run.inits" (fun () -> inits 100);
  if Options.custard_dump_specializations () then dump_specializations st;
  (* Section 36.3.  A rule's lifted functions are not the translation of any
     F* definition and so are in no request's order; they go in front, where
     [scc] will place them properly and where nothing depends on them being. *)
  Prof.timed "run.collect" (fun () ->
    Builtins.take_lifted () @
    (List.rev !st.order |> List.collect (fun key ->
      match HashTable.try_find st.emitted key with
      | Some d -> [d]
      | None -> [])))

let request_lid (st:state) (l:Ident.lident) : ML name =
  request st { sk_lid = l; sk_args = []; sk_subst = []; sk_holes = 0 }

(* Section 13.  A generated declaration is not the translation of any F*
   definition, so it has no specialization key; the key it is filed under is
   its own name, which is unique by construction and cannot collide with a
   real key (those always name a lid and a list of arguments). *)
let emit (st:state) (key:string) (d:decl) : ML unit =
  match HashTable.try_find st.emitted key with
  | Some _ -> ()
  | None ->
    HashTable.add st.emitted key d;
    st.order := key :: !st.order

let emitted (st:state) (key:string) : ML bool =
  Some? (HashTable.try_find st.emitted key)

let emit_exported (st:state) (key:string) (d:decl) : ML unit =
  if not (emitted st key) then begin
    emit st key d;
    HashTable.add st.names key (name_of_decl d)
  end

let import_key (st:state) (key:string) : ML (option name) = import st key

let set_embedding_hook (f:state -> term -> ML expr) : ML unit =
  embedding_hook := f

let imports (st:state) : ML (list (decl & option type_info)) = List.rev !st.imports

let link_homes (st:state) : ML (list string) = Unit.link_homes st.links

let link_headers (st:state) : ML (list string) = Unit.link_headers st.links

let link_no_prefix (st:state) : ML (list string) = Unit.link_no_prefix st.links
let link_c_names (st:state) : ML (list (string & list (string & string))) =
  Unit.link_c_names st.links

let link_inits (st:state) : ML (list string) = Unit.link_inits st.links

(* Sorted, so that the .cui does not depend on the hash table's order, which
   differs between a compiler built with OCaml and one built with Cherry. *)
let exported_keys (st:state) : ML (list (string & string)) =
  HashTable.fold st.names (fun key nm acc -> (string_of_name nm, key) :: acc) []
  |> List.sortWith (fun (n1, k1) (n2, k2) ->
       let c = String.compare n1 n2 in
       if c <> 0 then c else String.compare k1 k2)

let apply_foreign_bindings (st:state) (targets:list (string & string)) (prog:program) : ML program =
  if Unit.is_empty st.links then prog else
  let keys = HashTable.create 100 in
  exported_keys st |> List.iter (fun (n, k) -> HashTable.add keys n k);
  let names = HashTable.create 100 in
  targets |> List.iter (fun (n, c) -> HashTable.add names n c);
  prog |> List.map (fun d ->
    match d with
    | DExternal x when not (List.existsb Member? x.dx_flags) ->
      (match HashTable.try_find keys (string_of_name x.dx_name) with
       | None -> d
       | Some key ->
         match Unit.lookup_foreign st.links key with
         | None -> d
         | Some (u, b) ->
           let explicit_target, explicit_header, flags =
             match HashTable.try_find st.foreign_choices key with
             | Some choices -> choices
             | None -> custard_error st E.Error_CustardBadUnitInterface [
                 text ("Custard lost the source binding choices for " ^ key ^ ".");
                 text "This is an internal Custard error; please report it." ] in
           let explicit_target =
             if Some? explicit_target then explicit_target
             else if None? x.dx_target && None? x.dx_name.spec &&
                     List.mem (String.concat "." x.dx_name.ns) (Options.custard_c_no_prefix ())
             then HashTable.try_find names (string_of_name x.dx_name)
             else None in
           DExternal (Unit.apply_foreign (unfold_abbrevs st 100) u b x explicit_target explicit_header flags))
    | _ -> d)

let loaded_digests (_:state) : ML (list (string & string)) = Loader.loaded_digests ()

(* Section 116.  The other half of the type-clone export.  [Monomorphize] runs
   after extraction, so its clones cannot go through {!import}: the request
   that would have found one was answered long before the clone existed.  This
   runs straight after it instead, and asks the same question of the same
   table -- is this type already compiled? -- for a type whose identity is its
   name rather than a specialization key.

   A hit becomes an ordinary import: out of the program, into [st.imports],
   with the upstream unit's declaration and its layout verdict.  Everything
   downstream then treats it exactly as it treats a type that *was* imported
   by key, because by the time it is looked at there is no difference. *)
let adopt_type_clones (st:state) (prog:program) : ML program =
  prog |> List.collect (fun d ->
    match d with
    | DType dt when None? (imported_unit d) ->
      (match Unit.lookup st.links (Unit.type_key dt.dt_name) with
       | Some (u, e) ->
         (match e.ue_decl with
          | DType dt' ->
            let d' = DType { dt' with
                             dt_flags = Imported (u, e.ue_home) :: dt'.dt_flags } in
            st.imports := (d', e.ue_type) :: !st.imports;
            if Options.custard_dump_specializations () then
              BU.print2 "Custard: the type %s comes from unit %s\n"
                        (string_of_name dt.dt_name) u;
            []
          | _ -> [d])
       | None -> [d])
    | _ -> [d])

let close_type_imports (st:state) (prog:program) : ML unit =
  if Unit.is_empty st.links then () else
  let known : HashTable.t string bool = HashTable.create 1000 in
  let note (d:decl) : ML unit =
    match d with
    | DType dt -> HashTable.add known (string_of_name dt.dt_name) true
    | _ -> () in
  prog |> List.iter note;
  !st.imports |> List.iter (fun (d, _) -> note d);
  let rec go (todo:list decl) : ML unit =
    match todo with
    | [] -> ()
    | d :: rest ->
      let fresh = type_names_of_decl d |> List.collect (fun k ->
        if HashTable.mem known k then [] else
        match Unit.lookup_type_name st.links k with
        | Some (u, e) ->
          (match e.ue_decl with
           | DType dt ->
             let d' = DType { dt with dt_flags = Imported (u, e.ue_home) :: dt.dt_flags } in
             HashTable.add known k true;
             st.imports := (d', e.ue_type) :: !st.imports;
             [d']
           | _ -> [])
        | None -> []) in
      go (fresh @ rest) in
  go (!st.imports |> List.collect (fun (d, _) -> match d with DType _ -> [d] | _ -> []))

let link_mono_names (st:state) : ML (list (string & name & list cty & name)) =
  Unit.link_mono_names st.links

let link_decl_names (st:state) : ML (list name) = Unit.link_decl_names st.links
