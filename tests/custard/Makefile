FSTAR_ROOT ?= ../..

# Each of these modules is extracted with --codegen OCaml, starting from its
# 'main' entry point, then compiled and run; the output is compared against
# the corresponding .out.expected file.
CUSTARD_TESTS += Hello
CUSTARD_TESTS += Recursion
CUSTARD_TESTS += Datatypes
CUSTARD_TESTS += Typeclass
CUSTARD_TESTS += Unroll
CUSTARD_TESTS += Layouts
CUSTARD_TESTS += Effects
CUSTARD_TESTS += Curried
CUSTARD_TESTS += Implicits
CUSTARD_TESTS += MachineInts
# Section 125.  The rotates and the arithmetic right shift: operations with
# no operator in the IR, so each is a rule that expands to something else.
# Registered on four backends because the expansion is where they can
# disagree -- C's [>>] at a signed type and OCaml's [shift_right] at an
# unsigned one are different operations, and a rotate has to pick the right
# one at both.
CUSTARD_TESTS += Rotate
CUSTARD_TESTS += Externs
CUSTARD_TESTS += Combinators
CUSTARD_TESTS += Mutual
CUSTARD_TESTS += Anf
CUSTARD_TESTS += Phantom
CUSTARD_TESTS += PolyVal
CUSTARD_TESTS += TypeEntry
CUSTARD_TESTS += ShortCircuit
CUSTARD_TESTS += MonoTypes
CUSTARD_TESTS += MonoState
CUSTARD_TESTS += InlineFields
CUSTARD_TESTS += KeyNames
CUSTARD_TESTS += Refs
# A [ref] bound by a pattern keeps its type through copy propagation's rename.
GREP_Refs   += "(r) := "
NOGREP_Refs += "(0) <- "
CUSTARD_TESTS += Thunk
CUSTARD_TESTS += Exceptions
CUSTARD_TESTS += TryBinder
CUSTARD_TESTS += FunctorHashtbl
CUSTARD_TESTS += FunctorClass
CUSTARD_TESTS += LocalRec
CUSTARD_TESTS += RecEffect
CUSTARD_TESTS += NewtypeInline
CUSTARD_TESTS += SortBy
CUSTARD_TESTS += LocalPoly
CUSTARD_TESTS += MonoHoles
CUSTARD_TESTS += MonoPolyCaller
CUSTARD_TESTS += DepParams
CUSTARD_TESTS += MonoDyn
CUSTARD_TESTS += MatchGuard
CUSTARD_TESTS += Magic
CUSTARD_TESTS += HigherKind
CUSTARD_TESTS += IArrayDyn
FLAGS_IArrayDyn = --warn_error -367
CUSTARD_TESTS += IArrayAny
FLAGS_IArrayAny = --warn_error -367
CUSTARD_TESTS += Literals
CUSTARD_TESTS += RetArity
CUSTARD_TESTS += Realized
CUSTARD_TESTS += Patlift
CUSTARD_TESTS += EraseAbbrev
# An empty match becomes an [EUnreachable]; OCaml cannot spell one.
CUSTARD_TESTS += EmptyMatch
GREP_EmptyMatch += "empty match"

# An [if] or [match] whose arms are all [()] keeps only its condition's or
# scrutinee's effect, and drops it entirely when it can be.
CUSTARD_TESTS += UnitArms
NOGREP_UnitArms += "then ()" "-> ()" " with"

# Simplify merges a run of two or more [()] arms ending a match into one
# wildcard arm, which the C backend then drops from its [if] chain.
CUSTARD_TESTS += UnitTail
GREP_UnitTail += "| _ -> ()" "| UnitTail_Y -> ()"
NOGREP_UnitTail += "| UnitTail_C (" "| UnitTail_C _" "| UnitTail_D ->"
CUSTARD_TESTS += LetPath
NOGREP_LetPath += "let g =" "let u ="

# Section 31.4: [FStar.Attributes.rename_let] on a local [let] must reach the
# emitted name.  The rename is applied to the [bv] rather than to the [ELet],
# so the binder and every use of it agree; and because the [bv]'s index is
# kept, the two [dupName]s are disambiguated by the ordinary [Rename] pass
# rather than by anything this feature does.
CUSTARD_TESTS += RenameLet
GREP_RenameLet   = "let renamedA = " "let dupName = " "let dupName1 = "
NOGREP_RenameLet = "let a = " "let b = " "let c = "
# Global rename_let is direct-C metadata, not an OCaml name change.
CUSTARD_TESTS += GlobalRenameOCaml
GREP_GlobalRenameOCaml = "let globalRenameIface_step" "let globalRenameOCaml_increment"
NOGREP_GlobalRenameOCaml = "InterfaceStep" "COnlyName"
GREP_EraseAbbrev = "let eraseAbbrev_add4 (n : Prims.int) (x : Prims.int) (y : Prims.int) : Prims.int"
# The failure this guards against is [add4] keeping its abbreviated codomain
# as an arrow instead of taking its binders: [let add4 (n : Prims.int) : ...].
# Naming [add4] is what makes it specific -- a plain arrow is a perfectly
# good type for a parameter, and [twice] takes one.
NOGREP_EraseAbbrev = "let eraseAbbrev_add4 (n : Prims.int) :"
# Section 31.  [@@normalize_for_extraction] must be honoured, and must be
# honoured *exactly*: [eval]/[eval_list]/[prog] are in the whitelist and have
# to vanish, and [step] is not and has to survive as a call.  Extracting the
# interpreter as written would emit the [ast] datatype, so the NOGREPs are
# what say the reduction happened at all.
CUSTARD_TESTS += NormForExtraction
GREP_NormForExtraction += "normForExtraction_step"
NOGREP_NormForExtraction += "normForExtraction_eval"
NOGREP_NormForExtraction += "normForExtraction_prog"
# Issue #4828: an argument extraction erases is not normalized, so a huge
# [prop] passed to it does not exhaust a small budget.
CUSTARD_TESTS += SpecArgNorm
FLAGS_SpecArgNorm = --custard_norm_budget 20000
# Nor is one passed to a type-level function, or to a function building an
# abstract erasable value, whose arguments are kept.  [pad n p] depends on a
# runtime [n], so it is [any] here.
CUSTARD_TESTS += SpecArgNormKept
FLAGS_SpecArgNormKept = --custard_norm_budget 20000 --warn_error -367
# Nor is an [erased] field of an informative record, nor an argument reduced by
# [@@normalize_for_extraction], with or without NBE.
CUSTARD_TESTS += SpecArgNormUnfold
FLAGS_SpecArgNormUnfold = --custard_norm_budget 20000
NOGREP_NormForExtraction += "type normForExtraction_ast"
CUSTARD_TESTS += Mymon
# Section 18.2: an abbreviation's parameters are read off its kind, as its
# uses' arguments are, even where its lambda spells a binder's sort otherwise.
# --warn_error -367: the [any] of [sel b] is what lets the wrong type run.
CUSTARD_TESTS += AbbrevKindParam
FLAGS_AbbrevKindParam = --warn_error -367
CUSTARD_TESTS += Reify
CUSTARD_TESTS += AssumedProj
CUSTARD_TESTS += LetShare
# Section 30.17.  The budget is set low enough that neither the full nor the
# weak reduction of [b12] fits, so the argument is keyed as written.  Running
# it is the point: the answer must be the one the exponential normal form
# would have given.  The GREP is what says the sharing survived -- a chain of
# 12 [ext] calls, not a term that doubles at every level.
FLAGS_LetShare = --custard_norm_budget 100000
GREP_LetShare = "(letShare_ext letShare_b11)"
# Section 5.0: [let mymon = writer (list int)] is an abbreviation of kind
# [Type -> Type] that binds *no* binders.  The IR has no partial application
# of a type constructor, so the abbreviation is eta-expanded from the binders
# of its own type; left as is, its use as a monad loses an argument.
GREP_Mymon += "let rec mymon_iterM__writer_list_int (f : ('a -> ((Prims.int) list \* unit))) (l : ('a) list)"
# Section 5.6: a local [let rec] is lambda-lifted, and its binders and its body
# must come from *one* opening of the definiens -- [abs_formals] invents fresh
# names every time, so opening twice gives the body variables that no binder
# binds.  Here both binders are the same [uu___], so the two occurrences
# collapsed into one and the second argument was silently dropped.
GREP_Patlift += "match (tmp, tmp1) with"
# Section 5.1: a negative literal is a *reduced* application, and the
# normalizer hands the result back as an embedding rather than as a constant.
# Left lazy it looks like a term with no runtime meaning and is erased to
# [()], which typechecks nowhere and is silently wrong where it does.
GREP_Literals += "(Prims.of_int (-1))"
GREP_Literals += "(Prims.op_Minus Prims.int_zero n)"
GREP_Literals += "Prims.int_one"
GREP_Literals += "(Prims.parse_int \"4611686018427387904\")"
# Section 5.0: [m : Type -> Type] is a type binder, so it is erased like any
# other -- and so is a type argument in a spine whose head is a [match], which
# is what a method call on a [dyn] dictionary compiles to.  Either one left
# behind is an unbound variable in the emitted OCaml, which is what compiling
# and running this test checks.  --warn_error -367 for the same reason as
# Magic: a class over a type constructor has Obj.t fields.
FLAGS_HigherKind    = --warn_error -367
NOGREP_HigherKind  += ") a "
# Section 5.4: a class over a type constructor used to be the one thing
# neither the IR nor OCaml could name.  It no longer is: [m : Type -> Type] is
# a type binder like any other, so a call whose instance is known specializes
# on it, and this module comes out entirely at [option] with no coercion at
# all.  That is what is pinned here -- see HigherKind for the case that does
# still need [Obj.t], where the dictionary is only known at run time.
GREP_Magic   += "(magic_twice__option (Some ((Prims.of_int (21)))))"
GREP_Magic   += "let magic_ret__option (tmp : 'a) : ('a) option ="
# Section 8.5: a projector or discriminator that [@@no_auto_projectors] left
# as a bare [val] must be *derived* from the type declaration, not treated as
# an external.  Left external it prints as a qualified call to a realization
# that does not exist.
NOGREP_AssumedProj += "AssumedProj\.u___proj"
GREP_AssumedProj += "here = (Prims.of_int (7))"

NOGREP_Magic += "Obj.magic"
NOGREP_Magic += "Obj.t"
# One shared specialization taking the dictionary at run time (the identity
# skeleton), one fully specialized version for the static call site, and no
# trace of the [dyn] marker itself.
GREP_MonoDyn += "monoDyn_render__int_dyn_printable (tmp : (Prims.int -> string)) : (Prims.int -> string)"
GREP_MonoDyn += "monoDyn_render__int (x : Prims.int) : string"
# The marker itself must be gone; it survives only inside the *name* of the
# specialization that asked for it, which is exactly what it means.
NOGREP_MonoDyn += "Custard_dyn"

# FLAGS_<name> are extra options for that test's extraction.
FLAGS_MonoTypes = --custard_monomorphize_types true
# Section 7.4: [Tac] is a reifiable effect, so it is compiled through its
# representation type -- [tac_repr a wp = ref_proofstate -> Dv a] -- and not by
# erasing the effect.  What is pinned is that the proofstate argument is there
# and that the definition returning it is *pure*: applying a metaprogram to its
# own arguments builds a closure and runs nothing.  [twice] is not reachable
# from [main], so it is named as an entry point of its own.
FLAGS_Reify = --custard_entry Reify.twice --custard_entry Reify.after_letrec
# Section 33.1: the representation type's arrow is a *parameter*, not a
# returned closure.  Reification produces [let reify_add x = fun ps -> ...],
# and a definition whose body is a lambda is the same function as one that
# names the lambda's binder itself -- so the proofstate is the second
# parameter and no closure is built to hold it.
GREP_Reify += "let reify_add (x : Prims.int) (tmp : fStarC_Tactics_Types_ref_proofstate) : Prims.int ="
NOGREP_Reify += ": (fStarC_Tactics_Types_ref_proofstate -> Prims.int) ="
# The bind is fully reduced: what is left is the proofstate threaded through
# two calls in sequence, which is what the representation type means.
GREP_Reify += "(let x1 = (reify_add x ps) in"
GREP_Reify += "(reify_add x1 ps))"
# Section 8.3: ulib's [FStar.Stubs.Tactics.Types] is a stub for the compiler's
# own [FStarC.Tactics.Types], and the two have to be one name.
NOGREP_Reify += "FStar_Stubs"
# Section 7.5: the [let] after the local [let rec] has to be reified too; left
# unreified it compiles as if [add] returned an integer -- and, since a call
# that returns a value looks pure, is deleted outright.
GREP_Reify += "(let x = (reify_add (reify_after_letrec__sum l) ps) in"
# Section 12.3: --ugly is what made the old key printer collapse the two
# 'tweak's into one key, so the test runs with it on.  A specialization key
# must not depend on a printing option at all.
FLAGS_KeyNames = --ugly

# Section 5.0: with type monomorphization on, nothing polymorphic may survive
# -- no type variable anywhere in the file -- and each instantiation must be
# its own declaration, including the nested one and the two that are only
# spelled differently ('pair_of_ints' is 'both int', and 'nat' is 'int').
# The record recovery of section 5.5 also shows up here: 'both' arrives from
# extraction as a one-constructor variant and has to come out as a record, with
# its field reads as projections rather than as a match.
GREP_MonoTypes   = "type monoTypes_both__int" "type monoTypes_both__bool" \
                   "monoTypes_tree__int" "monoTypes_tree__string" \
                   "type prims_list__int" "type prims_list__list_int" \
                   "monoTypes_via_abbrev (p : monoTypes_both__int)" \
                   "type monoTypes_both__int = {" "fst : Prims.int;" "snd : Prims.int;" \
                   "{ fst = ((p : monoTypes_both__int)).snd;"
NOGREP_MonoTypes = "'" "Mkboth" "match p with"
# Section 5.0.1: a type of a realized module is frozen, so it is neither
# cloned nor emitted, and prints in OCaml's own syntax.  A clone of it would
# name a member the realization does not define -- which is what every one of
# these used to be.
NOGREP_MonoTypes += "fStar_Pervasives_Native"
GREP_MonoTypes   += "(o : (Prims.int) option)"
GREP_MonoTypes   += "(q : (prims_list__int \* Prims.int))"
# Frozen affects the name only: the list inside the tuple is still cloned, and
# the pattern under it still renamed against that clone.
GREP_MonoTypes   += "| Prims_Nil__int ->"

# Section 12.3: the two 'tweak's must get separate specializations, which they
# only do if the key printer distinguishes them.  The run itself is the real
# assertion (the output is "abAB", not "abab"); this checks the shape.
GREP_KeyNames = "keyNames_apply__tweak" "keyNames_apply__tweak_2a9cb3" \
                "BatString.lowercase_ascii" "BatString.uppercase_ascii"

# Section 8.4: a garbage-collected reference is an OCaml 'ref', not a
# one-element array, and it is never freed.
GREP_Refs   = "(Prims.int ref)" "(ref Prims.int_zero)" "(!(r))" "(r) := "
NOGREP_Refs = "Array.make" "free"

# Section 8.5: each exception constructor is its own declaration, raising is
# a control-flow node rather than a call, and try_with becomes a real
# 'try ... with' whose single branch hands the value to the handler.
# Section 125.7 took the mangling off the two names: neither collides with
# anything else this program emits, so both keep their plain identifier.
GREP_Exceptions   = "exception Empty" "exception Bad of" \
                    "raise Empty" "(try " "with" "Empty ->"
NOGREP_Exceptions += "Exceptions_Empty"
NOGREP_Exceptions = "FStar_All.try_with" "FStar_All.raise" "Prims.exn"
GREP_FunctorHashtbl = "= Hashtbl.Make (struct" "FunctorHashtbl_string_tbl.find_opt" \
                      "(Prims.int) FunctorHashtbl_string_tbl.t" "| Not_found ->"
NOGREP_FunctorHashtbl = "exception Not_found" "type functorHashtbl_ocaml_int" "Obj.t"

# Section 133.5: one instance per key type, whether the application is reached
# from a type naming the dictionary or from a body specialized on it.
GREP_FunctorClass   = "FunctorClass_hashtbl_make__0 = Hashtbl.Make (struct" \
                      "FunctorClass_hashtbl_make__1 = Hashtbl.Make (struct"
NOGREP_FunctorClass = "FunctorClass_hashtbl_make__2" "Obj.t"

# Local [let rec]s are lambda-lifted to top-level declarations (section 5.10).
GREP_LocalRec     = "let rec localRec_rev1__aux" "let rec localRec_sum_upto__go" \
                    "let rec localRec_parity__even" "and localRec_parity__odd" \
                    "localRec_sum_upto__go n"
NOGREP_LocalRec   = "let rec aux" "let rec go"

# Section 7.3 only deletes a *pure* discarded subterm, so the effect of a call
# into a recursion still being extracted has to be assumed impure: the callee
# is not in [st.emitted] yet, and read pure the first of two recursive calls
# in [walk l; walk r] is silently deleted.  Deleting it is not a compile error
# anywhere -- it is a traversal that stops visiting half of its argument.
GREP_RecEffect = "recEffect_walk l" "recEffect_walk_r l" "recEffect_walk_local__go l"

# The collapsed newtype is the pair itself, and no [inline] marker escapes.
GREP_NewtypeInline   = "(bool \* string)"
NOGREP_NewtypeInline = "newtypeInline_step" "inline"

# The dictionary built behind a local [let] is specialized away entirely, so
# each of the two orderings gets its own copy of [sort] and no [ord] record is
# ever built at run time.
GREP_SortBy     = "sortBy_sort_by__int" "sortBy_sort_desc__int" "sortBy_cmp__int_e62fbb"
NOGREP_SortBy   = "sortBy_Mkord" "type .*sortBy_ord"

# The local polymorphic helper is substituted at its uses, so the specializing
# function it calls gets one copy per type and no dictionary survives.
GREP_LocalPoly     = "localPoly_try_unembed__int" "localPoly_try_unembed__bool" \
                     "localPoly_un__int" "localPoly_un__bool"
NOGREP_LocalPoly   = "localPoly_Mkemb" "localPoly_e_int" "localPoly_e_bool"
# ... but a *monomorphic* local helper is left alone.  Inlining it would buy
# nothing (it has no type argument to make concrete) and cost 2^n on the
# nested, twice-used helpers in [nested].
GREP_LocalPoly    += "let a = (fun y" "let b = (fun y" "let c = (fun y"

# A dependent inductive parameter list ({| printable a |} after a:Type) has to
# be opened before its sorts are looked at.
GREP_DepParams     = "type .a depParams_labelled = {" "tag : string;" "value : .a;"
NOGREP_DepParams   = "p_int"

# Section 5.0: a higher-kinded Mono argument arrives as a *lambda*, so
# substituting it leaves a beta-redex in type position -- [m a] becomes
# [(fun a -> ctxt -> ML (a & ctxt)) a].  Read as [any] that made the whole of
# a state monad's plumbing Obj.t; the compiler's own output had 528 Obj.magic
# and has 80.  So the assertion is that the state type is written down, and
# that nothing here is an Obj at all -- which --custard_warn_any, on by
# default for these tests, independently checks.
GREP_MonoState     = "(monoState_ctxt -> ('a \* monoState_ctxt))" \
                     "let rec monoState_walk (l : (Prims.int) list) : (monoState_ctxt -> (unit \* monoState_ctxt))"
NOGREP_MonoState   = "Obj"

# Section 3.2c: a Mono argument that mentions a runtime value is specialized
# on its *shape*, with the runtime parts passed as extra parameters.  The
# dictionary's code is static (p_int's printer is called directly, and the
# record never appears at runtime) and its data is not (the tag arrives as an
# argument).  The closure case is the same mechanism and leaves no closure at
# all.
GREP_MonoHoles     = "monoHoles_render__int" "monoHoles_twice__op_Plus"
NOGREP_MonoHoles   = "set_tag" "fun y"

# Section 3.2b, uniform compilation: a caller's runtime type parameter reaching
# a [Mono] binder is left free in the specialization.  [reset]'s callback is
# inlined into [iter], which must still see a [ref].
NOGREP_MonoPolyCaller = "(0) <- " "fun _"

# Issue #4382: a tuple field lives in the constructor, not behind a pointer to
# a pair; [@@@custard_inline_field] asks for the same on a named record.
GREP_InlineFields   = "InlineFields_Bar of bool \* string" \
                      "InlineFields_W of bool \* string" \
                      "InlineFields_W (pa, pb)) -> (if pa then pb else " \
                      "type inlineFields_keep = {" "p : inlineFields_pair;"
NOGREP_InlineFields = "tuple2" "Mktuple2" "let p = {"

# GREP_<name>/NOGREP_<name> additionally assert on the generated .ml.  For
# Combinators (section 3.9) the *shape* of the output is the point: one
# function per (combinator, method) pair, and no record built at runtime, so
# neither the bundle type nor its projectors survive.
GREP_Combinators   = combinators_parse__t combinators_parse__tuple2 \
                     combinators_serialize__t combinators_serialize__tuple2
NOGREP_Combinators = parser_combinator __proj__

# The connectives must come out infix, so that the emitted file says what it
# means; 'logand' is the bitwise one and must stay a call.  F* has already
# turned the effectful ones into an 'if', so no EOp survives for those.
GREP_ShortCircuit   = ") && (" ") || (" "FStar_UInt32.logand"
NOGREP_ShortCircuit = "(&&)" "(||)"

# The SCC pass must group each cycle and must *not* mark anything else 'rec'.
GREP_Mutual   = "and mutual_tree" "and mutual_size_t" "and mutual_a"
NOGREP_Mutual = "let rec mutual_main"

# Pass 1 must fix the order of the two impure siblings in 'sum', which F*
# leaves nested because it classifies them as Tot (section 7.2).  Left nested,
# OCaml would evaluate them right to left and print "ba".
GREP_Anf = "let tick_result = (anf_tick \"a\"" "let tick_result1 = (anf_tick \"b\""

# Rule 1 deletes a unit-shaped proof binder from the signature and from every
# call site -- except where the type cannot distinguish it from a thunk.
GREP_Implicits   = "implicits_clamp (x : Prims.int) : Prims.int" \
                   "implicits_clampi (x : Prims.int) : Prims.int" \
                   "implicits_only_proof (tmp : unit)" \
                   "implicits_thunk (x : Prims.int) (tmp : unit)"
NOGREP_Implicits = "implicits_clamp (Prims.of_int (3)) ()"

# A phantom type parameter is carried rather than eliminated: a type's layout
# is a function of the type, and dropping a parameter is a function of the
# whole program.  The parameter is free in OCaml and gone by the time the C
# backend sees anything, since monomorphization has run.  What this checks is
# that it survives *uniformly* -- every declaration keeps both parameters, so
# no use site disagrees with a declaration about the arity.
# The retained binder is a placeholder, so it is typed 'unit' and passed '()':
# typing it by its sort would make it 'any' and put an Obj.magic at every call.
# The abbreviation is emitted only because it is named as an entry point.
FLAGS_TypeEntry  = --custard_entry TypeEntry.t
GREP_TypeEntry   = "type typeEntry_t ="

GREP_PolyVal   = "let polyVal_box_empty (tmp : unit)" "(polyVal_box_empty ())"
NOGREP_PolyVal = "Obj.magic"

GREP_Phantom   = "type ('a, 'ph) phantom_tagged" "and ('a, 'ph) phantom_even_t" \
                 "type ('a, 'ph) phantom_odd_t"

# Each of these is extracted with --codegen KrmlC, run through karamel
# to produce C, compiled and run; the program must exit 0.  Skipped when
# karamel is not installed.
KRML_TESTS += KrmlBasic

# Section 65.1.  [Prims.list] and [Prims.dtuple2], which karamel defines
# itself and Custard also compiles.  On the KrmlC leg rather than the Rust
# one because a recursive datatype does not survive karamel's Rust backend
# even in the stock pipeline (section 65.2), so the list half is only
# testable here.
KRML_TESTS += KrmlPrims

# Section 122.  Each of these is extracted with --codegen FSharp, then
# compiled by the .NET 10 SDK with warnings 20 and 58 left on and run; the
# program must exit 0.  Skipped when no 10.x SDK is installed.
#
# The list is broad rather than deep on purpose.  What an F# leg is for is not
# any one feature: it is that F# is the only target Custard has whose compiler
# checks the types of what this compiler emitted.  C casts, OCaml infers and
# karamel has its own front end; a generated .fs is checked against the
# signatures Custard wrote down for every binder and every result, which is
# why three defects that had been in the OCaml output all along (sections
# 122.3.1, 122.6.1 and 122.14) surfaced the day this leg ran.
FS_TESTS += KrmlBasic Hello Literals LitBase LitStr Floats Exceptions Refs
FS_TESTS += Recursion Mymon AnyCond AnyException UnitPtr Typeclass
FS_TESTS += MachineInts Unroll ShortCircuit Union Wide128 Rotate
# F# cannot spell an empty match either.
FS_TESTS += EmptyMatch

# Sections 122.14 and 135.  The unit-argument rule, from the side that only a
# typed target can see: [j] takes a [unit] and a [UInt32.t], and the IR drops
# the first binder from the top-level definition.  A function value keeps it,
# so [apply2]'s parameter is a two-argument closure, and passing [j] wraps it
# in one.
FSGREP_UnitPtr = "(f : (unit -> uint32 -> unit))" "(f () eta)" \
                 "(unitPtr_apply2 (fun (eta : unit) (eta1 : uint32) -> (unitPtr_j eta1))"
FSNOGREP_UnitPtr = "unitPtr_j ()"

# Section 122.6.1.  An [obj] scrutinee against constant patterns needs an
# unbox that [Obj.magic] does not.
FSGREP_AnyCond = "unbox<bigint>" "unbox<bool>"

# Section 122.7.  The 128-bit widths are .NET's own, and the complement is
# the one operator that has to go through the support library.
FSGREP_Wide128 = "System.UInt128" "FStarCustard.notU128"
FSNOGREP_Wide128 = "~~~ ("

# Section 122.13.  Prims.int is bigint, with .NET's own literals and
# operators rather than a parse from a string.
FSNOGREP_Literals = "parse_int" "uint_to_t"

# Section 122.3.  A name that collides with an F# keyword is quoted rather
# than decorated, so it stays the name the program chose.  The pin is the
# whole argument of section 122.3 in one line: a program that binds both
# [method] and [method_] gets two distinct F# names, which a suffixing
# escape could not have given it.
FS_TESTS += OcamlEscape
FSGREP_OcamlEscape = "(\`\`method\`\` : bool) (method_ : bool)"

# Section 122.17.  FStar.Bytes, whose F# realization is a byte[] where the
# OCaml one is a string.  Registered on both legs because the point of the
# realization is that the two agree: the OCaml run diffs the .out.expected
# and the F# run checks each answer against the same literal itself, since
# the F# leg does not diff what it prints.  The pins are the two places the
# byte[] choice is visible -- the type a value of it is given, and the
# absence of any string operation standing in for one.
CUSTARD_TESTS += BytesFS
FS_TESTS += BytesFS
FSGREP_BytesFS = "(b : byte[])" "(FStar_Bytes.bytes_of_int16 (4660us))"
FSNOGREP_BytesFS = "(b : string)"

# Compile-time evaluation does not unfold a [@@custard_extern] definition,
# whose F* body is only a placeholder.
CUSTARD_TESTS += CompileTimeExtern

# FStar.IO.read_line decodes its input as UTF-8, replacing an ill-formed
# sequence with U+FFFD, since an F* string is UTF-8.  IOUtf8.txt holds the
# invalid bytes.
CUSTARD_TESTS += IOUtf8

# Section 122.11.1, FStarLang/FStar#4623.  A point-free polymorphic definition
# of function type is eta-expanded rather than refused, even when a use
# passes it instead of applying it.
FS_TESTS += FsPointFree
FSGREP_FsPointFree = "let fsPointFree_small (custard_eta : 'raw) : option<bigint> ="
FSGREP_FsPointFree += "(fsPointFree_twice fsPointFree_small v)"

# Section 122.2.2, FStarLang/FStar#4622.  A [match] as a record field's value
# is printed at the column past its label; the build is the check (FS0058).
FS_TESTS += FsRecMatch

# FStarLang/FStar#4982.  [/] and [%] on Prims.int are Euclidean, which
# .NET's BigInteger operators are not.
FS_TESTS += FsEuclid

# Section 95.6, FStarLang/FStar#4624.  --custard_sizet_width 32 on the F# leg.
# The pins are the type, the literal suffix, and a conversion to
# [FStar.UInt32.t] that is no conversion at all at that width.
FS_TESTS += FsSizet32
FLAGS_FsSizet32 = --custard_sizet_width 32
FSGREP_FsSizet32 = "len : uint32;" "let szWidth_widen (n : uint32) : uint64 =" \
                   "((b).len + (1u))"
FSNOGREP_FsSizet32 = "len : uint64;" "(uint32 n)"

# Rejections.  Each is extracted with --codegen FSharp and must
# produce the numbered diagnostic.
FSREJECT_TESTS += FSNoReal FSPun
CODE_FSNoReal = 395
EGREP_FSNoReal = "has no F\* definition and no F\# realization"
CODE_FSPun = 395
EGREP_FSPun = "which .NET cannot express"

# Each of these is extracted with --codegen C, then compiled by a C11
# compiler with the warnings on and run; the program must exit 0.  The direct
# backend has no polymorphism to fall back on, so it always runs with type
# monomorphization (section 5.0.1).
C_TESTS += KrmlBasic CExtern IndexedSquash CDeadLet CFunPtr
# Issue #4828: the erasable-inductive arguments of a type-level function, and
# of the functions building them, are kept, so the type it computes is not
# [any].
C_TESTS += SpecArgTypeFun
CGREP_SpecArgTypeFun = "FStar_Pervasives_Native_tuple2__uint32_tuple2_uint32_unit c"
# Section 8.2: a tuple with one field left after erasure is that field, while
# [custard_opaque] retains a one-field struct.
C_TESTS += CTupleCollapse
# The first two are then identities, which only being a root keeps.
FLAGS_CTupleCollapse = --custard_entry CTupleCollapse.first \
  --custard_entry CTupleCollapse.second
CGREP_CTupleCollapse += "uint32_t CTupleCollapse_first(uint32_t p)"
CGREP_CTupleCollapse += "uint32_t CTupleCollapse_second(uint32_t p)"
CGREP_CTupleCollapse += "CTupleCollapse_sum(FStar_Pervasives_Native_tuple2__uint32_tuple2_uint32_unit p)"
CGREP_CTupleCollapse += "CTupleCollapse_id_of(CTupleCollapse_handle h)"
CNOGREP_CTupleCollapse += "tuple2__uint32_unit_s"
CNOGREP_CTupleCollapse += "tuple2__unit_"
KRML_TESTS += CTupleCollapse
KGREP_CTupleCollapse += "uint32_t first(uint32_t p)"
C_TESTS += CExternGrouping
FLAGS_CExternGrouping = --custard_entry_module CExternGrouping
CGREP_CExternGrouping = "(CG_NUMBER) * 3" "(CG_FALSE) && (CG_FLAG)" \
                        "(uint8_t)(CG_WIDE)" "(CG_BOX).value" \
                        "= (CG_BOX_FN());" "= (CG_VARIANT);" \
                        "cg_identity((CG_COMMA))" "(void)(cg_tick());"
C_TESTS += CExternStmt
FLAGS_CExternStmt = --custard_entry_module CExternStmt
CGREP_CExternStmt = "if (a) {" "else if (x == CEXTERNSTMT_B) {"
CNOGREP_CExternStmt = "if (a) CS_" "else CS_"
C_TESTS += DeclareInCHeader
CUSTARD_TESTS += DeclareInCHeaderOCaml
FLAGS_DeclareInCHeader += --custard_entry DeclareInCHeader.rooted
CEXTRA_DeclareInCHeader = DeclareInCHeader_stubs.c
CHERRY_TESTS += CherryStaticPap
CHERRY_TESTS += DeclareInCHeaderCherry
CEXTRA_DeclareInCHeaderCherry = DeclareInCHeaderCherry_stubs.c
CHGREP_DeclareInCHeader += "extern DeclareInCHeader_pair DeclareInCHeader_swap(DeclareInCHeader_pair);"
CHGREP_DeclareInCHeader += "extern uint32_t header_named(uint32_t);"
CHGREP_DeclareInCHeader += "extern uint32_t DeclareInCHeader_erased(uint32_t);"
CHGREP_DeclareInCHeader += "extern void DeclareInCHeader_tick(void);"
CHGREP_DeclareInCHeader += "extern const char * DeclareInCHeader_label(uint32_t);"
CHGREP_DeclareInCHeader += "extern uint32_t DeclareInCHeader_rooted(uint32_t);"
CHGREP_DeclareInCHeader += "extern uint32_t DeclareInCHeaderIface_ping(uint32_t);"
CHNOGREP_DeclareInCHeader += "DeclareInCHeader_private_hook"
CNOGREP_DeclareInCHeader += "DeclareInCHeader_unreachable"
# Section 140: a class method of several arguments, inlined, is one call of
# its implementation and not a partial application applied to the rest.
C_TESTS += MethodAppFlatten
KRML_TESTS += MethodAppFlatten
CGREP_MethodAppFlatten = "MethodAppFlatten_line_at(x, i)" \
  "MethodAppFlatten_line_sum_to(x, i, y)" "MethodAppFlatten_shifted_at(x, i)" \
  "MethodAppFlatten_shifted_sum_to(x, i, y)" \
  "MethodAppFlatten_mk(MethodAppFlatten_succ, 3, 4)"
C_TESTS += Rotate
KRML_TESTS += Rotate
# The mask is the whole point of the rule, so the C is pinned as well as run:
# a shift by the width itself is undefined, and a compiler that constant-folds
# the undefined case into something plausible would let the run pass.
CGREP_Rotate += "(x >> ((32 - s) & 31))"
# A signed rotate goes through the unsigned width of the same size, because
# that is where the right shift is the logical one.
CGREP_Rotate += "uint32_t custard_rot_a = (uint32_t)x;"
# And the arithmetic right shift is C's [>>] at a signed type, with nothing
# around it.
CGREP_Rotate += "static int8_t Rotate_sar8(int8_t x, uint32_t s) {"
# Falling back to the F* definition is the defect this rule replaced: it
# builds a bit-vector list, so [to_vec] appearing at all means the rule did
# not fire.
CNOGREP_Rotate += "to_vec"
# Section 6.4.  --custard_no_banner drops the "Generated by F* Custard
# extraction" line from every file a backend writes: the OCaml module, the C
# header and source (Cherry included), and the F# module, support library and
# project.
CUSTARD_TESTS += NoBanner
C_TESTS += NoBanner
FS_TESTS += NoBanner
FLAGS_NoBanner = --custard_no_banner
NOGREP_NoBanner = "Generated by"
CNOGREP_NoBanner = "Generated by"

# An entrypoints file names a polymorphic definition, which the C backend
# skips quietly; the same name given with --custard_entry is still an error.
C_TESTS += CEntryFileBulk
FLAGS_CEntryFileBulk = --custard_entrypoints CEntryFileBulk.entrypoints
CGREP_CEntryFileBulk = "CEntryFileBulk_twice("
REJECT_TESTS += CEntryFileExplicit
CODE_CEntryFileExplicit = 368
FLAGS_CEntryFileExplicit = --codegen C --custard_entrypoints CEntryFileExplicit.entrypoints \
  --custard_entry CEntryFileExplicit.id
EGREP_CEntryFileExplicit = "CEntryFileExplicit.id"

# Section 6.6.  Booleans spelled BOOLEAN, TRUE and FALSE; the stubs header
# defines them and poisons bool, true and false.
C_TESTS += CBoolType
FLAGS_CBoolType = --custard_c_bool_type BOOLEAN --custard_c_true TRUE \
  --custard_c_false FALSE
CGREP_CBoolType = "BOOLEAN" "TRUE" "FALSE"
CNOGREP_CBoolType = "stdbool.h"
REJECT_TESTS += CBoolTypeOCaml
FLAGS_CBoolTypeOCaml = --custard_c_bool_type BOOLEAN
CODE_CBoolTypeOCaml = 155
EGREP_CBoolTypeOCaml = "require" "--codegen C"
# The F# support library and project are checked below, after test.mk.
C_TESTS += RefStrip
# Section 25: the eta-expansion chain.  The greps pin the two shapes the
# fix is about -- a source-parameterless arrow-typed definition becomes a
# real C function, and its callers keep all their arguments.
C_TESTS += CEtaChain
CGREP_CEtaChain = "CEtaChain_g(bool" "CEtaChain_call_g(bool" "CEtaChain_h(bool"
CNOGREP_CEtaChain = "(*CEtaChain_g)" "(*CEtaChain_call_g("

# Section 60.3.  A reviewer's probe for section 57.2's [Weak; HNF].  All
# three binders are arities whose head is *not* immediately present -- an
# abbreviation chain, a refinement, and a type-level function returning a
# kind -- and [is_arity_aux] gets exactly one normalization pass to find it.
# The assertion is that none of them survives into the signature: an arity
# missed here is kept as a runtime parameter and miscompiles rather than
# being rejected.  See KindAbbrev.fst for why the functions are recursive.
C_TESTS += KindAbbrev
CGREP_KindAbbrev = "KindAbbrev_hold_k__t(uint32_t x, uint32_t n)" \
                   "KindAbbrev_hold_e__t(uint32_t x, uint32_t n)" \
                   "KindAbbrev_hold_f__t(uint32_t x, uint32_t n)"
CNOGREP_KindAbbrev = "void *"

# Section 60.4.  The is_star_aux half, which nothing reached until this
# file: deleting [UnfoldUntil delta_constant] from that one step list left
# the entire suite passing.  It needs a *type* parameterized by a kind
# abbreviation, since a function's binders are decided by is_arity first.
C_TESTS += KindStar
CGREP_KindStar = "KindStar_sum(uint32_t b)"
CNOGREP_KindStar = "void *"

# Section 61.1.  Both directions: the shift keeps its cast, and the
# addition must still have lost its own -- a fix that restored the cast for
# every operator would pass a test that only checked the shift.  main
# checks its own answers, so .dcran is the real assertion; before the fix
# this program returned 1 with no compiler diagnostic at all.
C_TESTS += ShiftLit

# Two static definitions that C spells the same way: the second is renamed to
# the first free suffix, which skips a name the program already uses.
C_TESTS += NameClash
CGREP_NameClash = "NameClash_step_(uint32_t x)" "NameClash_step__1(uint32_t x)" \
                  "NameClash_step__2(uint32_t x)"
CGREP_ShiftLit = "((uint64_t)40ULL) << n" "return (40 + n);"
CNOGREP_ShiftLit = "return (40 << n);"

# Section 26.  CVarArity's callee is an arrow-typed global *variable* -- the
# lowering section 25.3 keeps deliberately -- so the grep asserts that the
# variable is still a variable and that its caller nonetheless takes both
# arguments.  call_e is also a root, which is the shape that has no
# over-application downstream to catch it; since section 30.16a a root is
# not eta-reduced, so it keeps its own binder names.
C_TESTS += CVarArity
FLAGS_CVarArity = --custard_entry CVarArity.call_e
CGREP_CVarArity = "(*CVarArity_e)(bool, bool);" "CVarArity_call_e(bool a, bool b)" \
                  "return CVarArity_e(a, b);"
CNOGREP_CVarArity = "CVarArity_e(a);"
# CAbbrevArity's return type sits behind two abbreviations; the whole bug is
# the leftover arrow in the declared result, so the greps are on the
# signature.
C_TESTS += CAbbrevArity
CGREP_CAbbrevArity = "bool CAbbrevArity_mk_eq_test__bool_band(bool x, bool b)"
CNOGREP_CAbbrevArity = "(*CAbbrevArity_mk_eq_test__bool"
# Section 27.4: a saturated call to a forwarder is the identity on one of its
# arguments, so the definition becomes a real function instead of a mutable
# function pointer assigned in custard_init_globals.  The NOGREPs are the
# point: no pointer, no initializer, and no indirect call at the use site.
C_TESTS += CInitTrap
FLAGS_CInitTrap = --custard_entry CInitTrap.use --custard_entry CInitTrap.direct
# Section 96: the two invented binders take [band]'s own names, since after
# [id_fn] is inlined [band] is the head the spine stops at.
CGREP_CInitTrap = "CInitTrap_wrapped(bool a, bool b)" \
                  "return CInitTrap_band(a, b);" \
                  "CInitTrap_picked(bool"
# `FStar.Pervasives.false_elim` becomes EUnreachable (magic and admit get EAbort):
# an abort() rather than the loop it is defined as, which on C was a hard 368.
C_TESTS += CFalseElim
CGREP_CFalseElim = "FStar.Pervasives.false_elim" "abort();"
CNOGREP_CFalseElim = "FStar_Pervasives_false_elim"
# FStarLang/FStar#4661.  An [admit] is a placeholder and its branch is kept;
# a [false_elim] under a proof of [False] is unreachable and is pruned.
C_TESTS += CAdmitKept
CGREP_CAdmitKept = "Prims.admit" "abort();"
CNOGREP_CAdmitKept = "FStar.Pervasives.false_elim"
# Section 3.1.  MonoThunk on the direct backend, which has no heap-closure
# calling convention to keep the trailing erased binder of a definition whose
# [Mono] binder is dead.
C_TESTS += CMonoThunk
CGREP_CMonoThunk = "CMonoThunk_loud__uint_to_t_1();" "CMonoThunk_quiet();"
CNOGREP_CInitTrap = "(*CInitTrap_wrapped)" "(*CInitTrap_picked)" \
                    "custard_init_globals" "CInitTrap_id_fn" "CInitTrap_snd_fn"
# Section 30.5.  A Type0 *field* projected in a type position, inside a
# function specialized on the record that holds it.  The projection is stuck
# -- a projector is not a type constructor -- and used to reach `ty_of_fv` and
# come back `any`; the two specializations must instead be over the ground
# types the record was built with.  The NOGREPs are the point: no void*, and
# no reinterpretation at the call sites.
# Section 30.10.  The [list char] must not reach C at all: the attribute's
# whole effect is that the string length is a constant by the time the backend
# sees it.
# Section 30.11.  No annotation anywhere in the file: rule 4c has to find the
# demand itself, and both string instantiations have to survive as distinct
# constants.
C_TESTS += LitStr
# Section 59: the globals are [= 3] and [= 5] now; a literal is still a
# constant expression, which is what the static-initializer list selects for.
CGREP_LitStr  = "_lit__LStr = 3;" "_lit__LStr_41fb9f = 5;"
CNOGREP_LitStr = "list" "char *"

# Section 30.15.  Nine nested tuple2s spelled out in one identifier is what an
# unbounded instantiation hint produces at this depth.
C_TESTS += NameWidth
CGREP_NameWidth  = "uint32_t NameWidth_main(void)"
CNOGREP_NameWidth = "tuple2_tuple2_tuple2_tuple2_tuple2_tuple2_tuple2_tuple2_tuple2"

# Section 30.16.  The parameter must come back: [consume] takes two arguments,
# not one, and calls its first through a function pointer.
C_TESTS += EtaVar
CGREP_EtaVar = "EtaVar_consume(uint32_t (*i)(uint32_t), uint32_t eta)"

# Section 30.16a (#4932).  A root nothing in the program calls keeps both of
# its parameters, and calls [g] rather than returning it.
C_TESTS += EtaRoot
FLAGS_EtaRoot = --custard_entry EtaRoot.eta_d
CGREP_EtaRoot = "EtaRoot_eta_d(uint32_t (*g)(uint32_t), uint32_t u)" "return g(u);"

# Section 30.14.  [impl] must appear once, not once per distinct dead argument,
# and no [list] may reach C.
C_TESTS += DeadMono
FLAGS_DeadMono  = --custard_norm_budget 100000
CGREP_DeadMono  = "uint32_t DeadMono_main(void)"
CNOGREP_DeadMono = "list"

C_TESTS += CompileTime
CGREP_CompileTime  = "uint32_t CompileTime_main(void)"
CNOGREP_CompileTime = "list" "char *"

C_TESTS += RecTyAcc
CGREP_RecTyAcc = "uint8_t RecTyAcc_by_match__ANode(uint8_t x)" \
                 "uint32_t RecTyAcc_by_match__ANode_7c36b3(uint8_t x)"
CNOGREP_RecTyAcc = "void *" "__proj__"

C_TESTS += RecTyField
CGREP_RecTyField = "uint8_t RecTyField_use_rec__ANode(uint8_t x)" \
                   "uint32_t RecTyField_use_rec__ANode_17d104(uint8_t x)"
CNOGREP_RecTyField = "void *" "__proj__"

C_TESTS += CTypeField
CGREP_CTypeField = "CTypeField_pick__Mkspec(bool c, uint8_t x, uint8_t y)" \
                   "CTypeField_pick__Mkspec_7c3d8f(bool c, uint32_t x, uint32_t y)"
CNOGREP_CTypeField = "void *" "__proj__"

# Section 56.  A type-level function applied to a value.  The three
# assertions are one per shape, and the middle one is the load-bearing one:
# the bug reduced such an application exactly once, so a three-level
# descriptor list is what distinguishes a fix from a deeper version of the
# same mistake -- the name has to nest all the way to the [int32] base case.
# [chain] has no recursion anywhere in it and goes through a *second* name.
# WARN_ANY makes the whole file an assertion too: before the fix these
# binders were [any], which is warning 367 and an error here.
C_TESTS += TyFun
CGREP_TyFun = "uint32_t TyFun_one(FStar_Pervasives_Native_tuple2__uint32_int32 c)" \
              "uint32_t TyFun_three(FStar_Pervasives_Native_tuple2__uint32_tuple2_uint32_tuple2_uint32_int32 c)" \
              "uint32_t TyFun_chain(FStar_Pervasives_Native_tuple2__uint32_uint32 c)"
CNOGREP_TyFun = "void *"

# A reduced deterministic-CBOR checker.  Unlike the tests above it is not
# aimed at one backend feature: it is a differential regression test, run
# over a curated corpus of inputs whose expected results are computed by an
# independent model (CborBoundary.model.py).  CborBoundary.md documents the
# corpus, and pulse/CborBoundarySlice.fst is the same checker over a slice,
# which this directory cannot host because stage1 and stage2 have no Pulse.
# Its input is a list linked through ML references, which are
# garbage-collected and which only Cherry can count, so it runs through
# Cherry alone; pulse/CborBoundarySlice runs the same corpus through C.
CHERRY_TESTS += CborBoundary

# Section 14.5 and 14.6: a type the target declares, said both ways, and a
# global whose initializer is a computation -- against one that is a constant
# expression, which is declared with its value and stays out of
# custard_init_globals so that the linker can put it in .rodata.
FLAGS_CExtern   = --custard_extern_type 'CExtern.tag=cextern_tag_t@CExtern_stubs.h'
CGREP_CExtern   = "include \"CExtern_stubs.h" \
                  "cextern_handle_t b_h;" \
                  "void custard_init_globals(void)" \
                  "CExtern_gt = (cextern_mk_tag());" \
                  "if (c.tag == CEXTERN_BUMP)" "cextern_bump(" \
                  "uint32_t CExtern_base = 7;" \
                  "uint8_t CExtern_low = (uint8_t)300;" \
                  "cextern_make(((uint32_t)41U))"
# Section 59.5: the last of those is the *exception* to the cast removal, and
# it is here rather than with the other section 59 tests because this is the
# file that has an extern taking an argument.  Custard writes no prototype
# for cextern_make -- its declaration is in a header Custard does not own,
# and it may be a macro, where nothing is converted because nothing is
# passed -- so the argument keeps its cast.  Asserting the exception is what
# keeps the rule from quietly widening.
#
# No definition is emitted for either external type, and neither is declared
# as an abstract struct the way a Custard-owned opaque type would be.
CNOGREP_CExtern = "typedef cextern_handle_t" "CExtern_handle" "CExtern_tag" \
                  "  CExtern_base =" "  CExtern_low ="

# Section 18.2: an inductive indexed by a value that occurs only under [squash].
# The index is dropped from [payload], as it should be, but [dtuple2]'s second
# parameter is an arity over that index -- and dropping *that* left the second
# field typed by a name no parameter bound, so it was [any] and had no C
# representation at all.  This is EverParse's whole parse/serialize idiom.
CGREP_IndexedSquash   = "IndexedSquash_payload _2;"
CNOGREP_IndexedSquash = "void *"

# Section 19.5: a pattern that names fields the body never reads leaves a
# declaration with an initializer and no use, which -Werror=unused-variable
# refuses.  The real assertion is that this file compiles at all; the greps
# only pin down that the *live* binding is still there and the dead ones are
# not declared under any name.
CGREP_CDeadLet   = "return dflt;" "return s.val.Rect._1;"
CNOGREP_CDeadLet = " = p;" " p_val"

# Section 19.14: the refinement on [table] costs 2^40 steps to normalize and
# has no bearing on any question Custard asks about the declaration.  The
# budget is what makes this a test: it is far below what normalizing the
# proposition would take, so extracting at all is the assertion.
FLAGS_RefStrip   = --custard_norm_budget 20000
CGREP_RefStrip   = "uint32_t RefStrip_table = 7;"
CNOGREP_RefStrip = "q40"

# Section 19.12: a closed lambda is lifted to a top-level function and the
# record stores its address, which is the same C the named version produces.
# The two greps are the two halves: a lifted function exists, and no lambda
# survived anywhere (a surviving one would not have compiled, so this pins
# down that the fix was lifting and not something else).
CGREP_CFunPtr   = "bool CFunPtr_mk_lambda__lam(uint64_t" \
                  ".impl_validate = CFunPtr_mk_lambda__lam" \
                  ".impl_validate = CFunPtr_is_even" \
                  "CFunPtr_quarter__lam"
CGREP_CFunPtr += "i.impl_validate(i.contents)" "i.impl_parse(i.contents)" "f(f(x))"
CNOGREP_CFunPtr = "(*)(" "(i.impl_validate)(" "(i.impl_parse)(" "(f)("

# CGREP_<name>/CNOGREP_<name> assert on the generated .c.  These are the
# output-quality invariants of section 6: a unit parameter is a thunk, which C
# does not need; a pattern binding is an alias, not a copy; and the last arm
# of an exhaustive match is not guarded.
# Section 59: [n == 0], not [n == ((uint32_t)0U)] -- [n] carries the type,
# so the literal's cast was saying what the other operand already said.
CGREP_KrmlBasic   = "int32_t KrmlBasic_main(void)" \
                    "if (s.tag == KRMLBASIC_SQUARE) {" \
                    "if (n == 0) {" \
                    "(size_t)((x % 1024) != 0)"
CPAIR_KrmlBasic   = "if (s.tag == KRMLBASIC_SQUARE) {@return (s.val.Square" \
                    "if (n == 0) {@return acc;"
CNOGREP_KrmlBasic = "custard_unit tmp" "(void)(((custard_unit)0))" "abort"

# Each of these is extracted with --custard_entry and *no* --custard_main, as a
# library would be: the generated .ml must contain every GREP_<name> pattern
# and none of the NOGREP_<name> ones.
ROOT_TESTS += Library
ROOTS_Library  = scale
GREP_Library   = library_scale library_double
NOGREP_Library = library_unused "let _ ="

# Section 130.  [@@PpxDerivingYoJson] becomes the ppx item attribute
# [@@deriving yojson] on the OCaml type it decorates, and on nothing else.
# Extraction only: generating the converters is the preprocessor's work, not
# Custard's.
ROOT_TESTS += Deriving
ROOTS_Deriving  = pick shift widen
# The record and the variant forms.  [span] is the undecorated record, and
# its plain closing brace is the negative: the attribute is written on two of
# the three types here, so a printer that appended it to every declaration --
# or to a whole [type ... and ...] group -- would pass the other two patterns
# and leave no plain [}] behind.
GREP_Deriving  += "^}$$"
GREP_Deriving  += "} \[@@deriving yojson\]"
GREP_Deriving  += "^  \[@@deriving yojson\]$$"

# A reified [Tac] match with an arm typed [any] and a pure closure arm was
# typed as the pure closure, so its application to the proofstate was deleted
# as dead code, together with the [fail] in the other arm.  Pulse's checker
# lost a soundness check this way.  Extraction only: [fail] needs the
# compiler's own modules to link.
ROOT_TESTS += TacAnyArm
ROOTS_TacAnyArm = check check_dep
FLAGS_TacAnyArm = --warn_error -367
GREP_TacAnyArm += "fStar_Tactics_V2_Derived_fail \"A\""
GREP_TacAnyArm += "tacAnyArm_side b"
GREP_TacAnyArm += "tacAnyArm_side (not b)"
ROOT_TESTS += TacExternArm
ROOTS_TacExternArm = go pick
GREP_TacExternArm += "(TacExternArm.dump_it \"a\" ps);"
GREP_TacExternArm += "(TacExternArm.boom \"x\" ps)"
NOGREP_TacExternArm += "ignore (TacExternArm.dump_it"

# Extraction of each of these must fail with the given error code: they are
# the diagnostics of sections 3.2 and 3.6.
REJECT_TESTS += MonoPoly
REJECT_TESTS += MonoEffect
CODE_MonoEffect = 364
REJECT_TESTS += MonoPartial
REJECT_TESTS += MonoFuel
# Section 30.17: no longer an error.  Custard cannot decide whether reducing
# an argument terminates, and the budget was always a guess about that; what
# it can do is decline to reduce.  [spin 0] is keyed and substituted as
# written, warning 373 says so, and the extracted program diverges at run
# time -- which is what the F* program says.
REJECT_TESTS += NormBudget
EGREP_NormBudget = "the argument as written"
# PR #4494: the legacy backends OOM on a type computed by a recursive
# definition that makes no progress when unfolded.  Section 3.6's budget is
# the broader fix that report asks for, so this must be error 365 and not a
# hang.
REJECT_TESTS += TypeDiverge
CODE_TypeDiverge = 365
FLAGS_TypeDiverge = --custard_entry TypeDiverge.f
# Section 57.2: the sibling of TypeDiverge, and the pair is the point.  This
# one has a head after one step, so the arity question is cheap and only the
# full reduction runs away -- which is the graceful path section 56 promised
# and 58.1 found unreachable.  The NOEGREP is the whole test: 365 here would
# mean the fatal wrapper is running first again.  The code is 367 rather
# than the 368 of section 57.2 because WARN_ANY escalates the warning, so
# the suite stops one diagnostic earlier than a plain run does.
REJECT_TESTS += TyFun4
CODE_TyFun4 = 367
FLAGS_TyFun4 = --custard_entry TyFun4.f --admit_smt_queries true
EGREP_TyFun4 = "the binder 'c' has type any"
NOEGREP_TyFun4 = "Error 365"
# WarnAny is higher-kinded (#f:Type0 -> Type0), which has no counterpart in the
# target type language: it lands on TAny, which --custard_warn_any reports and
# WARN_ANY escalates.  This is the positive test for section 5.6.
REJECT_TESTS += WarnAny
# Global rename_let names are exact, including private helpers, macros,
# interfaces and specializations; no-prefix must not overwrite them.
C_TESTS += GlobalRename
FLAGS_GlobalRename += --custard_entry GlobalRename.add
FLAGS_GlobalRename += --custard_entry GlobalRename.make
FLAGS_GlobalRename += --custard_entry GlobalRename.stored
FLAGS_GlobalRename += --custard_entry GlobalRename.limit
FLAGS_GlobalRename += --custard_c_no_prefix GlobalRename
CEXTRA_GlobalRename = GlobalRename_stubs.c
CGREP_GlobalRename += "static uint32_t privateWorker("
CGREP_GlobalRename += "static uint32_t CountDown("
CGREP_GlobalRename += "static int32_t run_test("
CGREP_GlobalRename += "InterfaceStep("
CGREP_GlobalRename += "uint32_t privateWorker_1)"
CHGREP_GlobalRename += "typedef struct ApiPair_s"
CHGREP_GlobalRename += "uint32_t ApiAdd(ApiPair"
CHGREP_GlobalRename += "extern uint32_t api_global;"
CHGREP_GlobalRename += "\#define mixedCaseLimit"
CGREP_GlobalRename += "uint32_t ExternalStep("
CHNOGREP_GlobalRename += "privateWorker"
CNOGREP_GlobalRename += "GlobalRename_add" "GlobalRename_stored"
CNOGREP_GlobalRename += "GlobalRename_helper" "GlobalRename_countdown"
CNOGREP_GlobalRename += "GlobalRenameIface_step" "MIXEDCASELIMIT"

C_TESTS += GlobalRenameNoPrefix
FLAGS_GlobalRenameNoPrefix += --custard_entry GlobalRenameNoPrefix.f --custard_entry ColA.f
FLAGS_GlobalRenameNoPrefix += --custard_c_no_prefix GlobalRenameNoPrefix --custard_c_no_prefix ColA
CGREP_GlobalRenameNoPrefix += "uint32_t different_f(" "uint32_t f("

REJECT_TESTS += GlobalRenameCollision GlobalRenameSpecCollision
CODE_GlobalRenameCollision = 374
FLAGS_GlobalRenameCollision = --codegen C
EGREP_GlobalRenameCollision = "same_name" "Two declarations cannot share one C name"
CODE_GlobalRenameSpecCollision = 374
FLAGS_GlobalRenameSpecCollision = --codegen C
EGREP_GlobalRenameSpecCollision = "one_instance" "Two declarations cannot share one C name"

REJECT_TESTS += GlobalRenameInvalid GlobalRenameDigit GlobalRenameKeyword
CODE_GlobalRenameInvalid = 374
FLAGS_GlobalRenameInvalid = --codegen C
EGREP_GlobalRenameInvalid = "available C/C++ identifier"
CODE_GlobalRenameDigit = 374
FLAGS_GlobalRenameDigit = --codegen C
EGREP_GlobalRenameDigit = "available C/C++ identifier"
CODE_GlobalRenameKeyword = 374
FLAGS_GlobalRenameKeyword = --codegen C
EGREP_GlobalRenameKeyword = "available C/C++ identifier"

REJECT_TESTS += GlobalRenameEmpty GlobalRenameExtern GlobalRenameImported
CODE_GlobalRenameEmpty = 278
FLAGS_GlobalRenameEmpty = --codegen C --warn_error @278
EGREP_GlobalRenameEmpty = 'Ignoring ill-formed application of `rename_let`'
CODE_GlobalRenameExtern = 374
FLAGS_GlobalRenameExtern = --codegen C
EGREP_GlobalRenameExtern = "custard_extern" "already specifies"
CODE_GlobalRenameImported = 374
FLAGS_GlobalRenameImported = --codegen C \
  --custard_link $(OUTPUT_DIR)/GlobalRenameIface.cui
EGREP_GlobalRenameImported = "InterfaceStep" "Two declarations cannot share one C name"

REJECT_TESTS += GlobalRenameMain GlobalRenameTag GlobalRenameCppKeyword
CODE_GlobalRenameMain = 374
FLAGS_GlobalRenameMain = --codegen C
EGREP_GlobalRenameMain = "available C/C++ identifier"
CODE_GlobalRenameCppKeyword = 374
FLAGS_GlobalRenameCppKeyword = --codegen C
EGREP_GlobalRenameCppKeyword = "available C/C++ identifier"
CODE_GlobalRenameTag = 374
FLAGS_GlobalRenameTag = --codegen C --custard_entry_module GlobalRenameTag
EGREP_GlobalRenameTag = "GLOBALRENAMETAG_TAG" "Two declarations cannot share one C name"

# Section 6: the direct-to-C backend has no representation for an unbounded
# Prims.int, and none for a closure.  Both must be diagnosed, not mistranslated.
# Sections 31.2 and 31.3.  Round 35 twice reported error 368 as unactionable:
# it named a declaration and nothing else.  [Prims.list] here is left
# polymorphic because [FStar.List.Tot.Base] is realized by hand in OCaml, so
# rule 4 of section 5.0.1 froze it -- which is a decision with a culprit, not
# the bug the old message claimed.  The chain is what says which use of it
# survived; on a 100 s CDDL run that is the whole difference.
C_TESTS += Export
FLAGS_Export += --custard_entry Export.widget_add
FLAGS_Export += --custard_entry Export.widget_double
FLAGS_Export += --custard_entry Export.widget_id
FLAGS_Export += --custard_entry Export.widget_kind
FLAGS_Export += --custard_entry Export.widget_make
FLAGS_Export += --custard_c_no_prefix Export
# The three roots are emitted unqualified, and declared in the header.
CGREP_Export += "uint32_t widget_add("
CGREP_Export += "uint32_t widget_double("
CGREP_Export += "uint32_t widget_id("
CGREP_Export += "extern \"C\" {"
# The qualified spellings are gone, the unnamed helper keeps its own and
# stays static, and the specialization keeps its section 30.15 hint: the
# option renames the public surface and nothing else.
CGREP_Export += "typedef struct widget_s"
CGREP_Export += "WLARGE"
CNOGREP_Export += "Export_widget_add"
CNOGREP_Export += "Export_wkind"
CGREP_Export += "static uint32_t Export_helper("
CGREP_Export += "static uint32_t Export_countdown__"

# Section 100.  The other side of ListC: an external whose signature names a
# specialization Custard can perfectly well emit, which is the shape a C
# boundary in a real program has.  The link is the assertion -- the stub is
# written against the generated struct, so a change to its layout or to the
# name breaks the build rather than passing quietly.
# [--custard_entry_module] roots a module's externals too: the program calls
# [used] and never mentions [unused], and both are declared, because what an
# entry module offers is its interface.  The stub defines both, so the link
# is the assertion for the first and the grep for the second.
C_TESTS += EntryRoots
FLAGS_EntryRoots = --custard_entry_module EntryRootsLib
CEXTRA_EntryRoots = EntryRoots_stubs.c
CGREP_EntryRoots += "EntryRootsLib_unused"

C_TESTS += ExternOpt
CEXTRA_ExternOpt = ExternOpt_stubs.c
CGREP_ExternOpt += "struct FStar_Pervasives_Native_option__listener_s {"
CGREP_ExternOpt += "externopt_listener_t Some;"
CGREP_ExternOpt += "extern FStar_Pervasives_Native_option__listener ExternOpt_listen(uint32_t);"
CGREP_ExternOpt += "extern uint32_t ExternOpt_close(FStar_Pervasives_Native_option__listener);"
# The external type itself is still the target's: no definition, no clone.
CNOGREP_ExternOpt += "ExternOpt_listener"

# Section 104.  The projection form of the eta law.  [reset_perm] and
# [tagged_reset] are record updates whose written field is ghost, so erasure
# leaves a record built entirely out of its own argument's fields; both must
# collapse to the identity.  [swap] is the permutation that shares their shape
# and must *not* collapse, and [bump] is the partial update that stays partial
# because the field it writes survives erasure.
# [reset_perm] and [tagged_reset] are named as entries so that section 105.1,
# which inlines an identity function away, leaves their definitions standing
# -- what section 104 made of them is the thing under test, and an entry is
# the one declaration whose body has to survive having no call sites left.
C_TESTS += RecUpd
FLAGS_RecUpd += --custard_entry RecUpd.reset_perm --custard_entry RecUpd.tagged_reset
CGREP_RecUpd += "return c;"
CGREP_RecUpd += ".p_a = c.p_b"
CGREP_RecUpd += ".p_b = (c.p_b + 1)"
CNOGREP_RecUpd += ".s_type = c.s_type"
CNOGREP_RecUpd += ".t_tag = c.t_tag"
# [retuple] is the tuple form, reached by the other road: [depat] turns the
# pattern into projections before [simpl] ever sees it.
CNOGREP_RecUpd += "._1 = c._1"

# Section 105.  The dispatcher over section 104's identity functions.
# [reset] is the catch-all form and [reset_all] the exhaustive-by-coverage
# one; both are the identity.  [swap2] is the same shape one level up and is
# a permutation, and [bump_int] has one branch that is not a rebuild --
# neither may collapse, and both would fail silently.
C_TESTS += RecDisp
CPAIR_RecDisp += "RecDisp_reset(RecDisp_raw c) {@  return c;"
CPAIR_RecDisp += "RecDisp_reset_all(RecDisp_raw c) {@  return c;"
# Section 105.1 removed the calls, and [dce] then removed the functions.
CNOGREP_RecDisp += "RecDisp_str_reset"
CNOGREP_RecDisp += "RecDisp_arr_reset"
# The two that must survive, and would fail silently if they did not.
CGREP_RecDisp += ".tag = RECDISP_R, .val = { .R = c.val.L } }"
CGREP_RecDisp += ".Int = (c.val.Int + 1) }"

# Section 107.  C's [==] is defined on scalars and pointers; F*'s equality is
# defined at every inductive.  One generated comparison per type compared,
# tag first and then the payload of that tag.
C_TESTS += VariantEq
CGREP_VariantEq += "static bool VariantEq_kind__eq(VariantEq_kind a, VariantEq_kind b) {"
CPAIR_VariantEq += "  if (a.tag != b.tag) return false;@  switch (a.tag) {"
CGREP_VariantEq += "    case VARIANTEQ_UNKNOWN: return (a.val.Unknown == b.val.Unknown);"
CGREP_VariantEq += "  return (a.p_a == b.p_a) && (a.p_b == b.p_b);"
CGREP_VariantEq += "  return (a._1 == b._1) && (a._2 == b._2);"
CGREP_VariantEq += "  return (VariantEq_kind__eq((VariantEq_kind){ .tag = VARIANTEQ_KNOWN }, x));"
# The enum stays a scalar, and its comparison stays [==].
CNOGREP_VariantEq += "VariantEq_flag__eq"
CGREP_VariantEq += "  return (x == y);"

# Section 102.2.  --custard_c_no_prefix now covers assume vals: an external's
# name is the symbol the linker resolves, which is this unit's interface in
# the only sense the option cares about.  A [@@custard_extern] name wins, and
# the greps are both halves of that -- the renamed one and the untouched one.
C_TESTS += NoPrefixX
FLAGS_NoPrefixX += --custard_c_no_prefix NoPrefixX
CEXTRA_NoPrefixX = NoPrefixX_stubs.c
CGREP_NoPrefixX += "extern uint32_t ticket(uint32_t);"
CGREP_NoPrefixX += "extern uint32_t noprefixx_fixed(uint32_t);"
CNOGREP_NoPrefixX += "NoPrefixX_ticket"
CNOGREP_NoPrefixX += "NoPrefixX_fixed"
# The entry point is not renamed: it is the generated [main]'s callee, not a
# definition the unit exports, which is what keeps the option off it.
CGREP_NoPrefixX += "NoPrefixX_main(void)"

REJECT_TESTS += MonoExtern
CODE_MonoExtern = 376
FLAGS_MonoExtern += --codegen C
FLAGS_MonoExtern += --custard_entry MonoExtern.go
EGREP_MonoExtern += "is monomorphized, but"
EGREP_MonoExtern += "external has no body, so the argument would be discarded"

REJECT_TESTS += ExistAdvice
CODE_ExistAdvice = 364
FLAGS_ExistAdvice += --codegen C
FLAGS_ExistAdvice += --custard_entry ExistAdvice.go
# The advice names the field and says no annotation helps -- it does not tell
# the reader to write one, which is what it used to do.
EGREP_ExistAdvice += "There is no annotation on binder 0 to drop"
EGREP_ExistAdvice += "type stores a Type0 in the field ty of"
EGREP_ExistAdvice += "no annotation changes that"

C_TESTS += StoredType
# The stored Type0 is erased and the record collapses to its one field.
CGREP_StoredType += "static uint32_t StoredType_go(uint32_t d)"
CNOGREP_StoredType += "StoredType_desc"

# Section 33.1.  A definition whose body is a lambda is the same function as
# one that names the lambda's binder itself, so it compiles rather than being
# rejected as a captured closure -- and its callers stay saturated.
C_TESTS += CLamDef
CGREP_CLamDef += "static uint32_t CLamDef_go(uint32_t k, uint32_t x)"
# Section 96: [go2] is one link further along the chain and takes [go]'s name
# for the binder it invents, which [go] in turn took from [ap]'s lambda.
CGREP_CLamDef += "static uint32_t CLamDef_go2(uint32_t k, uint32_t x)"
CNOGREP_CLamDef += "CLamDef_go(uint32_t k)"

# Section 33.4.  The existential reached through a field rather than through
# a monomorphized binder: error 368, and it now names the cause instead of
# asking for a bug report about a correct rejection.
REJECT_TESTS += ExistChain
CODE_ExistChain = 368
FLAGS_ExistChain += --codegen C
EGREP_ExistChain += "is an existential package, not an instance of a"
EGREP_ExistChain += "stores the type ty"
EGREP_ExistChain += "it is not a Custard"
# The advice this replaces: a correctly rejected type must not be reported as
# a compiler bug.
NOEGREP_ExistChain += "please report it"

# Section 34.2: a recognized attribute in an unrecognized position.  Each of
# these four is an attribute Custard does read -- just never where it is
# written -- so without the report the author has configured nothing and has
# no way to tell.  The test is the diagnostic; the program itself is fine.
REJECT_TESTS += AttrPos
REJECT_TESTS += DeclareInCHeaderInvalid
CODE_DeclareInCHeaderInvalid = 371
FLAGS_DeclareInCHeaderInvalid += --codegen C
FLAGS_DeclareInCHeaderInvalid += --custard_entry DeclareInCHeaderInvalid.abstract_type
EGREP_DeclareInCHeaderInvalid += "custard_declare_in_c_header"
EGREP_DeclareInCHeaderInvalid += "DeclareInCHeaderInvalid.definition"
EGREP_DeclareInCHeaderInvalid += "DeclareInCHeaderInvalid.value"
EGREP_DeclareInCHeaderInvalid += "DeclareInCHeaderInvalid.abstract_type"
EGREP_DeclareInCHeaderInvalid += "DeclareInCHeaderInvalid.supplied"
EGREP_DeclareInCHeaderInvalid += "parameter x of" "DeclareInCHeaderInvalid.binder"
EGREP_DeclareInCHeaderInvalid += "prototype is supplied by an external header"
CODE_AttrPos = 371
FLAGS_AttrPos += --codegen C
EGREP_AttrPos += "custard_opaque\] on the field contents of AttrPos.Box"
EGREP_AttrPos += "custard_compile_time\] on the parameter k of AttrPos.scale"
EGREP_AttrPos += "custard_inline_field\] on the declaration AttrPos.width"
EGREP_AttrPos += "custard_c_header\] on the declaration AttrPos.height"
EGREP_AttrPos += "PpxDerivingYoJson\] on AttrPos.depth"
EGREP_AttrPos += "never off a value, so"
EGREP_AttrPos += "never off a binder, so"
EGREP_AttrPos += "has no .@@custard_extern"

# Section 35.1: a public definition whose signature names a specialization.
# The extraction succeeds and the C is correct; what is wrong without the
# report is that the consumer cannot tell which of the names in the header
# they may depend on.
REJECT_TESTS += ExportGen
CODE_ExportGen = 377
FLAGS_ExportGen += --codegen C
FLAGS_ExportGen += --custard_entry ExportGen.mk --custard_entry ExportGen.get
FLAGS_ExportGen += --custard_c_no_prefix ExportGen
EGREP_ExportGen += "ExportGen_cell__uint32. is part of this unit's interface"
EGREP_ExportGen += "ExportGen.get has it in its signature"
EGREP_ExportGen += "custard_c_no_prefix does not rename specializations"
EGREP_ExportGen += "typedef it once, in"

REJECT_TESTS += ColB
CODE_ColB = 374
FLAGS_ColB += --codegen C
FLAGS_ColB += --custard_entry ColA.f --custard_entry ColB.f
FLAGS_ColB += --custard_c_no_prefix ColA --custard_c_no_prefix ColB
EGREP_ColB += "would name both"
EGREP_ColB += "cannot share one external name"

REJECT_TESTS += WideChain
CODE_WideChain = 364
# The clip marker: the chain printed a bounded prefix and said how much it
# dropped, rather than the whole key.  The blanket size cap below is the
# other half, and is what would have caught round 37's 6 MB block.
EGREP_WideChain += "chars)"
REJECT_TESTS += ListC
CODE_ListC = 368
FLAGS_ListC = --codegen C
# Section 100.  The rejection used to be the frozen-type one: [isEmpty] is
# realized, so rule 4 held [list] polymorphic and the backend never saw it.
# Now the type is cloned like any other and rejected for the honest reason,
# which is that a cons list is a recursive datatype.  The last two greps are
# the part that had to be added back: "use a pointer for the recursive field"
# is not advice anyone can act on for [Prims.list], so the rejection also
# names the declaration that put it in front of the backend.
EGREP_ListC += "recursive datatype Prims.list"
EGREP_ListC += "FStar.List.Tot.Base.isEmpty"
EGREP_ListC += "is realized outside this program"
EGREP_ListC += "Reached through:"
EGREP_ListC += "ListC.main"
REJECT_TESTS += CNoInt
REJECT_TESTS += CNoClosure
REJECT_TESTS += CLamField
REJECT_TESTS += CPartialCall
FLAGS_CNoInt     = --codegen C
FLAGS_CNoClosure = --codegen C
FLAGS_CLamField  = --codegen C
FLAGS_CPartialCall = --codegen C
CODE_CNoInt      = 368
CODE_CNoClosure  = 368
CODE_CLamField   = 368
CODE_CPartialCall = 368
CODE_MonoPoly    = 364
CODE_MonoPartial = 364
CODE_MonoFuel    = 365
CODE_NormBudget  = 373
CODE_WarnAny     = 367
# Section 30.4: [@@monomorphize] on a constructor field is read by nothing, and
# saying so is the whole point -- error 364's advice sends readers here.  The
# 368 is section 30.3's existential record, which is what makes anyone try it.
# Section 30.10.  An unkept [@@custard_compile_time] promise names the
# definition and the offending argument, rather than falling back to compiling
# a [list char] into C.
REJECT_TESTS += CompileTimeBad
FLAGS_CompileTimeBad = --codegen C --custard_entry CompileTimeBad.use
CODE_CompileTimeBad  = 372
EGREP_CompileTimeBad = "depends on a runtime value"

REJECT_TESTS += FieldAttr
# The program itself extracts (rule 4b of section 30.9 makes the bundle binder
# Mono, so nothing is left over); the warning is the whole test, so it is
# promoted to an error rather than looked for in passing output.
FLAGS_FieldAttr = --codegen C \
                  --warn_error @371
CODE_FieldAttr  = 371
EGREP_FieldAttr = "on the field pimpl_type"

# Section 34 and section 64: the Custard rule tests need a plugin built and
# loaded, so they are a subdirectory with a makefile of their own.  They were
# `make custard-plugin' until stagec/ went away.
SUBDIRS += plugin

include $(FSTAR_ROOT)/mk/test.mk

all: $(OUTPUT_DIR)/hoist-locals.checked
$(OUTPUT_DIR)/hoist-locals.checked: $(addprefix $(CACHE_DIR)/, HoistLocals.fst.checked RefBind.fst.checked CShortCircuit.fst.checked) $(FSTAR_EXE) hoistlocals.py HoistLocals_stubs.h RefBind_stubs.h
	$(Q)CC="$(CC)" CXX="$(CXX)" python3 hoistlocals.py $(OUTPUT_DIR)/hoist-locals -- $(FSTAR)
	$(Q)touch $@

all: $(OUTPUT_DIR)/early-return.checked
$(OUTPUT_DIR)/early-return.checked: $(addprefix $(CACHE_DIR)/, EarlyReturn.fst.checked EarlyReturnLate.fst.checked) $(FSTAR_EXE) earlyreturn.py EarlyReturn_stubs.h
	$(Q)CC="$(CC)" CXX="$(CXX)" python3 earlyreturn.py $(OUTPUT_DIR)/early-return -- $(FSTAR)
	$(Q)touch $@

all: $(OUTPUT_DIR)/init-locals.checked
$(OUTPUT_DIR)/init-locals.checked: $(addprefix $(CACHE_DIR)/, InitLocals.fst.checked HoistLocals.fst.checked) $(FSTAR_EXE) initlocals.py HoistLocals_stubs.h
	$(Q)CC="$(CC)" CXX="$(CXX)" python3 initlocals.py $(OUTPUT_DIR)/init-locals -- $(FSTAR)
	$(Q)touch $@

all: $(OUTPUT_DIR)/static-header.checked
$(OUTPUT_DIR)/static-header.checked: $(addprefix $(CACHE_DIR)/, StaticHeader.fst.checked StaticHeaderOther.fst.checked StaticHeaderCompare.fst.checked StaticHeaderApp.fst.checked StaticHeaderReject.fst.checked StaticHeaderReuse.fst.checked StaticHeader_hidden.fst.checked StaticHeaderReuseApp.fst.checked) $(FSTAR_EXE) staticheader.py StaticHeader_stubs.h StaticHeader_stubs.c StaticHeader_user.c StaticHeader_user.cpp
	@mkdir -p $(OUTPUT_DIR)
	$(Q)CC="$(CC)" CXX="$(CXX)" python3 staticheader.py $(OUTPUT_DIR)/static-header -- $(FSTAR)
	$(Q)touch $@

# Section 6.4.  NoBanner's F# leg writes a support library and a project
# beside the module, and FSNOGREP only looks at the module.
all: $(OUTPUT_DIR)/NoBanner.fsnobanner
$(OUTPUT_DIR)/NoBanner.fsnobanner: $(OUTPUT_DIR)/NoBanner.fsout
	$(Q)! grep -lF -- "Generated by" $(addprefix $(OUTPUT_DIR)/fs/NoBanner/, \
	  NoBanner.fs FStarCustard.fs NoBanner.fsproj) \
	  || { echo "ERROR: NoBanner F# output has a banner"; exit 1; }
	$(Q)touch $@

# Section 62.1.  Finding karamel by name on the PATH is what a dev tree
# happens to allow and what CI does not: CI never installs krml onto the
# PATH, it passes KRML_EXE= on the command line.  The recipes below used a
# bare `krml`, so the karamel legs skipped silently in CI while passing
# here -- and the Rust leg, gated on rustc alone, ran anyway and died with
# "krml: not found".  Discovery is now by path first and PATH last, the
# same order tests/extraction/backends already used, and every recipe and
# every guard goes through the result rather than through the name.
KRML_CANDIDATES := $(KRML_EXE) $(dir $(FSTAR_EXE))krml $(FSTAR_ROOT)/karamel/out/bin/krml
KRML_FOUND      := $(firstword $(wildcard $(KRML_CANDIDATES)) $(shell command -v krml 2>/dev/null))
ifneq ($(KRML_FOUND),)
  override KRML_EXE := $(KRML_FOUND)
endif

# --custard_warn_any escalated to an error (section 5.6): no declaration in the
# corpus may lose the representation of a value.  This is what keeps the "no
# surviving ECast, no surviving TAny" measurement of section 5.4 true.
WARN_ANY = --custard_warn_any --warn_error @367

# Section 49.6.  Every rule below that runs $(FSTAR) also depends on the
# binary.  Without it, `make` here after rebuilding the compiler re-uses
# yesterday's _output/ and reports on a compiler that no longer exists -- a
# reviewer "reproduced" a bug this way against a build that had already fixed
# it.  A checked file is protected by F*'s own cache versioning; a generated
# .c or .krml is not protected by anything.

# Override the default OCaml extraction rule from test.mk: we drive the Custard
# pipeline instead, which is whole-program and hence keyed on an entry point.
$(OUTPUT_DIR)/%.ml:
	$(call msg, "CUSTARD", $(basename $(notdir $@)))
	$(FSTAR) --codegen OCaml $(WARN_ANY) $(FLAGS_$*) --custard_main $*.main $< -o $@
	$(Q)for p in $(GREP_$*); do \
	  grep -q -- "$$p" $@ \
	    || { echo "ERROR: $* output is missing $$p"; exit 1; }; done
	$(Q)for p in $(NOGREP_$*); do \
	  grep -q -- "$$p" $@ \
	    && { echo "ERROR: $* output should not contain $$p"; exit 1; }; done; true

# Section 122.  The F# leg.  Extraction writes three files -- the module, the
# support library and the project -- into a directory of the test's own, since
# the project names the two sources and a shared directory would give every
# test every other test's entry point.
$(OUTPUT_DIR)/%.fsout: $(CACHE_DIR)/%.fst.checked $(FSTAR_EXE)
	$(call msg, "CUSTARD-FS", $(basename $(notdir $@)))
	@mkdir -p $(OUTPUT_DIR)/fs/$*
	$(Q)$(FSTAR) --codegen FSharp $(WARN_ANY) $(FLAGS_$*) \
	  --custard_main $*.main $*.fst \
	  -o $(OUTPUT_DIR)/fs/$*/$*.fs
	$(Q)for p in $(FSGREP_$*); do \
	  grep -qF -- "$$p" $(OUTPUT_DIR)/fs/$*/$*.fs \
	    || { echo "ERROR: $* F# output is missing $$p"; exit 1; }; done
	$(Q)for p in $(FSNOGREP_$*); do \
	  grep -qF -- "$$p" $(OUTPUT_DIR)/fs/$*/$*.fs \
	    && { echo "ERROR: $* F# output should not contain $$p"; exit 1; }; \
	  done; true
	@# Section 122.2.  Warning 58 is F#'s indentation warning and is left on
	@# deliberately, as is 20, which catches a dropped non-unit result.  A
	@# backend whose whole layout problem is columns has to be checked by
	@# something that knows where the columns are.
	$(Q)touch $@

$(OUTPUT_DIR)/%.fsran: $(OUTPUT_DIR)/%.fsout
	$(call msg, "RUN-FS", $(basename $(notdir $@)))
	$(Q)cd $(OUTPUT_DIR)/fs/$* && \
	  DOTNET_CLI_TELEMETRY_OPTOUT=1 DOTNET_NOLOGO=1 \
	  $(DOTNET) build -c Release -v quiet --nologo >build.log 2>&1 \
	    || { echo "ERROR: $* does not compile as F#"; cat build.log; exit 1; }
	$(Q)cd $(OUTPUT_DIR)/fs/$* && DOTNET_NOLOGO=1 \
	  $(DOTNET) bin/Release/net10.0/$*.dll
	$(Q)touch $@

# The F# counterpart of [%.rejected]: same shape, different backend.  It is a
# separate rule rather than a flag on that one because a test is registered by
# the suffix its list asks for, and a program that the OCaml backend accepts
# and this one refuses has to be able to say so without also claiming the
# OCaml backend refuses it.
$(OUTPUT_DIR)/%.fsrejected: $(CACHE_DIR)/%.fst.checked $(FSTAR_EXE)
	$(call msg, "REJECT-FS", $(basename $(notdir $@)))
	@mkdir -p $(OUTPUT_DIR)/fs/$*
	$(Q)$(FSTAR) --message_format human --codegen FSharp $(WARN_ANY) \
	  $(FLAGS_$*) --custard_main $*.main $*.fst \
	  -o $(OUTPUT_DIR)/fs/$*/$*.fs >$(OUTPUT_DIR)/$*.fserr 2>&1 || true
	$(Q)grep -qE "(Error|Warning) $(CODE_$*)" $(OUTPUT_DIR)/$*.fserr \
	  || { echo "ERROR: expected diagnostic $(CODE_$*) from $*"; \
	       cat $(OUTPUT_DIR)/$*.fserr; false; }
	$(Q)for p in $(EGREP_$*); do \
	  grep -q -- "$$p" $(OUTPUT_DIR)/$*.fserr \
	    || { echo "ERROR: $* diagnostic is missing $$p"; \
	         cat $(OUTPUT_DIR)/$*.fserr; exit 1; }; done; true
	$(Q)touch $@

$(OUTPUT_DIR)/%.rejected: $(CACHE_DIR)/%.fst.checked $(FSTAR_EXE)
	$(call msg, "REJECT", $(basename $(notdir $@)))
	@mkdir -p $(OUTPUT_DIR)
	$(Q)$(FSTAR) --message_format human --codegen OCaml $(WARN_ANY) $(FLAGS_$*) \
	  --custard_main $*.main $< >$(OUTPUT_DIR)/$*.err 2>&1 || true
	@# Section 30.17: a few of these are warnings rather than errors -- the
	@# product is the diagnostic either way, and which one it is is exactly
	@# what the test is pinning.
	$(Q)grep -qE "(Error|Warning) $(CODE_$*)" $(OUTPUT_DIR)/$*.err \
	  || { echo "ERROR: expected diagnostic $(CODE_$*) from $*"; cat $(OUTPUT_DIR)/$*.err; false; }
	@# A diagnostic is the product here, so a test may also pin what it says.
	$(Q)for p in $(EGREP_$*); do \
	  grep -q -- "$$p" $(OUTPUT_DIR)/$*.err \
	    || { echo "ERROR: $* diagnostic is missing $$p"; \
	         cat $(OUTPUT_DIR)/$*.err; exit 1; }; done
	@# Section 33.4.  And what it must *not* say.  A wrong explanation is
	@# worse than none -- "please report a Custard bug" about a correct
	@# rejection sends a reader to write an issue instead of a fix -- so a
	@# replaced sentence has to be pinned as absent, or nothing notices it
	@# coming back.
	$(Q)for p in $(NOEGREP_$*); do \
	  grep -q -- "$$p" $(OUTPUT_DIR)/$*.err \
	    && { echo "ERROR: $* diagnostic should not contain $$p"; \
	         cat $(OUTPUT_DIR)/$*.err; exit 1; }; done; true
	@# Section 32.1.  No diagnostic has a reason to be large.  A chain entry
	@# is a specialization key and a key is a term, so an unbounded one is
	@# always one term away; round 37 met a 6,426,280-byte error block.
	$(Q)test `wc -c < $(OUTPUT_DIR)/$*.err` -lt 100000 \
	  || { echo "ERROR: $* diagnostic is `wc -c < $(OUTPUT_DIR)/$*.err` bytes"; exit 1; }
	$(Q)touch $@

$(OUTPUT_DIR)/%.roots: $(CACHE_DIR)/%.fst.checked $(FSTAR_EXE)
	$(call msg, "ROOTS", $(basename $(notdir $@)))
	@mkdir -p $(OUTPUT_DIR)
	$(Q)$(FSTAR) --codegen OCaml $(WARN_ANY) $(FLAGS_$*) \
	  $(foreach r,$(ROOTS_$*),--custard_entry $*.$(r)) \
	  $(patsubst %,%.fst,$*) -o $(OUTPUT_DIR)/$*.ml
	$(Q)for p in $(GREP_$*); do \
	  grep -q -- "$$p" $(OUTPUT_DIR)/$*.ml \
	    || { echo "ERROR: $* output is missing $$p"; exit 1; }; done
	$(Q)for p in $(NOGREP_$*); do \
	  grep -q -- "$$p" $(OUTPUT_DIR)/$*.ml \
	    && { echo "ERROR: $* output should not contain $$p"; exit 1; }; done; true
	$(Q)touch $@

$(OUTPUT_DIR)/%.krml:
	$(call msg, "CUSTARD-KRML", $(basename $(notdir $@)))
	$(FSTAR) --codegen KrmlC $(WARN_ANY) $(FLAGS_$*) \
	  --custard_main $*.main $< -o $@

# Section 50.2.  A construct that karamel holds but karamel's *Rust* backend
# cannot emit has to be refused by Custard, because karamel does not refuse
# it -- it crashes, mid-translation, with no output file and a message naming
# a krmllib symbol.  So this leg pins a diagnostic and not an artifact.
$(OUTPUT_DIR)/%.rustrejected: $(CACHE_DIR)/%.fst.checked $(FSTAR_EXE)
	$(call msg, "REJECT-RUST", $(basename $(notdir $@)))
	@mkdir -p $(OUTPUT_DIR)
	$(Q)$(FSTAR) --message_format human --codegen KrmlRust $(WARN_ANY) \
	  $(FLAGS_$*) --custard_main $*.main $< \
	  -o $(OUTPUT_DIR)/$*.rs >$(OUTPUT_DIR)/$*.rerr 2>&1 || true
	$(Q)grep -qE "(Error|Warning) $(CODE_$*)" $(OUTPUT_DIR)/$*.rerr \
	  || { echo "ERROR: expected diagnostic $(CODE_$*) from $* on KrmlRust"; \
	       cat $(OUTPUT_DIR)/$*.rerr; false; }
	$(Q)for p in $(EGREP_$*); do \
	  grep -q -- "$$p" $(OUTPUT_DIR)/$*.rerr \
	    || { echo "ERROR: $* diagnostic is missing $$p"; \
	         cat $(OUTPUT_DIR)/$*.rerr; exit 1; }; done
	$(Q)for p in $(NOEGREP_$*); do \
	  grep -q -- "$$p" $(OUTPUT_DIR)/$*.rerr \
	    && { echo "ERROR: $* diagnostic should not contain $$p"; \
	         cat $(OUTPUT_DIR)/$*.rerr; exit 1; }; done; true
	@# Custard refused, so karamel was never handed the module and no .rs
	@# may exist.  A crash produced none either, which is why the file's
	@# absence is not on its own the property being checked.
	$(Q)test ! -e $(OUTPUT_DIR)/$*.rs \
	  || { echo "ERROR: $* wrote a .rs despite being refused"; exit 1; }
	$(Q)touch $@

# Section 54.1.  The Rust *output* leg, which this directory did not have.
#
# Before this, [KrmlRust] occurred in exactly one rule -- [%.rustrejected] --
# which asserts a diagnostic code.  Nothing produced or checked Rust output,
# so the KrmlRust leg could observe only refusals: a coverage region section
# 52.2 did not name, below the backend split with two targets and one of them
# write-only.  Three [PrintKrml] behaviours sat there, each with a KrmlC test
# and nothing on the other side.
#
# Two things this rule has to do that the C one does not.
#
#  * [krml -backend rust] exits 0 after printing "N total errors" and still
#    writes a .rs, so the exit status says nothing.  A declaration can fail to
#    translate, be omitted from the crate, and still be *used* by code that
#    did translate.  The log is grepped, and that is what makes the leg
#    trustworthy rather than decorative.
#  * [C._zero_for_deref] is a karamel-internal name its Rust backend cannot
#    translate, and it appears whatever the input, so every run would report
#    one error without [-drop C].  The flag is deprecated and the replacement
#    ([-bundle] plus reachability) does not eliminate it, so the warning is
#    filtered rather than avoided.
#
# Rust's [main] may not return [i32], so the crate is compiled as a module
# under a two-line driver.  Running it is the point: section 43.1's octal bug
# was karamel reading [017] back as seventeen, which no grep for a spelling
# would have caught, and the same is true here.
# karamel dispatches on the file extension, so the Rust intermediate has to
# be a .krml too; it goes in its own directory rather than being spelled
# differently, since two pattern rules for one suffix in one directory is
# the collision section 49.6 spent a round on.
$(OUTPUT_DIR)/rust/%.krml: $(CACHE_DIR)/%.fst.checked $(FSTAR_EXE)
	$(call msg, "CUSTARD-RUST", $(basename $(notdir $@)))
	@mkdir -p $(OUTPUT_DIR)/rust
	$(Q)$(FSTAR) --codegen KrmlRust $(WARN_ANY) $(FLAGS_$*) \
	  --custard_main $*.main $< -o $@

$(OUTPUT_DIR)/%.rsran: $(OUTPUT_DIR)/rust/%.krml
	$(call msg, "KRML-RUST", $(basename $(notdir $@)))
	$(Q)rm -rf $(OUTPUT_DIR)/$*_rs && mkdir -p $(OUTPUT_DIR)/$*_rs
	$(Q)$(KRML_EXE) -silent -backend rust -skip-linking -no-prefix $* -drop C \
	  $(KRMLRS_$*) -tmpdir $(OUTPUT_DIR)/$*_rs $< \
	  > $(OUTPUT_DIR)/$*.rslog 2>&1 || true
	@# The exit status is 0 either way, so this is the only report there is.
	$(Q)grep -q "total errors" $(OUTPUT_DIR)/$*.rslog \
	  && { echo "ERROR: krml reported a translation error for $* on Rust"; \
	       cat $(OUTPUT_DIR)/$*.rslog; exit 1; }; true
	$(Q)test -e $(OUTPUT_DIR)/$*_rs/custard.rs \
	  || { echo "ERROR: krml wrote no Rust for $*"; \
	       cat $(OUTPUT_DIR)/$*.rslog; exit 1; }
	$(Q)for p in $(RSGREP_$*); do \
	  grep -qF -- "$$p" $(OUTPUT_DIR)/$*_rs/*.rs \
	    || { echo "ERROR: $* Rust output is missing $$p"; exit 1; }; done
	$(Q)for p in $(RSNOGREP_$*); do \
	  grep -qF -- "$$p" $(OUTPUT_DIR)/$*_rs/*.rs \
	    && { echo "ERROR: $* Rust output should not contain $$p"; exit 1; }; done; true
	$(call msg, "RUSTC", $(basename $(notdir $@)))
	@# karamel spells an unused variable [crate::lowstar::ignore::ignore(x)],
	@# which krmllib's Rust runtime provides; the test crate has to as well.
	$(Q)printf '#[path = "custard.rs"] mod custard;\nmod lowstar { pub mod ignore { pub fn ignore<T>(_: T) {} } }\nfn main() { std::process::exit(custard::main()); }\n' \
	  > $(OUTPUT_DIR)/$*_rs/driver.rs
	@# MAKEFLAGS is cleared because rustc reads it and warns that it cannot
	@# reach make's jobserver, which is noise and not a finding.
	$(Q)cd $(OUTPUT_DIR)/$*_rs && MAKEFLAGS= rustc -O -o $*.rsexe driver.rs
	$(call msg, "RUN", $(basename $(notdir $@)))
	$(Q)$(OUTPUT_DIR)/$*_rs/$*.rsexe
	$(Q)touch $@

# Section 65.  The same leg with [--custard_split] and per-module bundles.
#
# Separate from [.rsran] rather than a flag on it, because what it checks is
# not the same thing.  [.rsran] pins how one declaration is spelled; this pins
# that karamel's *module-level* flags have something to select on, which is a
# property of the file list and not of any declaration in it.  The bundles are
# written the way EverParse writes theirs -- an api module, a pattern, and a
# [rename=] -- because "does -bundle work" and "does -bundle work the way the
# consumer spells it" turned out to be different questions.
#
# Every one of the three failure modes below was reported as, or found while
# fixing, EverParse's round 62:
#
#  * a bundle naming a module that does not exist is *fatal*, and was the
#    original report;
#  * a [rename=] that puts karamel's checker on a path where it re-checks the
#    program is not fatal -- it prints "Cannot re-check", drops the
#    declaration, and exits 0 -- so the log is the only report there is;
#  * and a crate whose modules are all empty would satisfy both of the above.
#
# Hence three separate assertions and then a run.
$(OUTPUT_DIR)/rustsplit/%.krml: $(CACHE_DIR)/%.fst.checked $(FSTAR_EXE)
	$(call msg, "CUSTARD-RUST-SPLIT", $(basename $(notdir $@)))
	@mkdir -p $(OUTPUT_DIR)/rustsplit
	$(Q)$(FSTAR) --codegen KrmlRust $(WARN_ANY) $(FLAGS_$*) --custard_split \
	  --custard_main $*.main $< -o $@

$(OUTPUT_DIR)/%.rssplit: $(OUTPUT_DIR)/rustsplit/%.krml
	$(call msg, "KRML-RUST-SPLIT", $(basename $(notdir $@)))
	$(Q)rm -rf $(OUTPUT_DIR)/$*_rss && mkdir -p $(OUTPUT_DIR)/$*_rss
	$(Q)$(KRML_EXE) -silent -backend rust -skip-linking -drop C \
	  $(KRMLSPLIT_$*) -tmpdir $(OUTPUT_DIR)/$*_rss $< \
	  > $(OUTPUT_DIR)/$*.rsslog 2>&1 || true
	@# Fatal on a bundle naming a module that does not exist, which is what
	@# a single flattened [Custard] module produced for every clause.
	$(Q)grep -q "doesn't exist" $(OUTPUT_DIR)/$*.rsslog \
	  && { echo "ERROR: krml could not find a bundled module for $*"; \
	       cat $(OUTPUT_DIR)/$*.rsslog; exit 1; }; true
	@# Not fatal: krml prints this, drops the declaration and exits 0.
	$(Q)grep -q "Cannot re-check\|total errors" $(OUTPUT_DIR)/$*.rsslog \
	  && { echo "ERROR: krml rejected a declaration for $* on Rust"; \
	       cat $(OUTPUT_DIR)/$*.rsslog; exit 1; }; true
	$(Q)for p in $(RSSGREP_$*); do \
	  grep -qF -- "$$p" $(OUTPUT_DIR)/$*_rss/*.rs \
	    || { echo "ERROR: $* split Rust output is missing $$p"; exit 1; }; done
	$(call msg, "RUSTC", $(basename $(notdir $@)))
	$(Q)printf '$(RSSDRIVER_$*)' > $(OUTPUT_DIR)/$*_rss/driver.rs
	$(Q)cd $(OUTPUT_DIR)/$*_rss && MAKEFLAGS= rustc -O -o $*.rsexe driver.rs
	$(call msg, "RUN", $(basename $(notdir $@)))
	$(Q)$(OUTPUT_DIR)/$*_rss/$*.rsexe
	$(Q)touch $@

# Section 65.  The C leg with [--custard_split]: one karamel file per F*
# module, no bundles, and the assertion is which header a declaration is in.
# Nothing is compiled, because the question is about the file list and not
# about the C.
$(OUTPUT_DIR)/csplit/%.krml: $(CACHE_DIR)/%.fst.checked $(FSTAR_EXE)
	$(call msg, "CUSTARD-C-SPLIT", $(basename $(notdir $@)))
	@mkdir -p $(OUTPUT_DIR)/csplit
	$(Q)$(FSTAR) --codegen KrmlC $(WARN_ANY) $(FLAGS_$*) --custard_split \
	  --custard_main $*.main $< -o $@

$(OUTPUT_DIR)/%.csplit: $(OUTPUT_DIR)/csplit/%.krml
	$(call msg, "KRML-C-SPLIT", $(basename $(notdir $@)))
	$(Q)rm -rf $(OUTPUT_DIR)/$*_cs && mkdir -p $(OUTPUT_DIR)/$*_cs
	$(Q)$(KRML_EXE) -silent -skip-compilation -tmpdir $(OUTPUT_DIR)/$*_cs $<
	@# Each pin is <file>@<text>: the file is the assertion.
	$(Q)for p in $(CSGREP_$*); do \
	  f=$${p%%@*}; t=$${p#*@}; \
	  grep -qF -- "$$t" $(OUTPUT_DIR)/$*_cs/$$f \
	    || { echo "ERROR: $* split C: $$f is missing $$t"; exit 1; }; done
	$(Q)for p in $(CSNOGREP_$*); do \
	  f=$${p%%@*}; t=$${p#*@}; \
	  grep -qF -- "$$t" $(OUTPUT_DIR)/$*_cs/$$f \
	    && { echo "ERROR: $* split C: $$f should not contain $$t"; exit 1; }; \
	  done; true
	$(Q)touch $@

# karamel emits its own compile_flags.txt, which is the only portable way to
# learn where krmllib's headers live.
$(OUTPUT_DIR)/%.cexe: $(OUTPUT_DIR)/%.krml
	$(call msg, "KRML", $(basename $(notdir $@)))
	@# Section 45.3.  The test directory is on the include path because a
	@# [@@custard_c_header] now reaches karamel's output as an #include.
	$(Q)$(KRML_EXE) -silent -skip-linking -no-prefix $* -ccopts "-I$(CURDIR)" \
	  $(KRMLFLAGS_$*) -tmpdir $(OUTPUT_DIR)/$*_c $<
	@# KGREP_<name>: what karamel's C must contain, as CGREP for the direct
	@# backend.
	$(Q)for p in $(KGREP_$*); do \
	  grep -qsF -- "$$p" $(OUTPUT_DIR)/$*_c/Custard.c $(OUTPUT_DIR)/$*_c/Custard.h \
	    || { echo "ERROR: $* karamel output is missing $$p"; exit 1; }; done
	$(call msg, "CC", $(basename $(notdir $@)))
	$(Q)$(CC) $$(tr '\n' ' ' < $(OUTPUT_DIR)/$*_c/compile_flags.txt) \
	  -I$(CURDIR) $(OUTPUT_DIR)/$*_c/Custard.c -o $@

# The direct-to-C backend (section 6): no krmllib, no krml, just a C11
# compiler.  -Werror is part of the test -- an unused variable or a missing
# cast is a bug in the backend, not a style question.
CHECKGROUP := $(CURDIR)/checkgroup.py

$(OUTPUT_DIR)/%.dc: $(CACHE_DIR)/%.fst.checked $(FSTAR_EXE)
	$(call msg, "CUSTARD-C", $(basename $(notdir $@)))
	@mkdir -p $(OUTPUT_DIR)
	$(FSTAR) --codegen C $(WARN_ANY) $(FLAGS_$*) \
	  --custard_main $*.main $*.fst -o $@
	@# The unit is a header and a source (section 24), so the assertions are
	@# over both: a type declaration lives in the header now, and an
	@# assertion that something is *absent* means absent from the unit.
	$(Q)for p in $(CGREP_$*); do \
	  grep -qF -- "$$p" $@ $(basename $@).h \
	    || { echo "ERROR: $* C output is missing $$p"; exit 1; }; done
	$(Q)for p in $(CNOGREP_$*); do \
	  grep -qF -- "$$p" $@ $(basename $@).h \
	    && { echo "ERROR: $* C output should not contain $$p"; exit 1; }; done; true
	@# Section 123.  The two pins above are over the unit, which cannot say
	@# which of the two files something is in -- and for the support blocks
	@# that is the whole question, since the point of emitting one into the
	@# source is that it is not in the header.  These two are the header
	@# alone.
	$(Q)for p in $(CHGREP_$*); do \
	  grep -qF -- "$$p" $(basename $@).h \
	    || { echo "ERROR: $* C header is missing $$p"; exit 1; }; done
	$(Q)for p in $(CHNOGREP_$*); do \
	  grep -qF -- "$$p" $(basename $@).h \
	    && { echo "ERROR: $* C header should not contain $$p"; exit 1; }; \
	  done; true
	@# Section 51.3.  A prologue is emitted on the line before the thing it
	@# decorates, so an assertion about *which* declaration carries one is
	@# an assertion about a pair of adjacent lines.
	$(Q)for p in $(CPAIR_$*); do \
	  a=$${p%%@*}; b=$${p#*@}; \
	  grep -F -A1 -- "$$a" $@ $(basename $@).h | grep -qF -- "$$b" \
	    || { echo "ERROR: $* has no '$$a' immediately before '$$b'"; \
	         exit 1; }; done
	$(Q)for p in $(CNOPAIR_$*); do \
	  a=$${p%%@*}; b=$${p#*@}; \
	  grep -F -A1 -- "$$a" $@ $(basename $@).h | grep -qF -- "$$b" \
	    && { echo "ERROR: $* has a '$$a' immediately before '$$b'"; \
	         exit 1; }; done; true
	@# A [void] function whose body collapsed to nothing is the one empty
	@# block that is not a defect: a root of type [unit -> unit] (section
	@# 73) has no statements left to emit and still has to exist.  The
	@# opening line has to start at column zero to be a definition rather
	@# than a nested block.
	$(Q)awk '/\{$$/ { open = NR; \
	                  void_fn = (/^(static )?void [A-Za-z_]/); next } \
	         /^[ \t]*\}/ && open == NR - 1 && !void_fn { print NR; found = 1 } \
	         { open = 0 } END { exit found }' $@ \
	  || { echo "ERROR: $* C output has an empty block, at the lines above"; \
	       exit 1; }
	@# Section 35.2.  A redundant parenthesis group is a property of the
	@# text and does not need a compiler to see it; clang's own warning is
	@# shape sensitive and misses the ones around a call-comparison.
	$(Q)python3 $(CHECKGROUP) $@ $(basename $@).h

# Second expansion so that [CEXTRA_$*] -- which needs the stem, and so is not
# known when the rule is read -- can be a prerequisite and not just a
# command-line argument: editing the hand-written half must rebuild.  It is
# harmless for the rules below, whose prerequisites contain no [$].
.SECONDEXPANSION:

$(OUTPUT_DIR)/CExternGrouping.dcexe $(OUTPUT_DIR)/CExternGrouping.dcxx: CExternGrouping_stubs.h
$(OUTPUT_DIR)/CExternStmt.dcexe $(OUTPUT_DIR)/CExternStmt.dcxx: CExternStmt_stubs.h
$(OUTPUT_DIR)/CBoolType.dcexe $(OUTPUT_DIR)/CBoolType.dcxx: CBoolType_stubs.h

# [CEXTRA_Name] names hand-written C to link beside the generated unit.
# Every other test that reaches C from outside F* does it with a header of
# [static inline] definitions, which works when the target is a type or a
# function whose name the test itself chose.  It does not work for a
# polymorphic external (section 63.3): the symbols are one per instantiation
# and Custard mangles their names, so there is nothing for an attribute to
# point at, and the realization is what it says it is -- a separate
# translation unit.
$(OUTPUT_DIR)/%.dcexe: $(OUTPUT_DIR)/%.dc $(OUTPUT_DIR)/%.dcxx $$(CEXTRA_$$*)
	$(call msg, "CC", $(basename $(notdir $@)))
	$(Q)$(CC) -std=c11 -Wall -Wextra -Werror -I$(CURDIR) -I$(OUTPUT_DIR) -x c $< $(CEXTRA_$*) -o $@

all: $(OUTPUT_DIR)/DeclareInCHeader.header-linked
$(OUTPUT_DIR)/DeclareInCHeader.header-linked: $(OUTPUT_DIR)/DeclareInCHeader.dcexe DeclareInCHeader_client.cpp DeclareInCHeader_stubs.c
	$(Q)grep -q '^extern uint32_t DeclareInCHeader_private_hook(uint32_t);' $(OUTPUT_DIR)/DeclareInCHeader.dc
	$(Q)test "$$(grep -c '^extern .*;' $(OUTPUT_DIR)/DeclareInCHeader.dc)" = 1
	$(Q)test "$$(grep -c '^extern uint32_t header_named(uint32_t);' $(OUTPUT_DIR)/DeclareInCHeader.h)" = 1
	$(Q)$(CC) -std=c11 -Wall -Wextra -Werror -Dmain=declare_header_generated_main \
	  -x c -c $(OUTPUT_DIR)/DeclareInCHeader.dc -o $(OUTPUT_DIR)/DeclareInCHeader.generated.o
	$(Q)$(CC) -std=c11 -Wall -Wextra -Werror -I$(OUTPUT_DIR) \
	  -c DeclareInCHeader_stubs.c -o $(OUTPUT_DIR)/DeclareInCHeader.stubs.o
	$(Q)$(CXX) -std=c++17 -Wall -Wextra -Werror -I$(OUTPUT_DIR) DeclareInCHeader_client.cpp \
	  $(OUTPUT_DIR)/DeclareInCHeader.generated.o $(OUTPUT_DIR)/DeclareInCHeader.stubs.o \
	  -o $(OUTPUT_DIR)/DeclareInCHeader.client
	$(Q)$(OUTPUT_DIR)/DeclareInCHeader.dcexe
	$(Q)$(OUTPUT_DIR)/DeclareInCHeader.client
	$(Q)touch $@

# Section 47.1.  Every generated unit is also compiled as C++.
#
# Not because Custard targets C++, but because CUDA is C++ and a generated
# header is meant to be included by a consumer.  The two languages disagree
# about a construct Custard emitted everywhere: enumerators of an enum nested
# in a struct have *file* scope in C and *class* scope in C++, so every tagged
# union compiled clean as C11 and was unusable from nvcc.  Nothing in a C-only
# test suite could see that, and clang's `-Weverything' over the same files
# reported nothing, because as C the code was correct.
#
# -fsyntax-only: the object file is the C compiler's job above.  What this leg
# is for is the front end -- scope, name lookup, and the implicit conversions
# C++ does not have.
$(OUTPUT_DIR)/%.dcxx: $(OUTPUT_DIR)/%.dc
	$(call msg, "CXX", $(basename $(notdir $@)))
	$(Q)$(CXX) -std=c++17 -Wall -Werror -I$(CURDIR) -fsyntax-only -x c++ $<
	$(Q)touch $@

# Section 70.2.  A reference binding is C++, not C, so a test whose whole
# point is one cannot go through the C leg above.  [CXX_TESTS] runs the same
# generated .c through the C++ compiler and then runs it; the .dc rule and
# all of its greps are shared, so only the compile-and-link half differs.
$(OUTPUT_DIR)/%.dcxxexe: $(OUTPUT_DIR)/%.dc $$(CEXTRA_$$*)
	$(call msg, "CXX", $(basename $(notdir $@)))
	$(Q)$(CXX) -std=c++17 -Wall -Wextra -Werror -I$(CURDIR) -I$(OUTPUT_DIR) -x c++ $< $(CEXTRA_$*) -o $@

$(OUTPUT_DIR)/%.dcxxran: $(OUTPUT_DIR)/%.dcxxexe
	$(call msg, "RUN-CXX", $(basename $(notdir $@)))
	$(Q)$<
	$(Q)touch $@

$(OUTPUT_DIR)/%.dcran: $(OUTPUT_DIR)/%.dcexe
	$(call msg, "RUN-C", $(basename $(notdir $@)))
	$(Q)$<
	$(Q)touch $@

# A directory of its own: a unit's header is named after the module, and the
# direct-C leg writes one of the same name for the same test.
CHERRY_DIR = $(OUTPUT_DIR)/cherry

$(CHERRY_DIR)/%.chc: $(CACHE_DIR)/%.fst.checked $(FSTAR_EXE)
	$(call msg, "CHERRY", $(basename $(notdir $@)))
	@mkdir -p $(CHERRY_DIR)
	$(FSTAR) $(WARN_ANY) $(FLAGS_$*) --codegen Cherry \
	  --custard_main $*.main $*.fst -o $@

# The runtime (cherry.h and the slow paths in cherry.c) is not generated; it
# is the one F* installs, found the way a user would find it.
CHERRY_INC = $(shell $(FSTAR_EXE) --locate_lib)/ulib/c

# Debug mode (cherry.md): every fact the generated code takes from F* --
# exhaustive matches, projectors, array bounds -- is checked at run time.
# CHERRY_DEBUG= builds the tests the way a release build is.
CHERRY_DEBUG ?= -DCHERRY_DEBUG

# The C++ check of Cherry's output.  Its variable-length arrays are a GNU
# extension in C++, which clang warns about.
CHERRY_CXXCHECK_FLAGS = -std=c++17 -Wall -Werror -Wno-vla-extension

$(CHERRY_DIR)/%.chexe: $(CHERRY_DIR)/%.chc $$(CEXTRA_$$*)
	$(call msg, "CC-ASAN", $(basename $(notdir $@)))
	$(Q)$(CHERRY_CC) -std=c11 -Wall -Wextra -Werror -g $(CHERRY_DEBUG) -fsanitize=address,undefined \
	  -fno-sanitize-recover=undefined $(CHERRY_CFLAGS_$*) \
	  -I$(CURDIR) -I$(CHERRY_DIR) -I$(CHERRY_INC) \
	  -x c $< $(CHERRY_INC)/cherry.c $(CEXTRA_$*) -o $@
	$(Q)$(CHERRY_CXX) $(CHERRY_CXXCHECK_FLAGS) -I$(CURDIR) -I$(CHERRY_DIR) -I$(CHERRY_INC) \
	  -fsyntax-only -x c++ $<

$(CHERRY_DIR)/%.chran: $(CHERRY_DIR)/%.chexe
	$(call msg, "RUN-ASAN", $(basename $(notdir $@)))
	$(Q)$(CHERRY_RUN_$*) ASAN_OPTIONS=detect_leaks=1 $<
	$(Q)touch $@

$(OUTPUT_DIR)/%.cran: $(OUTPUT_DIR)/%.cexe
	$(call msg, "RUN-C", $(basename $(notdir $@)))
	$(Q)$<
	$(Q)touch $@

# Section 12: separate compilation.  SepLib is compiled once, on its own, as a
# named unit; SepApp links against the .cui it left behind.  What is being
# tested is not that the two agree at run time -- that is the easy half -- but
# that SepApp *did not compile any of SepLib again*: the NOGREPs below are the
# actual assertion, and the run only confirms that the references it emitted
# instead denote what they should.
# Section 32.4.  --custard_c_no_prefix and the extern "C" guard.  The unit is
# built with a main so that it can also be run on its own, and separately
# linked against a hand-written C++ consumer: the C++ half is the assertion,
# because those calls only resolve if the header guards its declarations.
# Extracted a second time without --custard_main: the consumer supplies main,
# which is what a library unit is.  The .dc above keeps its own main so that
# the same code is also run standalone.
$(OUTPUT_DIR)/ExportLib.c: $(CACHE_DIR)/Export.fst.checked $(FSTAR_EXE)
	$(call msg, "CUSTARD-C", ExportLib)
	@mkdir -p $(OUTPUT_DIR)
	$(FSTAR) --codegen C $(WARN_ANY) \
	  $(FLAGS_Export) Export.fst -o $@

$(OUTPUT_DIR)/Export.dcpp: $(OUTPUT_DIR)/ExportLib.c ExportUser.cpp
	$(call msg, "CXX", ExportUser)
	$(Q)$(CC) -std=c11 -Wall -Wextra -Werror -I$(CURDIR) -c -x c $< \
	  -o $(OUTPUT_DIR)/Export.o
	$(Q)g++ -std=c++11 -Wall -Wextra -Werror -I$(OUTPUT_DIR) -I$(CURDIR) \
	  -c ExportUser.cpp -o $(OUTPUT_DIR)/ExportUser.o
	$(Q)g++ $(OUTPUT_DIR)/ExportUser.o $(OUTPUT_DIR)/Export.o \
	  -o $(OUTPUT_DIR)/ExportUser.exe
	$(Q)$(OUTPUT_DIR)/ExportUser.exe | grep -qx ok \
	  || { echo "ERROR: ExportUser did not print ok"; exit 1; }
	@# The renamed definitions carry external linkage under the bare name,
	@# and the unnamed helper does not appear in the symbol table at all.
	$(Q)nm -g --defined-only $(OUTPUT_DIR)/Export.o | grep -qw widget_add \
	  || { echo "ERROR: widget_add is not an exported symbol"; exit 1; }
	$(Q)nm -g --defined-only $(OUTPUT_DIR)/Export.o | grep -q helper \
	  && { echo "ERROR: helper escaped into the symbol table"; exit 1; }; true
	$(Q)touch $@

all: $(OUTPUT_DIR)/Export.dcpp

$(OUTPUT_DIR)/SepLib.cui: $(CACHE_DIR)/SepLib.fst.checked $(FSTAR_EXE)
	$(call msg, "CUSTARD-UNIT", SepLib)
	@mkdir -p $(OUTPUT_DIR)
	$(FSTAR) --codegen OCaml $(WARN_ANY) --custard_unit SepLib \
	  --custard_entry SepLib.sum_areas --custard_entry SepLib.area \
	  --custard_entry SepLib.bump --custard_entry SepLib.describe \
	  --odir $(OUTPUT_DIR) SepLib.fst

$(OUTPUT_DIR)/SepLib.ml: $(OUTPUT_DIR)/SepLib.cui
	$(Q)test -f $@

$(OUTPUT_DIR)/SepApp.ml: $(CACHE_DIR)/SepApp.fst.checked $(OUTPUT_DIR)/SepLib.cui $(FSTAR_EXE)
	$(call msg, "CUSTARD-LINK", SepApp)
	$(FSTAR) --codegen OCaml $(WARN_ANY) \
	  --custard_link $(OUTPUT_DIR)/SepLib.cui \
	  --custard_main SepApp.main SepApp.fst -o $@
	$(Q)for p in $(GREP_SepApp); do \
	  grep -q -- "$$p" $@ \
	    || { echo "ERROR: SepApp output is missing $$p"; exit 1; }; done
	$(Q)for p in $(NOGREP_SepApp); do \
	  grep -q -- "$$p" $@ \
	    && { echo "ERROR: SepApp output should not contain $$p"; exit 1; }; done; true

# The imported function is called through its unit's module, and the imported
# type, constructor and record field are all spelled with that qualification.
GREP_SepApp  += "SepLib.sepLib_sum_areas"
GREP_SepApp  += "SepLib.SepLib_Circle"
# Not one line of SepLib was compiled again -- not its functions, not its types.
NOGREP_SepApp += "let sepLib_sum_areas"
NOGREP_SepApp += "let sepLib_area"
NOGREP_SepApp += "type sepLib_shape"
NOGREP_SepApp += "type sepLib_named"
GREP_SepApp  += "SepLib.sepLib_describe"
GREP_SepApp  += "SepLib.SepLib_Rect"

$(OUTPUT_DIR)/foreignbindings.ran: foreignbindings.py $(wildcard foreign-bindings/*) $(FSTAR_EXE)
	$(call msg, "FOREIGN-BINDINGS", CUIs)
	@mkdir -p $(OUTPUT_DIR)/foreignbindings
	$(Q)python3 foreignbindings.py --fstar '$(FSTAR)' \
	  --out $(OUTPUT_DIR)/foreignbindings --cc '$(CC)' --cxx '$(CXX)'
	$(Q)touch $@

all: $(OUTPUT_DIR)/foreignbindings.ran

# Section 42: separate compilation for C.  The same shape as SepLib/SepApp
# above and a different set of assertions, because C is where the questions
# were: what a unit offers (42.1), what a downstream unit may not define twice
# (42.2), and who initializes the globals (42.3).
$(OUTPUT_DIR)/SepLibC.cui: $(CACHE_DIR)/SepLibC.fst.checked $(FSTAR_EXE)
	$(call msg, "CUSTARD-UNIT-C", SepLibC)
	@mkdir -p $(OUTPUT_DIR)
	$(FSTAR) --codegen C $(WARN_ANY) \
	  --custard_unit SepLibC --custard_init_globals \
	  --custard_entry SepLibC.scale --custard_entry SepLibC.manhattan \
	  --custard_entry SepLibC.origin --odir $(OUTPUT_DIR) SepLibC.fst

$(OUTPUT_DIR)/SepLibC.c: $(OUTPUT_DIR)/SepLibC.cui $(FSTAR_EXE)
	$(Q)test -f $@

$(OUTPUT_DIR)/SepAppC.c: $(CACHE_DIR)/SepAppC.fst.checked $(OUTPUT_DIR)/SepLibC.cui $(FSTAR_EXE)
	$(call msg, "CUSTARD-LINK-C", SepAppC)
	$(FSTAR) --codegen C $(WARN_ANY) \
	  --custard_link $(OUTPUT_DIR)/SepLibC.cui \
	  --custard_main SepAppC.main SepAppC.fst -o $@
	$(Q)for p in $(CGREP_SepAppC); do \
	  grep -qF -- "$$p" $@ $(basename $@).h \
	    || { echo "ERROR: SepAppC output is missing $$p"; exit 1; }; done
	$(Q)for p in $(CNOGREP_SepAppC); do \
	  grep -qF -- "$$p" $@ $(basename $@).h \
	    && { echo "ERROR: SepAppC output should not contain $$p"; exit 1; }; done; true

# It reaches the library through the library's header, and defines nothing the
# library defined -- not the struct, not either exported function, not the
# global.  The one thing it *does* compile again is the static helper, which
# was not on offer: that is what section 42.1 costs, and it is asserted rather
# than tolerated so that a change of mind about it shows up here.
CGREP_SepAppC   += "include \"SepLibC.h\""
CGREP_SepAppC   += "SepLibC_init_globals();"
CGREP_SepAppC   += "SepLibC_scale("
CGREP_SepAppC   += "static uint32_t SepLibC_double_it"
CNOGREP_SepAppC += "struct SepLibC_point_s {"
CNOGREP_SepAppC += "SepLibC_point SepLibC_scale(SepLibC_point p) {"
CNOGREP_SepAppC += "uint32_t SepLibC_manhattan(SepLibC_point p) {"
CNOGREP_SepAppC += "SepLibC_point SepLibC_origin;"
# This unit has no globals of its own, so it has no initializer to declare.
CNOGREP_SepAppC += "SepAppC_init_globals"

# Section 115.  The same shape again, for the one thing SepLibC does not
# exercise: a producer built with --custard_c_no_prefix.  The consumer passes
# no naming option at all, which is the point -- it has no business knowing
# how somebody else's unit spells its exports, and before the fix it computed
# the prefixed spelling and called a symbol the header does not declare.  GCC
# caught it; the greps below say which name each side settled on.
$(OUTPUT_DIR)/NoPrefLib.cui: $(CACHE_DIR)/NoPrefLib.fst.checked $(FSTAR_EXE)
	$(call msg, "CUSTARD-UNIT-C", NoPrefLib)
	@mkdir -p $(OUTPUT_DIR)
	$(FSTAR) --codegen C $(WARN_ANY) \
	  --custard_unit NoPrefLib \
	  --custard_c_no_prefix NoPrefLib \
	  --custard_entry NoPrefLib.add1 --odir $(OUTPUT_DIR) NoPrefLib.fst
	$(Q)grep -qF -- "uint32_t add1(uint32_t" $(OUTPUT_DIR)/NoPrefLib.h \
	  || { echo "ERROR: NoPrefLib did not publish add1 unprefixed"; exit 1; }

$(OUTPUT_DIR)/NoPrefLib.c: $(OUTPUT_DIR)/NoPrefLib.cui $(FSTAR_EXE)
	$(Q)test -f $@

$(OUTPUT_DIR)/NoPrefApp.c: $(CACHE_DIR)/NoPrefApp.fst.checked \
                           $(OUTPUT_DIR)/NoPrefLib.cui $(FSTAR_EXE)
	$(call msg, "CUSTARD-LINK-C", NoPrefApp)
	$(FSTAR) --codegen C $(WARN_ANY) \
	  --custard_link $(OUTPUT_DIR)/NoPrefLib.cui \
	  --custard_main NoPrefApp.main NoPrefApp.fst -o $@
	$(Q)grep -qF -- "add1(41)" $@ \
	  || { echo "ERROR: NoPrefApp did not call add1 unprefixed"; exit 1; }
	$(Q)grep -qF -- "NoPrefLib_add1" $@ \
	  && { echo "ERROR: NoPrefApp recomputed the prefixed name"; exit 1; }; true

$(OUTPUT_DIR)/NoPrefApp.ran: $(OUTPUT_DIR)/NoPrefLib.c $(OUTPUT_DIR)/NoPrefApp.c
	$(call msg, "CC", NoPrefApp)
	$(Q)$(CC) -std=c11 -Wall -Wextra -Werror -I$(OUTPUT_DIR) -x c \
	  $(OUTPUT_DIR)/NoPrefLib.c $(OUTPUT_DIR)/NoPrefApp.c \
	  -o $(OUTPUT_DIR)/NoPrefApp.exe
	$(call msg, "RUN-C", NoPrefApp)
	$(Q)$(OUTPUT_DIR)/NoPrefApp.exe
	$(Q)touch $@

all: $(OUTPUT_DIR)/NoPrefApp.ran

# #4771.  A wrapper that forwards its own parameters to a linked function is
# eta-reduced to a partial application, and has to be expanded back using the
# arity the linked unit's interface records.  Before the fix both wrappers
# were rejected with Error 368 ("the partial application of ...").
$(OUTPUT_DIR)/TailLinkLib.cui: $(CACHE_DIR)/TailLinkLib.fst.checked $(FSTAR_EXE)
	$(call msg, "CUSTARD-UNIT-C", TailLinkLib)
	@mkdir -p $(OUTPUT_DIR)
	$(FSTAR) --codegen C $(WARN_ANY) \
	  --custard_unit TailLinkLib \
	  --custard_entry TailLinkLib.add --custard_entry TailLinkLib.between \
	  --odir $(OUTPUT_DIR) TailLinkLib.fst

$(OUTPUT_DIR)/TailLinkLib.c: $(OUTPUT_DIR)/TailLinkLib.cui $(FSTAR_EXE)
	$(Q)test -f $@

$(OUTPUT_DIR)/TailLinkApp.c: $(CACHE_DIR)/TailLinkApp.fst.checked \
                             $(OUTPUT_DIR)/TailLinkLib.cui $(FSTAR_EXE)
	$(call msg, "CUSTARD-LINK-C", TailLinkApp)
	$(FSTAR) --codegen C $(WARN_ANY) \
	  --custard_link $(OUTPUT_DIR)/TailLinkLib.cui \
	  --custard_main TailLinkApp.main TailLinkApp.fst -o $@
	$(Q)grep -qF -- "TailLinkLib_add(a, b)" $@ \
	  || { echo "ERROR: TailLinkApp.add2 does not forward both arguments"; exit 1; }
	$(Q)grep -qF -- "TailLinkLib_between(lo, x, hi)" $@ \
	  || { echo "ERROR: TailLinkApp.in_range does not forward all arguments"; exit 1; }

$(OUTPUT_DIR)/TailLinkApp.ran: $(OUTPUT_DIR)/TailLinkLib.c $(OUTPUT_DIR)/TailLinkApp.c
	$(call msg, "CC", TailLinkApp)
	$(Q)$(CC) -std=c11 -Wall -Wextra -Werror -I$(OUTPUT_DIR) -x c \
	  $(OUTPUT_DIR)/TailLinkLib.c $(OUTPUT_DIR)/TailLinkApp.c \
	  -o $(OUTPUT_DIR)/TailLinkApp.exe
	$(call msg, "RUN-C", TailLinkApp)
	$(Q)$(OUTPUT_DIR)/TailLinkApp.exe
	$(Q)touch $@

all: $(OUTPUT_DIR)/TailLinkApp.ran

$(CACHE_DIR)/GlobalRenameApp.fst.checked: $(CACHE_DIR)/GlobalRenameIface.fst.checked
$(CACHE_DIR)/GlobalRenameOCaml.fst.checked: $(CACHE_DIR)/GlobalRenameIface.fst.checked
$(CACHE_DIR)/GlobalRename.fst.checked: $(CACHE_DIR)/GlobalRenameIface.fst.checked
$(OUTPUT_DIR)/GlobalRenameImported.rejected: $(OUTPUT_DIR)/GlobalRenameIface.cui

$(OUTPUT_DIR)/GlobalRenameIface.cui: $(CACHE_DIR)/GlobalRenameIface.fst.checked $(FSTAR_EXE)
	$(call msg, "CUSTARD-UNIT-C", GlobalRenameIface)
	@mkdir -p $(OUTPUT_DIR)
	$(FSTAR) --codegen C $(WARN_ANY) \
	  --custard_unit GlobalRenameIface \
	  --custard_entry GlobalRenameIface.step --odir $(OUTPUT_DIR) GlobalRenameIface.fst
	$(Q)grep -qF "uint32_t InterfaceStep(" $(OUTPUT_DIR)/GlobalRenameIface.h

$(OUTPUT_DIR)/GlobalRenameIface.c: $(OUTPUT_DIR)/GlobalRenameIface.cui $(FSTAR_EXE)
	$(Q)test -f $@

$(OUTPUT_DIR)/GlobalRenameApp.c: $(CACHE_DIR)/GlobalRenameApp.fst.checked \
                               $(OUTPUT_DIR)/GlobalRenameIface.cui $(FSTAR_EXE)
	$(call msg, "CUSTARD-LINK-C", GlobalRenameApp)
	$(FSTAR) --codegen C $(WARN_ANY) \
	  --custard_link $(OUTPUT_DIR)/GlobalRenameIface.cui \
	  --custard_main GlobalRenameApp.main GlobalRenameApp.fst -o $@
	$(Q)grep -qF "InterfaceStep(41)" $@
	$(Q)! grep -qF "GlobalRenameIface_step" $@

$(OUTPUT_DIR)/GlobalRenameApp.ran: $(OUTPUT_DIR)/GlobalRenameIface.c $(OUTPUT_DIR)/GlobalRenameApp.c
	$(call msg, "CC", GlobalRenameApp)
	$(Q)$(CC) -std=c11 -Wall -Wextra -Werror -I$(OUTPUT_DIR) -x c \
	  $(OUTPUT_DIR)/GlobalRenameIface.c $(OUTPUT_DIR)/GlobalRenameApp.c \
	  -o $(OUTPUT_DIR)/GlobalRenameApp.exe
	$(call msg, "RUN-C", GlobalRenameApp)
	$(Q)$(OUTPUT_DIR)/GlobalRenameApp.exe
	$(Q)touch $@

# Compile the generated source as C and its consumer as C++, so the header's
# exact names and C linkage are checked by the linker, not just by greps.
$(OUTPUT_DIR)/GlobalRename.cxxran: $(OUTPUT_DIR)/GlobalRename.dc GlobalRename_stubs.c
	$(call msg, "CC/CXX", GlobalRename)
	$(Q)$(CC) -std=c11 -Wall -Wextra -Werror -I$(OUTPUT_DIR) -x c \
	  -c $< -o $(OUTPUT_DIR)/GlobalRename.o
	$(Q)$(CXX) -std=c++17 -Wall -Wextra -Werror -I$(OUTPUT_DIR) -x c++ \
	  -c GlobalRename_stubs.c -o $(OUTPUT_DIR)/GlobalRename_stubs.o
	$(Q)$(CXX) $(OUTPUT_DIR)/GlobalRename.o $(OUTPUT_DIR)/GlobalRename_stubs.o \
	  -o $(OUTPUT_DIR)/GlobalRename_cxx.exe
	$(Q)$(OUTPUT_DIR)/GlobalRename_cxx.exe
	$(Q)touch $@

all: $(OUTPUT_DIR)/GlobalRenameApp.ran $(OUTPUT_DIR)/GlobalRename.cxxran

# Section 116.  Three units, the middle one's global computed from the first
# one's.  The generated [main] has to call the initializers in --custard_link
# order, and the run is what says so: with the order reversed InitMiddle_stored
# reads a zero-initialized InitBase_origin, the executable exits 1, and nothing
# else about the program is wrong.
$(OUTPUT_DIR)/InitBase.cui: $(CACHE_DIR)/InitBase.fst.checked $(FSTAR_EXE)
	$(call msg, "CUSTARD-UNIT-C", InitBase)
	@mkdir -p $(OUTPUT_DIR)
	$(FSTAR) --codegen C $(WARN_ANY) \
	  --custard_unit InitBase --custard_init_globals \
	  --custard_entry InitBase.sum --odir $(OUTPUT_DIR) InitBase.fst

$(OUTPUT_DIR)/InitMiddle.cui: $(CACHE_DIR)/InitMiddle.fst.checked \
                              $(OUTPUT_DIR)/InitBase.cui $(FSTAR_EXE)
	$(call msg, "CUSTARD-UNIT-C", InitMiddle)
	$(FSTAR) --codegen C $(WARN_ANY) \
	  --custard_unit InitMiddle --custard_init_globals \
	  --custard_link $(OUTPUT_DIR)/InitBase.cui \
	  --custard_entry InitMiddle.read --odir $(OUTPUT_DIR) InitMiddle.fst

$(OUTPUT_DIR)/InitApp.c: $(CACHE_DIR)/InitApp.fst.checked \
                         $(OUTPUT_DIR)/InitMiddle.cui $(FSTAR_EXE)
	$(call msg, "CUSTARD-LINK-C", InitApp)
	$(FSTAR) --codegen C $(WARN_ANY) \
	  --custard_link $(OUTPUT_DIR)/InitBase.cui \
	  --custard_link $(OUTPUT_DIR)/InitMiddle.cui \
	  --custard_main InitApp.main InitApp.fst -o $@
	@# The textual half, so that a failure says which of the two it was.
	$(Q)awk '/InitBase_init_globals/{b=NR} /InitMiddle_init_globals/{m=NR} \
	         END{ if (b==0 || m==0 || b>m) exit 1 }' $@ \
	  || { echo "ERROR: InitApp calls the initializers out of link order"; \
	       exit 1; }

$(OUTPUT_DIR)/InitApp.ran: $(OUTPUT_DIR)/InitApp.c
	$(call msg, "CC", InitApp)
	$(Q)$(CC) -std=c11 -Wall -Wextra -Werror -I$(OUTPUT_DIR) -x c \
	  $(OUTPUT_DIR)/InitBase.c $(OUTPUT_DIR)/InitMiddle.c \
	  $(OUTPUT_DIR)/InitApp.c -o $(OUTPUT_DIR)/InitApp.exe
	$(call msg, "RUN-C", InitApp)
	$(Q)$(OUTPUT_DIR)/InitApp.exe
	$(Q)touch $@

all: $(OUTPUT_DIR)/InitApp.ran

# Section 139 (issue #4796).  A unit embedded in a hand-written program has to
# have its initializer called, so a global assigned at run time is an error
# unless --custard_init_globals says the embedder knows that -- and then the
# initializer is always there, even for a unit with nothing to initialize.
$(OUTPUT_DIR)/InitGlobalsErr.rejected: $(CACHE_DIR)/InitGlobalsErr.fst.checked $(FSTAR_EXE)
	$(call msg, "REJECT", InitGlobalsErr)
	@mkdir -p $(OUTPUT_DIR)
	$(Q)! $(FSTAR) --message_format human --codegen C $(WARN_ANY) \
	  --custard_unit InitGlobalsErr --custard_entry_module InitGlobalsErr \
	  InitGlobalsErr.fst -o $(OUTPUT_DIR)/InitGlobalsErr_rej.c \
	  > $(OUTPUT_DIR)/InitGlobalsErr.err 2>&1 \
	  || { echo "ERROR: InitGlobalsErr was extracted without --custard_init_globals"; exit 1; }
	$(Q)for p in "Error 401" "InitGlobalsErr.g" "InitGlobalsErr_init_globals" \
	             "--custard_init_globals"; do \
	  grep -qF -- "$$p" $(OUTPUT_DIR)/InitGlobalsErr.err \
	    || { echo "ERROR: InitGlobalsErr diagnostic is missing $$p"; \
	         cat $(OUTPUT_DIR)/InitGlobalsErr.err; exit 1; }; done
	$(Q)touch $@

all: $(OUTPUT_DIR)/InitGlobalsErr.rejected

$(OUTPUT_DIR)/InitGlobals%.c: $(CACHE_DIR)/InitGlobals%.fst.checked $(FSTAR_EXE)
	$(call msg, "CUSTARD-UNIT-C", InitGlobals$*)
	@mkdir -p $(OUTPUT_DIR)
	$(FSTAR) --codegen C $(WARN_ANY) --custard_init_globals \
	  --custard_unit InitGlobals$* --custard_entry_module InitGlobals$* \
	  InitGlobals$*.fst -o $@
	$(Q)grep -qF "void InitGlobals$*_init_globals(void);" $(basename $@).h \
	  || { echo "ERROR: InitGlobals$*.h does not declare its initializer"; exit 1; }
	$(Q)grep -qF "void InitGlobals$*_init_globals(void) {" $@ \
	  || { echo "ERROR: InitGlobals$*.c does not define its initializer"; exit 1; }

$(OUTPUT_DIR)/InitGlobals%.ran: $(OUTPUT_DIR)/InitGlobals%.c InitGlobals%_driver.c
	$(call msg, "CC", InitGlobals$*)
	$(Q)$(CC) -std=c11 -Wall -Wextra -Werror -I$(OUTPUT_DIR) \
	  $< InitGlobals$*_driver.c -o $(OUTPUT_DIR)/InitGlobals$*.exe
	$(call msg, "RUN-C", InitGlobals$*)
	$(Q)$(OUTPUT_DIR)/InitGlobals$*.exe
	$(Q)touch $@

all: $(OUTPUT_DIR)/InitGlobalsErr.ran $(OUTPUT_DIR)/InitGlobalsAlways.ran

# Section 116.  A monomorphized type crossing a unit boundary.  The consumer
# used to emit its own [struct PolyLib_duo__uint32_s] after including the
# header that already defined one, which the C compiler rejects outright.
$(OUTPUT_DIR)/PolyLib.cui: $(CACHE_DIR)/PolyLib.fst.checked $(FSTAR_EXE)
	$(call msg, "CUSTARD-UNIT-C", PolyLib)
	@mkdir -p $(OUTPUT_DIR)
	$(FSTAR) --codegen C $(WARN_ANY) \
	  --custard_unit PolyLib \
	  --custard_entry PolyLib.swap --odir $(OUTPUT_DIR) PolyLib.fst
	$(Q)grep -qF -- "struct PolyLib_duo__uint32_s" $(OUTPUT_DIR)/PolyLib.h \
	  || { echo "ERROR: PolyLib did not emit the monomorphized struct"; exit 1; }

$(OUTPUT_DIR)/PolyApp.c: $(CACHE_DIR)/PolyApp.fst.checked \
                         $(OUTPUT_DIR)/PolyLib.cui $(FSTAR_EXE)
	$(call msg, "CUSTARD-LINK-C", PolyApp)
	$(FSTAR) --codegen C $(WARN_ANY) \
	  --custard_link $(OUTPUT_DIR)/PolyLib.cui \
	  --custard_main PolyApp.main PolyApp.fst -o $@
	$(Q)grep -qF -- "struct PolyLib_duo__uint32_s" $(OUTPUT_DIR)/PolyApp.h \
	  && { echo "ERROR: PolyApp redefined the producer's struct"; exit 1; }; true
	$(Q)grep -qF -- "PolyLib_duo__uint32 p" $@ \
	  || { echo "ERROR: PolyApp did not use the producer's type"; exit 1; }

$(OUTPUT_DIR)/PolyApp.ran: $(OUTPUT_DIR)/PolyApp.c
	$(call msg, "CC", PolyApp)
	$(Q)$(CC) -std=c11 -Wall -Wextra -Werror -I$(OUTPUT_DIR) -x c \
	  $(OUTPUT_DIR)/PolyLib.c $(OUTPUT_DIR)/PolyApp.c \
	  -o $(OUTPUT_DIR)/PolyApp.exe
	$(call msg, "RUN-C", PolyApp)
	$(Q)$(OUTPUT_DIR)/PolyApp.exe
	$(Q)touch $@

all: $(OUTPUT_DIR)/PolyApp.ran

# Section 116.  The stale-source check has to survive a change of directory.
# The whole thing runs inside $(OUTPUT_DIR)/path, sources and all, because the
# point of the test is that the producer and the consumer are run from two
# different working directories -- which is the ordinary arrangement and the
# one the check used to skip itself in.
$(OUTPUT_DIR)/PathApp.checked: $(FSTAR_EXE)
	$(call msg, "CUSTARD-PATH", PathApp)
	$(Q)rm -rf $(OUTPUT_DIR)/path
	$(Q)mkdir -p $(OUTPUT_DIR)/path/cache $(OUTPUT_DIR)/path/gen \
	            $(OUTPUT_DIR)/path/consumer/cache
	$(Q)printf 'module PathLib\nlet value (_:unit) : FStar.UInt32.t = 1ul\n' \
	  > $(OUTPUT_DIR)/path/PathLib.fst
	$(Q)printf 'module PathApp\nlet main () : FStar.UInt32.t =\n  if PathLib.value () = 2ul then 0ul else 1ul\n' \
	  > $(OUTPUT_DIR)/path/PathApp.fst
	$(Q)cd $(OUTPUT_DIR)/path && $(FSTAR_EXE) --cache_dir cache --odir gen \
	  --cache_checked_modules PathLib.fst > /dev/null
	$(Q)cd $(OUTPUT_DIR)/path && $(FSTAR_EXE) --cache_dir cache --odir gen \
	  --codegen C \
	  --custard_unit PathLib --custard_entry PathLib.value PathLib.fst > /dev/null
	@# The very same source, changed.  The unit is now stale.
	$(Q)printf 'module PathLib\nlet value (_:unit) : FStar.UInt32.t = 2ul\n' \
	  > $(OUTPUT_DIR)/path/PathLib.fst
	$(Q)cd $(OUTPUT_DIR)/path && $(FSTAR_EXE) --cache_dir cache --odir gen \
	  --cache_checked_modules PathLib.fst > /dev/null
	$(Q)cd $(OUTPUT_DIR)/path && $(FSTAR_EXE) --cache_dir cache --odir gen \
	  --cache_checked_modules PathApp.fst > /dev/null
	@# From another directory, reaching the sources by an absolute --include.
	$(Q)cd $(OUTPUT_DIR)/path/consumer && \
	  ! $(FSTAR_EXE) --cache_dir cache --warn_error -321 \
	      --include .. --include ../cache \
	      --codegen C \
	      --custard_link ../gen/PathLib.cui --custard_main PathApp.main \
	      -o gen.c ../PathApp.fst > out.txt 2>&1 \
	  || { echo "ERROR: PathApp linked a stale unit from another directory"; \
	       cat out.txt; exit 1; }
	$(Q)grep -qF -- "Error 369" $(OUTPUT_DIR)/path/consumer/out.txt \
	  || { echo "ERROR: PathApp did not report error 369"; \
	       cat $(OUTPUT_DIR)/path/consumer/out.txt; exit 1; }
	$(Q)grep -qF -- "It was built from a different version of" \
	      $(OUTPUT_DIR)/path/consumer/out.txt \
	  || { echo "ERROR: PathApp did not name the changed source"; exit 1; }
	$(Q)touch $@

all: $(OUTPUT_DIR)/PathApp.checked

# Section 117.4.  The same stale unit, but *relocated*: the producer's build
# tree is gone by the time the consumer links, so the absolute path the unit
# records resolves to nothing.  Absence used to mean "shipped without its
# sources" and skipped the check; it now means only that, and a source this
# run does have under its own name is found and compared.
$(OUTPUT_DIR)/RelocApp.checked: $(FSTAR_EXE)
	$(call msg, "CUSTARD-RELOC", RelocApp)
	$(Q)rm -rf $(OUTPUT_DIR)/reloc
	$(Q)mkdir -p $(OUTPUT_DIR)/reloc/producer/cache \
	            $(OUTPUT_DIR)/reloc/producer/gen \
	            $(OUTPUT_DIR)/reloc/consumer/cache \
	            $(OUTPUT_DIR)/reloc/consumer/gen
	$(Q)printf 'module RelocLib\nlet value (_:unit) : FStar.UInt32.t = 1ul\n' \
	  > $(OUTPUT_DIR)/reloc/producer/RelocLib.fst
	$(Q)cd $(OUTPUT_DIR)/reloc/producer && $(FSTAR_EXE) --cache_dir cache \
	  --odir gen --cache_checked_modules RelocLib.fst > /dev/null
	$(Q)cd $(OUTPUT_DIR)/reloc/producer && $(FSTAR_EXE) --cache_dir cache \
	  --odir gen --codegen C \
	  --custard_unit RelocLib \
	  --custard_entry RelocLib.value RelocLib.fst > /dev/null
	@# Ship the artifacts and take the build tree away.
	$(Q)cp $(OUTPUT_DIR)/reloc/producer/gen/RelocLib.cui \
	       $(OUTPUT_DIR)/reloc/consumer/gen/
	$(Q)rm -rf $(OUTPUT_DIR)/reloc/producer
	@# The consumer has its own, different, copy of that source.
	$(Q)printf 'module RelocLib\nlet value (_:unit) : FStar.UInt32.t = 2ul\n' \
	  > $(OUTPUT_DIR)/reloc/consumer/RelocLib.fst
	$(Q)printf 'module RelocApp\nlet main () : FStar.UInt32.t =\n  if RelocLib.value () = 2ul then 0ul else 1ul\n' \
	  > $(OUTPUT_DIR)/reloc/consumer/RelocApp.fst
	$(Q)cd $(OUTPUT_DIR)/reloc/consumer && $(FSTAR_EXE) --cache_dir cache \
	  --odir gen --include . --cache_checked_modules RelocLib.fst > /dev/null
	$(Q)cd $(OUTPUT_DIR)/reloc/consumer && $(FSTAR_EXE) --cache_dir cache \
	  --odir gen --include . --cache_checked_modules RelocApp.fst > /dev/null
	$(Q)cd $(OUTPUT_DIR)/reloc/consumer && \
	  ! $(FSTAR_EXE) --cache_dir cache --odir gen --include . \
	      --warn_error -321 --codegen C \
	      --custard_link gen/RelocLib.cui --custard_main RelocApp.main \
	      -o gen/gen.c RelocApp.fst > out.txt 2>&1 \
	  || { echo "ERROR: RelocApp linked a stale unit that had been moved"; \
	       cat out.txt; exit 1; }
	$(Q)grep -qF -- "Error 369" $(OUTPUT_DIR)/reloc/consumer/out.txt \
	  || { echo "ERROR: RelocApp did not report error 369"; \
	       cat $(OUTPUT_DIR)/reloc/consumer/out.txt; exit 1; }
	@# The message is pretty-printed and wraps depending on the path length,
	@# so join the lines before looking for the phrase.
	$(Q)tr '\n' ' ' < $(OUTPUT_DIR)/reloc/consumer/out.txt | tr -s ' ' \
	  | grep -qF -- "found here as" \
	  || { echo "ERROR: RelocApp did not say where it found the source"; \
	       cat $(OUTPUT_DIR)/reloc/consumer/out.txt; exit 1; }
	$(Q)touch $@

all: $(OUTPUT_DIR)/RelocApp.checked

$(OUTPUT_DIR)/SepAppC.ran: $(OUTPUT_DIR)/SepLibC.c $(OUTPUT_DIR)/SepAppC.c
	$(call msg, "CC", SepAppC)
	$(Q)$(CC) -std=c11 -Wall -Wextra -Werror -I$(OUTPUT_DIR) -c -x c \
	  $(OUTPUT_DIR)/SepLibC.c -o $(OUTPUT_DIR)/SepLibC.o
	$(Q)$(CC) -std=c11 -Wall -Wextra -Werror -I$(OUTPUT_DIR) -c -x c \
	  $(OUTPUT_DIR)/SepAppC.c -o $(OUTPUT_DIR)/SepAppC.o
	$(Q)$(CC) $(OUTPUT_DIR)/SepLibC.o $(OUTPUT_DIR)/SepAppC.o \
	  -o $(OUTPUT_DIR)/SepAppC.exe
	$(call msg, "RUN-C", SepAppC)
	$(Q)$(OUTPUT_DIR)/SepAppC.exe
	@# What the C compiler cannot check, and what the greps above can only
	@# check textually: the linkage each definition actually came out with.
	$(Q)nm -g --defined-only $(OUTPUT_DIR)/SepLibC.o | grep -qw SepLibC_scale \
	  || { echo "ERROR: SepLibC_scale is not an exported symbol"; exit 1; }
	$(Q)nm -g --defined-only $(OUTPUT_DIR)/SepLibC.o | grep -q double_it \
	  && { echo "ERROR: SepLibC_double_it escaped into the symbol table"; \
	       exit 1; }; true
	@# The downstream unit defines none of the library, which is the only
	@# direct evidence that it reused rather than recompiled.
	$(Q)nm -g --defined-only $(OUTPUT_DIR)/SepAppC.o | grep -q SepLibC_ \
	  && { echo "ERROR: SepAppC defines part of SepLibC"; exit 1; }; true
	@# ... except the static helper, which it does have, privately.
	$(Q)nm --defined-only $(OUTPUT_DIR)/SepAppC.o | grep -q SepLibC_double_it \
	  || { echo "ERROR: SepAppC has no copy of SepLibC_double_it"; exit 1; }
	$(Q)touch $@

all: $(OUTPUT_DIR)/SepAppC.ran

# Section 42.6: separate compilation for karamel.  The same pair of modules
# again -- a library unit and an application that links against its `.cui` --
# and the assertions differ from SepLibC/SepAppC's in the two places where the
# backend does:
#
#  * what a unit offers.  A C unit offers its linking interface and nothing
#    else (section 42.1), so [double_it] was [static] and downstream got its
#    own copy.  karamel decides linkage itself, out of [-bundle] and
#    [-static-header], so Custard has nothing to withhold and the interface is
#    everything the unit compiled -- which is why [double_it] is *not* an
#    entry here and is still reached by the application.
#  * who writes the header.  Custard writes SepLibC.h; here krml does, from
#    the declarations Custard puts in a karamel file *named* SepLibK.  So the
#    two runs must agree on that name without ever having compared notes, and
#    the assertion is that the downstream SepLibK.h holds prototypes and no
#    bodies while the upstream one holds both.
$(OUTPUT_DIR)/SepLibK.krml: $(CACHE_DIR)/SepLibK.fst.checked $(FSTAR_EXE)
	$(call msg, "CUSTARD-UNIT-KRML", SepLibK)
	@mkdir -p $(OUTPUT_DIR)
	$(FSTAR) --codegen KrmlC $(WARN_ANY) \
	  --custard_unit SepLibK \
	  --custard_entry SepLibK.scale --custard_entry SepLibK.manhattan \
	  --custard_entry SepLibK.origin --odir $(OUTPUT_DIR) SepLibK.fst

$(OUTPUT_DIR)/SepLibK.cui: $(OUTPUT_DIR)/SepLibK.krml
	$(Q)test -f $@

$(OUTPUT_DIR)/SepAppK.krml: $(CACHE_DIR)/SepAppK.fst.checked \
                            $(OUTPUT_DIR)/SepLibK.cui $(FSTAR_EXE)
	$(call msg, "CUSTARD-LINK-KRML", SepAppK)
	$(FSTAR) --codegen KrmlC $(WARN_ANY) \
	  --custard_link $(OUTPUT_DIR)/SepLibK.cui \
	  --custard_main SepAppK.main SepAppK.fst -o $@

$(OUTPUT_DIR)/SepAppK.ran: $(OUTPUT_DIR)/SepLibK.krml $(OUTPUT_DIR)/SepAppK.krml
	$(call msg, "KRML", SepLibK)
	$(Q)rm -rf $(OUTPUT_DIR)/SepLibK_c $(OUTPUT_DIR)/SepAppK_c
	@# No -no-prefix on either side: the two runs have to spell the symbol
	@# the same way, and the only thing making them do so is that each
	@# derived it from the same lident.
	$(Q)$(KRML_EXE) -silent -skip-linking -tmpdir $(OUTPUT_DIR)/SepLibK_c \
	  $(OUTPUT_DIR)/SepLibK.krml
	$(call msg, "KRML", SepAppK)
	$(Q)$(KRML_EXE) -silent -skip-linking -no-prefix SepAppK \
	  -tmpdir $(OUTPUT_DIR)/SepAppK_c $(OUTPUT_DIR)/SepAppK.krml
	@# The downstream run wrote a SepLibK.h of its own -- it has to, since
	@# it is a separate krml invocation with a separate -tmpdir -- and it
	@# must hold declarations only.  The struct is declared in both, which
	@# is what karamel's own -library does and is safe because the two
	@# headers carry the same include guard.
	$(Q)grep -qF -- "extern uint32_t SepLibK_manhattan(" \
	  $(OUTPUT_DIR)/SepAppK_c/SepLibK.h \
	  || { echo "ERROR: SepAppK did not declare SepLibK_manhattan"; exit 1; }
	$(Q)grep -qF -- "extern SepLibK_point SepLibK_origin;" \
	  $(OUTPUT_DIR)/SepAppK_c/SepLibK.h \
	  || { echo "ERROR: SepAppK did not declare SepLibK_origin"; exit 1; }
	@# Not an entry, and still on offer: section 42.1's filter is C's.
	$(Q)grep -qF -- "extern uint32_t SepLibK_double_it(" \
	  $(OUTPUT_DIR)/SepAppK_c/SepLibK.h \
	  || { echo "ERROR: SepAppK did not declare SepLibK_double_it"; exit 1; }
	$(Q)test ! -e $(OUTPUT_DIR)/SepAppK_c/SepLibK.c \
	  || { echo "ERROR: SepAppK wrote a body for SepLibK"; exit 1; }
	@# And the file the imports went into is not this unit's own, which is
	@# the mistake that produces two headers declaring one symbol.
	$(Q)grep -qF -- "#include \"SepLibK.h\"" \
	  $(OUTPUT_DIR)/SepAppK_c/Custard.c \
	  || { echo "ERROR: SepAppK does not include SepLibK.h"; exit 1; }
	$(call msg, "CC", SepAppK)
	$(Q)$(CC) $$(tr '\n' ' ' < $(OUTPUT_DIR)/SepLibK_c/compile_flags.txt) \
	  -I$(OUTPUT_DIR)/SepLibK_c -c $(OUTPUT_DIR)/SepLibK_c/SepLibK.c \
	  -o $(OUTPUT_DIR)/SepLibK_c/SepLibK.o
	$(Q)$(CC) $$(tr '\n' ' ' < $(OUTPUT_DIR)/SepLibK_c/compile_flags.txt) \
	  -I$(OUTPUT_DIR)/SepAppK_c -c $(OUTPUT_DIR)/SepAppK_c/Custard.c \
	  -o $(OUTPUT_DIR)/SepAppK_c/Custard.o
	@# The linker is the assertion that matters: it resolves only if both
	@# runs agreed on every symbol, and it has one definition of each.
	$(Q)$(CC) $(OUTPUT_DIR)/SepLibK_c/SepLibK.o \
	  $(OUTPUT_DIR)/SepAppK_c/Custard.o -o $(OUTPUT_DIR)/SepAppK.exe
	$(call msg, "RUN-C", SepAppK)
	$(Q)$(OUTPUT_DIR)/SepAppK.exe
	$(Q)nm -g --defined-only $(OUTPUT_DIR)/SepAppK_c/Custard.o \
	  | grep -q SepLibK_ \
	  && { echo "ERROR: SepAppK defines part of SepLibK"; exit 1; }; true
	$(Q)touch $@

# Section 42.6.  karamel's Rust backend has no form for a declaration without
# a definition, so the flags are refused rather than half-implemented.  The
# check is that the refusal happens in Custard, naming the option -- before
# this it was karamel failing with "impossible" on the first imported global.
$(OUTPUT_DIR)/SepLibK.rustrefused: $(CACHE_DIR)/SepLibK.fst.checked $(FSTAR_EXE)
	$(call msg, "REJECT-RUST-UNIT", SepLibK)
	@mkdir -p $(OUTPUT_DIR)
	$(Q)$(FSTAR) --message_format human --codegen KrmlRust $(WARN_ANY) \
	  --custard_unit SepLibK \
	  --custard_entry SepLibK.scale --odir $(OUTPUT_DIR) SepLibK.fst \
	  > $(OUTPUT_DIR)/SepLibK.rserr 2>&1 || true
	$(Q)grep -qF -- "--codegen KrmlRust" $(OUTPUT_DIR)/SepLibK.rserr \
	  || { echo "ERROR: KrmlRust did not refuse --custard_unit"; \
	       cat $(OUTPUT_DIR)/SepLibK.rserr; exit 1; }
	$(Q)test ! -e $(OUTPUT_DIR)/SepLibK.cui.rust \
	  || { echo "ERROR: KrmlRust wrote a unit interface"; exit 1; }
	$(Q)touch $@

all: $(OUTPUT_DIR)/SepLibK.rustrefused

$(OUTPUT_DIR)/SepApp.exe: $(OUTPUT_DIR)/SepLib.ml $(OUTPUT_DIR)/SepApp.ml
	$(call msg, "OCAMLOPT", SepApp)
	$(FSTAR_EXE) --ocamlopt -I $(OUTPUT_DIR) $(OUTPUT_DIR)/SepLib.ml $(OUTPUT_DIR)/SepApp.ml -o $@

all: $(OUTPUT_DIR)/SepApp.out.diff

# Section 12.9: output splitting.  SplitLo is Custard-compiled, SplitMid.ml is
# hand written and calls SplitLo, SplitHi is Custard-compiled and calls
# SplitMid -- the alternation F*'s own realizations create, and the one a
# single output file cannot express because OCaml compilation units must form
# a DAG.  What is tested is that the split puts each declaration in the file
# its own module names, under the plain identifier the hand-written code
# spells, in an order ocamlopt accepts.
#
# SplitLo.add_one is a root, because only the hand-written OCaml calls it and
# dead-code elimination cannot see that.  That is the general rule for a
# realization's callees, and the same --custard_entry idiom section 4.4 asks
# of a library.
$(OUTPUT_DIR)/SplitHi.ml: $(CACHE_DIR)/SplitHi.fst.checked $(FSTAR_EXE)
	$(call msg, "CUSTARD-SPLIT", SplitHi)
	@mkdir -p $(OUTPUT_DIR)
	$(FSTAR) --codegen OCaml $(WARN_ANY) --custard_split \
	  --custard_main SplitHi.main --custard_entry SplitLo.add_one \
	  --odir $(OUTPUT_DIR) SplitHi.fst
	$(Q)test -f $(OUTPUT_DIR)/SplitLo.ml
	$(Q)for p in $(GREP_SplitLo); do \
	  grep -q -- "$$p" $(OUTPUT_DIR)/SplitLo.ml \
	    || { echo "ERROR: SplitLo output is missing $$p"; exit 1; }; done
	$(Q)for p in $(GREP_SplitHi); do \
	  grep -q -- "$$p" $@ \
	    || { echo "ERROR: SplitHi output is missing $$p"; exit 1; }; done; true

# A declaration in the file its own module names is emitted under its plain
# identifier, constructors included; that is what SplitMid.ml refers to.
GREP_SplitLo += "^type color ="
GREP_SplitLo += "| Red"
GREP_SplitLo += "let flip (c : color) : color"
GREP_SplitLo += "let add_one"
# A cross-file reference is qualified by the module, and never by an [open].
GREP_SplitHi += "SplitMid.name"
GREP_SplitHi += "SplitLo.flip"
GREP_SplitHi += "SplitLo.Red"
GREP_SplitHi += "let _ = main ()"

$(OUTPUT_DIR)/SplitHi.exe: $(OUTPUT_DIR)/SplitHi.ml SplitMid.ml
	$(call msg, "OCAMLOPT", SplitHi)
	$(FSTAR_EXE) --ocamlopt -I $(OUTPUT_DIR) \
	  $(OUTPUT_DIR)/SplitLo.ml SplitMid.ml $(OUTPUT_DIR)/SplitHi.ml -o $@

all: $(OUTPUT_DIR)/SplitHi.out.diff

# Section 122.18.  The F# leg of output splitting: one F# module per F*
# source module, and a generated project listing them in the order F#
# compiles them.  FsSplitLo holds one of each thing whose spelling changes --
# a variant, a record, an exception, a polymorphic function -- and FsSplitHi
# refers to all of them across the file boundary and binds [main] itself, so
# the generated entry point has to step aside.
$(OUTPUT_DIR)/FsSplitHi.fssplit: $(CACHE_DIR)/FsSplitHi.fst.checked $(FSTAR_EXE)
	$(call msg, "CUSTARD-SPLIT-FS", FsSplitHi)
	@mkdir -p $(OUTPUT_DIR)/fs/FsSplitHi
	$(Q)$(FSTAR) --codegen FSharp $(WARN_ANY) \
	  --custard_split --custard_main FsSplitHi.main \
	  --odir $(OUTPUT_DIR)/fs/FsSplitHi \
	  -o $(OUTPUT_DIR)/fs/FsSplitHi/FsSplitHi.fs FsSplitHi.fst
	$(Q)test -f $(OUTPUT_DIR)/fs/FsSplitHi/FsSplitLo.fs
	$(Q)test -f $(OUTPUT_DIR)/fs/FsSplitHi/FStarCustard.fs
	$(Q)for p in $(FSSGREP_FsSplitLo); do \
	  grep -qF -- "$$p" $(OUTPUT_DIR)/fs/FsSplitHi/FsSplitLo.fs \
	    || { echo "ERROR: FsSplitLo output is missing $$p"; exit 1; }; done
	$(Q)for p in $(FSSGREP_FsSplitHi); do \
	  grep -qF -- "$$p" $(OUTPUT_DIR)/fs/FsSplitHi/FsSplitHi.fs \
	    || { echo "ERROR: FsSplitHi output is missing $$p"; exit 1; }; done
	$(Q)for p in $(FSSGREP_FsSplitProj); do \
	  grep -qF -- "$$p" $(OUTPUT_DIR)/fs/FsSplitHi/FsSplitHi.fsproj \
	    || { echo "ERROR: FsSplitHi project is missing $$p"; exit 1; }; done
	$(Q)touch $@

# A declaration in the module its own F* module names is emitted under its
# plain identifier, constructors and record labels included.
FSSGREP_FsSplitLo += "type color ="
FSSGREP_FsSplitLo += "  | Red"
FSSGREP_FsSplitLo += "let flip (c : color) : color ="
FSSGREP_FsSplitLo += "exception Bad of string"
# A cross-file reference is qualified by the module, and never by an [open].
FSSGREP_FsSplitHi += "(c : FsSplitLo.color)"
FSSGREP_FsSplitHi += "| FsSplitLo.Red ->"
FSSGREP_FsSplitHi += "(FsSplitLo.flip FsSplitLo.Red)"
FSSGREP_FsSplitHi += "raise (FsSplitLo.Bad (s))"
FSSGREP_FsSplitHi += "FsSplitLo.origin"
# This module's own [main] keeps the name, so the entry point takes another.
FSSGREP_FsSplitHi += "let main (tmp : unit) : unit ="
FSSGREP_FsSplitHi += "let main_ (_argv : string[]) : int ="
# F# compiles the files in the order the project lists them, so the order is
# the artefact under test and not an accident of the directory listing.
FSSGREP_FsSplitProj += "<Compile Include=\"FStarCustard.fs\" />"
FSSGREP_FsSplitProj += "<Compile Include=\"FsSplitLo.fs\" />"
FSSGREP_FsSplitProj += "<Compile Include=\"FsSplitHi.fs\" />"

$(OUTPUT_DIR)/FsSplitHi.fssplitran: $(OUTPUT_DIR)/FsSplitHi.fssplit
	$(call msg, "RUN-FS", FsSplitHi)
	$(Q)cd $(OUTPUT_DIR)/fs/FsSplitHi && \
	  DOTNET_CLI_TELEMETRY_OPTOUT=1 DOTNET_NOLOGO=1 \
	  $(DOTNET) build -c Release -v quiet --nologo >build.log 2>&1 \
	    || { echo "ERROR: FsSplitHi does not compile as F#"; \
	         cat build.log; exit 1; }
	$(Q)cd $(OUTPUT_DIR)/fs/FsSplitHi && DOTNET_NOLOGO=1 \
	  $(DOTNET) bin/Release/net10.0/FsSplitHi.dll > FsSplitHi.out
	$(Q)diff -u FsSplitHi.out.expected \
	  $(OUTPUT_DIR)/fs/FsSplitHi/FsSplitHi.out
	$(Q)touch $@

# These have hand-written targets with their own [all:] lines rather than a
# list entry, and each consults its own settings in its own recipe.
# Section 126.3.  [@@noextract_to] names a backend, and drops the definition
# only on that one.  Extracted twice, and each leg checks that the other leg's
# definition survived: an attribute that dropped everything would pass a
# one-sided test.
CUSTARD_TESTS += NoExtractTo
FLAGS_NoExtractTo = --custard_entry_module NoExtractTo
GREP_NoExtractTo += "noExtractTo_only_ocaml"
GREP_NoExtractTo += "noExtractTo_kept"
NOGREP_NoExtractTo += "only_c"
C_TESTS += NoExtractTo
CGREP_NoExtractTo += "NoExtractTo_only_c"
CGREP_NoExtractTo += "NoExtractTo_kept"
CNOGREP_NoExtractTo += "only_ocaml"

# Section 38.  Floating point.  The C test checks its own answers and returns
# a nonzero exit status if any is wrong; what the greps add is that the
# arithmetic is C arithmetic at the right *width* -- a Float32 literal without
# the suffix would be a double, computed at double precision and rounded once.
C_TESTS += Floats
CGREP_Floats += "static double Floats_area(double r)"
CGREP_Floats += "3.14159"
CGREP_Floats += "-0.0015"
CGREP_Floats += "1.5f"
CGREP_Floats += "static float Floats_sum32(float a, float b)"
CNOGREP_Floats += "FStar_Float64"
CNOGREP_Floats += "FStar_Float32"

# Section 63.  A floating-point library that is not FStar.Float32, opted in
# with [@@custard_float 32] on its type.  FloatLib.fst is the library and is
# not a test of its own; the cross-module lookup is the point, since that is
# the arrangement Kuiper and EverParse have and the one that makes the probe
# do work -- FloatOptIn mentions FloatLib.add, and the width has to be found
# from FloatLib.t in another module.
#
# The runnable half is the real assertion.  A grep for an operator cannot
# tell the operands apart, so [sub] and [div] -- which do not commute -- are
# checked by the program at run time instead: an operand swap exits 1.
C_TESTS += FloatOptIn
CGREP_FloatOptIn += "bool ok2 = ((1.5 - 2.5) < 0.0);"
CGREP_FloatOptIn += "bool ok3 = ((1.5 / 2.5) <= 0.61);"
# The other width, from the other module, and the [f] suffixes that keep it
# single precision (section 38): without them the sum would be computed at
# double and rounded once instead of twice.
CGREP_FloatOptIn += "bool ok5 = ((1.5f * 2.25f) == 3.375f);"
# Section 118.  [of_int] is a conversion, but at an argument the format holds
# exactly it folds to the literal -- which is the path ulib's derived [zero]
# and [one] take.  At 2^24+1 binary32 would round, so the cast stands.
CGREP_FloatOptIn += "bool ok6 = (3.0f == 3.0f);"
CGREP_FloatOptIn += "bool ok10 = ((float)16777217LL < 1000000000.0f);"
# Section 64.1.  [zero]/[one] are constants, not calls: an abstract [val zero]
# in a float library used to become an extern and a link error.  And
# [largest], which has [@@custard_extern], stays one -- a rule from a
# definition's own attributes beats the builtin table.
CGREP_FloatOptIn += "((0.0f + 1.0f) == 1.0f)"
CGREP_FloatOptIn += "\#include \"float.h\""
CGREP_FloatOptIn += "(1.0f < (FLT_MAX))"
# The whole point: the library's names do not survive as calls.  Before the
# attribute existed every one of these was an undefined FloatLib_* symbol.
CNOGREP_FloatOptIn += "FloatLib"

# Section 38.1.  The OCaml backend refuses a width it cannot represent -- at
# the value, not only at the type.  [ty] is reached only when the type is in
# a signature, so a program whose floats are all local to one function slipped
# past it and computed at binary64: the two backends returned different
# answers for this source, quietly.  A wrong answer with no diagnostic is
# worse than a refusal, so the check is at the literal and the operator too.
REJECT_TESTS += FloatHole
CODE_FloatHole = 368
EGREP_FloatHole += "FStar.Float32 has no OCaml representation"
EGREP_FloatHole += "silently compute at double precision"
# It must name the way out, since Float64 really does work on this backend.
EGREP_FloatHole += "codegen C"

# Sections 66 and 98.  The two 16-bit formats.  Narrow.fst declares binary16
# with [@@custard_float 16], BF16Lib.fst declares bfloat16 with the separate
# [@@custard_bfloat16] -- separate because [custard_float]'s contract is IEEE
# 754 by width and bfloat16 is not an IEEE 754 format.
#
# Custard does not implement either format: it emits calls into a vocabulary
# the program supplies, so what is checked is that an operator became a *call*
# and that a literal became a *bit pattern*: 1.5 is 0x3E00 = 15872 at
# binary16.  Narrow_stubs.h is the suite's portable reference implementation,
# reached through [@@custard_c_header] the way a consumer reaches its own.
# The program checks its own answers and exits nonzero if any is wrong, so the
# rounding is under test too -- 2049 is not representable at binary16 and
# ties-to-even sends it to 2048, which going through a double would not do.
C_TESTS += Narrow
CGREP_Narrow += "custard_f16_eq(custard_f16_add(CUSTARD_F16_LIT(15872U), CUSTARD_F16_LIT(16512U))"
CGREP_Narrow += "custard_f16_lt(custard_f16_sub(CUSTARD_F16_LIT(15872U), CUSTARD_F16_LIT(16512U))"
CGREP_Narrow += "custard_f16_of_i64((int64_t)2049)"
CGREP_Narrow += "custard_bf16_add(CUSTARD_BF16_LIT(16320U)"
# Section 125.5.  The special values are bit patterns at these widths too,
# and no <math.h> is involved: the struct has no NAN to borrow.
CGREP_Narrow += "CUSTARD_F16_LIT(32256U)"
CNOGREP_Narrow += "CUSTARD_NAN"
# Section 98.  The generated header carries the contract and no implementation:
# it names what the program must supply and stops the compile if it did not.
CGREP_Narrow += "\#ifndef CUSTARD_FLOAT16_DEFINED"
CGREP_Narrow += "\#error"
CGREP_Narrow += "which Custard does not implement"
CNOGREP_Narrow += "\#define CUSTARD_FLOAT16_DEFINED"
CNOGREP_Narrow += "typedef struct { uint16_t bits; } custard_f16;"
CNOGREP_Narrow += "custard__bits_of_f32"
CNOGREP_Narrow += "CUSTARD__F16_BIN"
# The operators must not have survived as C operators on a struct.
CNOGREP_Narrow += "CUSTARD_F16_LIT(15872U) + CUSTARD_F16_LIT(16512U)"

# Section 45.1.  A [@@custard_extern] target is emitted verbatim, and that
# includes a C keyword: the operand of a type-taking macro or of a C++
# template argument list often *is* one.  Kuiper's accumulator fragment is
# wmma::fragment<..., float> and there is no other spelling of float.  The
# external type path was already verbatim -- that is what lets Kuiper spell a
# fragment type as auto -- and this pins that the value path agrees.
C_TESTS += ExternKw
CGREP_ExternKw += "KW_SIZEOF(float)"
CGREP_ExternKw += "KW_SIZEOF(KW_FLOAT())"
CNOGREP_ExternKw += "float_"
$(OUTPUT_DIR)/ExternKw.dcexe $(OUTPUT_DIR)/ExternKw.dcxx: ExternKw_stubs.h

# Sections 66 and 98.  The 16-bit vocabulary reaches the generated header
# through [@@custard_c_header], so those includes have to be emitted above the
# contract block: below it, the #error fires and the compile stops, so the
# ordering is checked by cc and not by a grep.  This is the arrangement Kuiper
# needs, where custard_f16 has to become CUDA's __half for wmma::fragment to
# accept it.  NarrowOverride_stubs.h names its member [ovr] rather than
# [bits], so nothing here can accidentally agree with a definition Custard
# emitted -- which is now the stronger statement, since Custard emits none.
C_TESTS += NarrowOverride
CGREP_NarrowOverride += "NarrowOverride_stubs.h"
CGREP_NarrowOverride += "CUSTARD_F16_LIT(15872U)"
CNOGREP_NarrowOverride += "uint16_t bits;"

# Section 98.  A string literal that spells the 16-bit vocabulary is not a use
# of it: the file has to build without the #error.
C_TESTS += NarrowStrLit
CGREP_NarrowStrLit += "custard_f16"
CNOGREP_NarrowStrLit += "CUSTARD_FLOAT16_DEFINED"

# Section 66.  A global at a narrow width takes the *initializer* spelling,
# not the expression one: a compound literal has automatic storage duration
# and cannot initialize an object with static storage duration.
C_TESTS += NarrowG
CGREP_NarrowG += "static custard_f16 NarrowG_g = CUSTARD_F16_INIT(15872U);"
CNOGREP_NarrowG += "NarrowG_g = CUSTARD_F16_LIT"

# Section 123.  The counterpart of [Narrow]: a type mentioning a narrow float
# reaches the header whether or not any signature is public, so the header is
# the file that carries the contract -- and it still comes after the
# [@@custard_c_header] include, which is what makes the contract satisfiable.
# The two pins are file-scoped on purpose; [CGREP] is over the unit and could
# not tell the two arrangements apart.
C_TESTS += NarrowHdr
CHGREP_NarrowHdr += "\#ifndef CUSTARD_FLOAT16_DEFINED"
CHGREP_NarrowHdr += "custard_f16 lo;"

# Section 123.  Nothing public mentions a narrow float here, so the contract
# is in the source and a consumer who reads the header never sees it.
CHNOGREP_Narrow += "CUSTARD_FLOAT16_DEFINED"
CGREP_Narrow += "\#ifndef CUSTARD_FLOAT16_DEFINED"
CHNOGREP_NarrowG += "CUSTARD_FLOAT16_DEFINED"

# Section 123.  And the ordinary case: a program that uses neither gets
# neither, which is every program in this suite bar the three above.
CHNOGREP_KrmlBasic += "custard_unit" "CUSTARD_FLOAT16_DEFINED"

# Section 69.  An external type whose target is a *template*: the arguments
# go into placeholders instead of being dropped.  Three things are checked --
# that a type argument reaches the target as its own C spelling, that a value
# argument reaches it as a value, and that two instantiations of the same
# external type are two different C types.  Template_stubs.h gives the shape
# a C11 meaning so that the harness can run it; in CUDA the same output is a
# real template-id.
C_TESTS += Template
CGREP_Template += "tpl_fragment(tpl_matrix_a, 16, 16, 16, uint32_t, tpl_row_major)"
CGREP_Template += "tpl_fragment(tpl_matrix_b, 16, 16, 16, uint32_t, tpl_row_major)"
CGREP_Template += "tpl_bitset(64)"
# The value argument is spelled as a value, not with the width suffix Custard
# gives an ordinary literal: a non-type template parameter has a declared type
# and the argument is converted to it.
CNOGREP_Template += "tpl_bitset(64ULL)"
CNOGREP_Template += "tpl_bitset((size_t)64)"

# ... and a value argument that is not compile-time known is refused, rather
# than being pasted into a template-id the C++ compiler would reject.
REJECT_TESTS += TemplateBad
CODE_TemplateBad = 390
FLAGS_TemplateBad = --codegen C
EGREP_TemplateBad += "does not reduce to a constant"
EGREP_TemplateBad += "argument has to be a constant"

# ... and a template-id has no OCaml counterpart, so the OCaml backend says so
# rather than dropping the arguments.
REJECT_TESTS += TemplateML
CODE_TemplateML = 390
FLAGS_TemplateML = --codegen OCaml
EGREP_TemplateML += "templates reached the OCaml backend"
EGREP_TemplateML += "codegen C"

# Section 138, with the program of #4966.  No template anywhere, and a tower
# of type abbreviations reaching 3^10 distinct applications.  Rule 4d's scan
# (section 88) used to unfold all of them for every definition: 147,659
# normalizations and 16 seconds, for the same C.  Being slow is not being
# wrong, so the count of normalizations is asserted as well as the C.
C_TESTS += TemplateReach
all: $(OUTPUT_DIR)/TemplateReach.normcount
$(OUTPUT_DIR)/TemplateReach.normcount: $(CACHE_DIR)/TemplateReach.fst.checked $(FSTAR_EXE)
	$(call msg, "NORMCOUNT", TemplateReach)
	@mkdir -p $(OUTPUT_DIR)/normcount
	$(Q)$(FSTAR) --codegen C \
	  --profile_component FStarC.Custard \
	  --custard_main TemplateReach.main TemplateReach.fst \
	  -o $(OUTPUT_DIR)/normcount/TemplateReach.c > $@.out
	$(Q)n=$$(sed -n 's/^.*\tnorm\t(\([0-9]*\) calls)$$/\1/p' $@.out); \
	  test -n "$$n" || { echo "ERROR: no norm counter in $@.out"; exit 1; }; \
	  test "$$n" -lt 1000 || { echo "ERROR: TemplateReach made $$n normalizations (expected < 1000): something scans the abbreviation tower again"; exit 1; }
	$(Q)touch $@

# Section 70.1.  A type abbreviation is a library's published C type surface,
# and Custard unfolds abbreviations -- so nothing in the extracted code refers
# to the name, and it is dead by construction.  --custard_entry_module now
# roots one, which is where a library's interface is actually named.  The
# [iter_t] row is the one that made this a blocker: its body is a
# monomorphized instance, so without the typedef a consumer writes down the
# mangled name of an internal encoding (EverParse's section 65.4).
C_TESTS += TypeAbbrev
FLAGS_TypeAbbrev = --custard_entry_module TypeAbbrev
CGREP_TypeAbbrev += "typedef TypeAbbrev_point TypeAbbrev_handle_t;"
CGREP_TypeAbbrev += "typedef uint32_t TypeAbbrev_count_t;"
CGREP_TypeAbbrev += "typedef TypeAbbrev_cell__point TypeAbbrev_iter_t;"
# A proof-level abbreviation is erased, not emitted.
CNOGREP_TypeAbbrev += "TypeAbbrev_spec_t"

# Section 108.  The collapse of a one-field record is an unfolding too, so
# the name is left in the same position an abbreviation's is: referred to by
# nothing, and kept only by being a root.
C_TESTS += Newtype
FLAGS_Newtype = --custard_entry_module Newtype
CGREP_Newtype += "typedef uint64_t Newtype_wrapper;"
CGREP_Newtype += "typedef uint32_t Newtype_positive;"
CGREP_Newtype += "typedef Newtype_point Newtype_boxed;"
# Monomorphized first, so there is no parameter left to be unconstrained.
CGREP_Newtype += "typedef uint32_t Newtype_phantom__bool;"
# Rooting is for the collapsed case only.
CNOGREP_Newtype += "Newtype_unused"

C_TESTS += NewtypeDead
FLAGS_NewtypeDead = --custard_entry_module NewtypeDead
CGREP_NewtypeDead += "typedef uint64_t NewtypeDead_live;"
CNOGREP_NewtypeDead += "NewtypeDead_spect"

# Section 115.  The fourteen findings of round 45's validation report.  The
# OCaml-backend cases assert their answers by printing them, because every one
# of them was a *wrong answer* rather than a failure: the collision, the
# capture and the lost fallthrough all produce output, just not the output the
# source says.
CUSTARD_TESTS += KeyCollision SuffixCollision LocalErase KeyQual
# A [@@@monomorphize] range constant keys by its value.
CUSTARD_TESTS += MonoRange
CUSTARD_TESTS += SplitAny NestedInline RealizedField OcamlEscape
# The same, for a static quotation: its antiquotations belong in the key.
CUSTARD_TESTS += KeyQuote

# Section 116.  The erased thunk at a higher-order call site, the erased
# capture of a lifted local recursion, the [any] under an exception
# constructor, and eleven inline links.
CUSTARD_TESTS += ErasedThunk CaptureErase AnyException InlineDepth

# Section 117.  An [any]-laid-out value used as an [if] condition.  The
# condition is not a branch: what is asked of it is always a [bool].
CUSTARD_TESTS += AnyCond
FLAGS_AnyCond = --warn_error -367
# Both of these are *about* a value whose representation is [any]: the field
# behind a refutable split, and a realized abbreviation.  WARN_ANY escalating
# that to an error would make the cases unwritable.
FLAGS_SplitAny = --warn_error -367
FLAGS_RealizedField = --warn_error -367
# A class over a type constructor, which no target type can name.
FLAGS_CherryInlineDyn = --warn_error -367
# Section 116.  The exception payload's dependent field is the [any] under
# test; escalating it would make the case unwritable.
FLAGS_AnyException = --warn_error -367

# Section 115.  Short-circuit evaluation: [safe 0ul true] divides by zero if
# the delayed operand is evaluated, so the run is the assertion.
C_TESTS += CShortCircuit
FLAGS_CShortCircuit = --codegen C
# The temporary and its branch, rather than a hoisted one.
CGREP_CShortCircuit += "  if (!"

# Section 115.  Narrow modular arithmetic.  The run checks the value; the
# grep checks that it was computed somewhere the standard defines, which a
# non-sanitizing build cannot tell apart from the version that was wrong.
C_TESTS += UInt16Mul
FLAGS_UInt16Mul = --codegen C
CGREP_UInt16Mul += "(unsigned int)"

# Issue 4612.  A [let] bound to a constant is propagated like one bound to a
# variable, so the literal reaches every use and the binding is gone --
# including a definiens that only becomes a literal by constant folding.
C_TESTS += CConstLet
CEXTRA_CConstLet = CConstLet_stubs.c
CGREP_CConstLet = "CConstLet_sink((x + 64));" "CConstLet_sink((x + 65));" "CConstLet_sink(((uint32_t)66U));"
CNOGREP_CConstLet = "uint32_t n ="

# Section 115.  An arrow-valued global is a function pointer, and its arity
# has to be the pointer's, not the arrow's.  Extraction succeeding is half of
# this test; the [assume val] that keeps it a pointer is realized by the stub.
C_TESTS += ArrowUnitGlobal
FLAGS_ArrowUnitGlobal = --codegen C
CEXTRA_ArrowUnitGlobal = ArrowUnitGlobal_stubs.c
CGREP_ArrowUnitGlobal += "bool (*ArrowUnitGlobal_selected)(bool);"
CGREP_ArrowUnitGlobal += "ArrowUnitGlobal_selected(a)"

# Section 116.  Two fields that escape to one name.  The run checks the
# values; the grep checks that the two members are distinct, which the
# compiler would have said too -- "duplicate member" -- before the fix.
C_TESTS += CFields
FLAGS_CFields = --codegen C
CGREP_CFields += "uint32_t switch_;"
CGREP_CFields += "uint32_t switch__;"

# Section 116.  A generated equality helper against a source function of the
# name it would have taken.
C_TESTS += EqHelper
FLAGS_EqHelper = --codegen C --custard_entry EqHelper.pair__eq
CGREP_EqHelper += "uint32_t EqHelper_pair__eq(uint32_t x);"
CGREP_EqHelper += "static bool EqHelper_pair__eq_1(EqHelper_pair a, EqHelper_pair b)"

# Section 117.2.  A generated equality helper against an *external* whose
# target name is the one the helper would take.  The external's target is not
# spelled from an F* name, so a table built with c_name did not contain it.
C_TESTS += ExtEq
FLAGS_ExtEq = --codegen C
CEXTRA_ExtEq = ExtEq_stubs.c
CGREP_ExtEq += "extern int32_t ExtEq_pair__eq(int32_t);"
CGREP_ExtEq += "static bool ExtEq_pair__eq_1(ExtEq_pair a, ExtEq_pair b);"

# Section 119.  FStar.UInt128 and FStar.Int128 as C's __int128.  The program
# checks its own answers, because a grep can see the type but not whether
# [gte_mask] has its operands the right way round or whether an arithmetic
# shift is arithmetic.  The pins below are for the things only the emitted
# text can show: the spelling of a type <stdint.h> does not have, and the
# assembly of a constant C has no literal for.
C_TESTS += Wide128
CGREP_Wide128 += "static unsigned __int128 Wide128_big = (((unsigned __int128)0x123456789abcdef0ULL << 64) | (unsigned __int128)0xfedcba9876543210ULL);"
CGREP_Wide128 += "__int128 m1 = (~((__int128)0ULL));"
# The widening multiplication widens *first*: a 64-bit product cast afterwards
# would be the wrong number, and is the one a pair of uint64_t would give.
CGREP_Wide128 += "unsigned __int128 b = ((unsigned __int128)0x100000000ULL * (unsigned __int128)0x100000000ULL);"
# The masks are the rule's own at this width -- at 8 through 64 they are
# [let]s in the interface and compile like anything else.
CGREP_Wide128 += "custard_mask_d = (custard_mask_x ^ custard_mask_y);"
# And nothing is left of the F* representation: before section 119 this was a
# struct of two uint64_t with a page of long-hand arithmetic over it.
CNOGREP_Wide128 += "FStar_UInt128_uint128"
CNOGREP_Wide128 += "uint64_t low;"

C_TESTS += Union
FLAGS_Union = --custard_entry_module Union
# Section 113: one field is the member itself; two keep the struct.
CPAIR_Union += "  union {@    uint32_t L;"
CPAIR_Union += "    uint32_t L;@    uint64_t R;"
CPAIR_Union += "      uint32_t y;@    } A;"
CGREP_Union += "    uint32_t B;"
# Section 114: the member is the bare constructor name, suffix and all gone.
CGREP_Union += ".val.Just"
CGREP_Union += ".val.Some"
CNOGREP_Union += ".val.FStar_Pervasives_Native_Some"
CNOGREP_Union += "} FStar_Pervasives_Native_Some"

# Section 70.2.  An external type whose F* values are handles: a binding of
# one has to alias, or a write through it is lost.  Kuiper's section 62 --
# [auto acc = accFrags[i]; mma_sync(acc, ...)] wrote a copy that died at the
# end of the iteration, the accumulator chain folded away, and the kernel
# wrote zeros with no diagnostic anywhere.  A reference binding is C++, so
# this test runs through the C++ leg.
CXX_TESTS += RefBind
FLAGS_RefBind = --codegen C
CGREP_RefBind += "rb_cell &"
CGREP_RefBind += "rb_get((rb_slot))"
# A fresh value is a copy of nothing, so that binding is not a reference.
CNOPAIR_RefBind += "rb_cell &@rb_make"

# ... and the attribute means nothing without a target, so it is refused on a
# type Custard compiles itself.
REJECT_TESTS += RefBindBad
CODE_RefBindBad = 392
FLAGS_RefBindBad = --codegen C
EGREP_RefBindBad += "is on RefBindBad.cell, which is not an"

# ... and a reference binding is C++, so the OCaml backend says so rather than
# emitting a copy that compiles and is wrong.
REJECT_TESTS += RefBindML
CODE_RefBindML = 392
FLAGS_RefBindML = --codegen OCaml
EGREP_RefBindML += "reached the OCaml backend"
EGREP_RefBindML += "codegen C"

# ... and the one place a copy can still lose a write -- a parameter of a
# function Custard compiles itself -- is reported rather than left silent.
REJECT_TESTS += RefBindCopy
CODE_RefBindCopy = 391
FLAGS_RefBindCopy = --codegen C
EGREP_RefBindCopy += "a parameter is a copy"
EGREP_RefBindCopy += "make the callee external"

# Section 68.  A protocol constant is part of a C API in a way a variable
# cannot be: a [#define] is a constant expression, so it can be a [case]
# label, can initialize an object with static storage duration, and is
# visible to [#if].  karamel has always emitted these as macros, uppercased,
# and consumers write C against that spelling, so Custard matches it exactly.
C_TESTS += Macro
# The constants are the API; without an entry module nothing reaches them
# from [main] and whole-program reachability drops them (section 64.4).
FLAGS_Macro = --custard_entry_module Macro
CGREP_Macro += "\#define MACRO_MAJOR_TYPE_UINT64 (0U)"
CGREP_Macro += "\#define MACRO_MAX_SIMPLE_VALUE (23U)"
CGREP_Macro += "\#define MACRO_INTERNAL_LIMIT (65535U)"
# No cast in the body: a cast is not usable in [#if], which is one of the
# three reasons to want the macro at all.
CNOGREP_Macro += "\#define MACRO_MAJOR_TYPE_UINT64 ((uint8_t)0U)"
# A macro has no linkage, so an [extern] declaration beside it would declare
# a different object -- and the macro would then rewrite that declaration.
CNOGREP_Macro += "extern uint8_t MACRO_MAJOR_TYPE_UINT64"
CNOGREP_Macro += "Macro_major_type_uint64"
# A reference to a macro is a reference to its body, so it is itself a
# constant expression and a global initialized from one needs no startup
# assignment.
CGREP_Macro += "uint8_t Macro_table = MACRO_MAX_SIMPLE_VALUE;"
# Section 68.  A [@@Comment] on a macro is written before its [#define]:
# karamel does, and 3D puts a module's doc comment on its first declaration,
# which is often a [#define].
CHGREP_Macro += "/* the largest simple value */"
CGREP_Macro += "/* the internal limit */"
CNOGREP_Macro += "custard_init_globals"
# EverParse's section 65.1.  The three uses, compiled rather than grepped, in
# a separate translation unit that sees only the generated header -- which is
# what a consumer is.  The [#if] probe is deliberately written against a
# *non-zero* constant: with the macro absent the preprocessor reads
# [MACRO_MAJOR_TYPE_UINT64 == 0] as [0 == 0], so a zero-valued constant tests
# as passing either way and the failure is invisible to the natural test for
# it.
CEXTRA_Macro = Macro_probe.c

# ... and one whose body C cannot evaluate is refused, rather than being
# emitted as something the preprocessor would paste in unevaluated.
REJECT_TESTS += MacroBad
CODE_MacroBad = 389
FLAGS_MacroBad = --codegen C --custard_entry_module MacroBad
EGREP_MacroBad += "but its value is not a constant"
EGREP_MacroBad += "Drop the attribute"

# Section 63.1.  A width Custard does not implement is refused at the
# attribute, not at the first use of the type: 386 names the mistake, where
# 368 would name the type and point at another module.
REJECT_TESTS += FloatWidth
CODE_FloatWidth = 386
EGREP_FloatWidth = "The accepted widths are 16, 32 and 64"

# Section 63.2.  An unrecognized name in a float module becomes an external
# on purpose -- bit_eq and to_string are meant to be -- so a misspelling of
# the vocabulary is silent until the linker sees it.  [eq] is the one name
# worth catching, because [ieee_eq] is spelled that way to say which
# equality is meant.  The diagnostic is the product.
REJECT_TESTS += FloatEq
CODE_FloatEq = 387
EGREP_FloatEq = "Did you mean to name it \[ieee_eq\]"

# Section 63.3.  A polymorphic [assume val] is realized once per
# instantiation.  This was error 368 -- and the message told the reader to
# report a compiler bug -- because the declaration path read its own type raw
# instead of going through [external_ty] as the other two ways of reaching an
# external already did.
#
# Both greps together are the assertion.  Either name alone would still be
# there if the two instantiations had collapsed into one symbol; what says
# they did not is that there are two, differing in the type they mangle.
# PolyExtern_stubs.c would not compile against a collapsed signature either,
# so the link is a check and not just a formality.
C_TESTS += PolyExtern
CEXTRA_PolyExtern = PolyExtern_stubs.c
CGREP_PolyExtern += "extern uint32_t PolyExtern_identity__t(uint32_t);"
CGREP_PolyExtern += "extern PolyExtern_pair PolyExtern_identity__pair(PolyExtern_pair);"
CGREP_PolyExtern += "uint32_t x = (PolyExtern_identity__t("
# No leftover type parameter: the variable was substituted away, not passed.
CNOGREP_PolyExtern += "void *"

# Section 38.6.  Not Floats: karamel's constant folder reads a float constant
# with Z.of_string.  Every operand in FloatsKrml is a variable.
# Section 40.  Half and bfloat16 with no compiler change: an extern type
# and extern functions, in the shape of nvcc's <cuda_fp16.h>.  What is pinned
# is that no definition is emitted for either type, that the C names in the
# attributes are the ones used, and that the types survive monomorphization
# and the layout analysis like any other.
C_TESTS += Half
CGREP_Half += "include \"Half_stubs.h"
CGREP_Half += "__half p_h;"
CGREP_Half += "__nv_bfloat16 p_b;"
CGREP_Half += "Half_twice__half((__hadd), p.p_h)"
CGREP_Half += "Half_twice__bfloat16((__hadd_bf), p.p_b)"
CGREP_Half += "static __half Half_twice__half(__half"
CNOGREP_Half += "Half_half"
CNOGREP_Half += "Half_bfloat16"

# Section 39.  A literal is a value and the base it was written in, and the
# generated code shows the reader the base he wrote.  0xff and 255 are the
# same number, so a pattern in one base matches a scrutinee in the other, and
# -0.0 keeps its sign because a float has one.
C_TESTS += LitBase
# Section 59: the base survives the cast removal, which is the whole point
# of this test -- and the patterns are anchored now, because a bare "0xff"
# would also be matched by the tail of the 64-bit literal below.  That one
# keeps its suffix: its value is past what C guarantees an int holds, so
# without the suffix it would have no type at all.
CGREP_LitBase += "== 0xff)"
CGREP_LitBase += "== 255)"
CGREP_LitBase += "0xffffffffffffffffULL"
CGREP_LitBase += "= -0.0;"
CGREP_LitBase += "0.0015"
CNOGREP_LitBase += "1.5e-3"

# Section 43.1-43.2.  Every base F* can write, on two backends that cannot
# necessarily write it back.  LitBase covered only hex and decimal -- the two
# bases whose F* and C spellings coincide -- so it could not see either bug.
#
# The assertions that matter are inside the program: main checks each value and
# returns which one was wrong.  Both bugs were silent, and one of them (karamel
# reading a leading-zero octal back as decimal) produces a spelling a grep
# would have accepted.
C_TESTS += LitOct
KRML_TESTS += LitOct
# Section 59: bases survive the cast removal; anchored for the same reason.
CGREP_LitOct += "== 017)"
CGREP_LitOct += "= 0xf;"
CNOGREP_LitOct += "0o17"
CNOGREP_LitOct += "0b1010"

# Section 43.3.  A binary32 literal that reaches the C compiler without its
# suffix is a binary64 literal with a cast in front of it, and the two do not
# always name the same float.  Run on both backends: the direct one has always
# written the suffix, and this pins that it keeps doing so.
C_TESTS += LitF32
KRML_TESTS += LitF32
CGREP_LitF32 += "7038531f"

# Section 44.2.  F*'s equality on strings is equality of contents; C's [==] on
# a [const char *] is equality of addresses.  Both the match and the operator
# emitted the latter.
#
# main compares strings that came off the heap, and that is the whole test: a
# program whose strings are all literals exits 0 either way, because the C
# compiler pools literals and the two addresses then agree by accident.
C_TESTS += PatStr
CGREP_PatStr += "strcmp(s, \"a\") == 0"
CGREP_PatStr += "strcmp(a, b) == 0"
CGREP_PatStr += "strcmp(a, b) != 0"
CNOGREP_PatStr += "s == \"a\""

# Section 44.1.  The same match through karamel, which has no pattern node for
# a string constant and used to substitute one that matches everything.
# Section 48.3.  The negative control for the desugaring above: a string
# constant nested inside another pattern is not a flat string match, so it
# still reaches krml_pat and is still refused.  The NOEGREP pins the other
# half: krml_pat's message must keep pointing at the direct C backend, which
# does accept a nested string pattern.
REJECT_TESTS += PatStrNest
FLAGS_PatStrNest += --codegen KrmlC
CODE_PatStrNest := 368
EGREP_PatStrNest += "a string pattern has no karamel representation"
NOEGREP_PatStrNest += "if-chain"

# Section 48.3.  Was a reject test for two rounds; the krml backend now
# desugars a string match into an if-chain over __eq__Prims_string, so it
# runs.  It gets its strings from a malloc-ing extern for the same reason
# PatStr does: a program whose strings are all literals cannot see a
# comparison that is wrong (section 44.2).
KRML_TESTS += PatStrKrml

# Section 45.1-45.2.  A TensorCore-shaped program: nothing but externals, whose
# C names are not F* identifiers, plus the source-level decorations a CUDA
# kernel is made of.
#
# A value target used to be run through [sanitize], which turns Kuiper's
# wmma::mma_sync into wmma__mma_sync -- a name that does not exist.  The type
# path had always been verbatim, which is why the type beside the call worked.
C_TESTS += TensorC
CGREP_TensorC += "tc_auto_ref a = (TC_NS(mk_a)())"
CGREP_TensorC += "return (TC_NS(sum)(a, c));"
CNOGREP_TensorC += "TC_NS_"
CNOGREP_TensorC += "tc_auto_ref_"
# The decoration goes on the definition *and* on the prototype, and exactly
# once on each: F* records an attribute on the sigelt and on the letbinding,
# and two __global__s is a syntax error rather than a redeclaration.
CGREP_TensorC += "/* __global__ */"
CGREP_TensorC += "/* end kernel */"
CGREP_TensorC += "/* A kernel, decorated from source. */"

# Section 45.3.  An external through karamel.  The declaration used to carry
# the custard_extern target and the call site the F* name, so the TU declared
# one symbol and called another, and the custard_c_header include was absent
# besides.  Linking is the assertion.
KRML_TESTS += KrmlExt

# Section 45.2.  A [@@CMacro] on an [assume val], through karamel.  The
# external was emitted with an empty flag list, so karamel saw a function
# where the target has a macro and spelled the reference as a function name.
# Linking and running is the assertion.  karamel still emits an [extern]
# prototype for a macro external, so the stub header is included only from
# Custard.c, after Custard.h: the prototype must not be macro-expanded, but
# the call must be.
KRML_TESTS += KrmlMacro
KRMLFLAGS_KrmlMacro := -add-include 'Custard.c:"KrmlMacro_stubs.h"'

# Section 31.4: a global [rename_let] through karamel.  The declaration and
# every use of it are named exactly, unprefixed, as in the direct backend.
KRML_TESTS += GlobalRenameKrml
KGREP_GlobalRenameKrml += "renamed_step(" "renamed_limit"

# The same refusals as the direct backend's: an unavailable name, and one
# name requested twice.
REJECT_TESTS += GlobalRenameKrmlInvalid GlobalRenameKrmlCollision
CODE_GlobalRenameKrmlInvalid = 374
FLAGS_GlobalRenameKrmlInvalid = --codegen KrmlC
EGREP_GlobalRenameKrmlInvalid = "available C/C++ identifier"
CODE_GlobalRenameKrmlCollision = 374
FLAGS_GlobalRenameKrmlCollision = --codegen KrmlC
EGREP_GlobalRenameKrmlCollision = "same_name" "Two declarations cannot share one C name"

# A [@@CIfDef] flag through karamel: the attribute reaches karamel's own
# [IfDef], so the test compiles to [#if] rather than to a read of a symbol
# nothing defines.  Linking and running is the assertion.
KRML_TESTS += KrmlIfDef

# Section 65.  An external belongs to its own module's file, not to the file
# of the first thing its type mentions.
all: $(OUTPUT_DIR)/KsHi.csplit
CSGREP_KsHi += "KsExt.h@KsExt_sum"
CSNOGREP_KsHi += "KsLo.h@KsExt_sum"

KRML_TESTS += FloatsKrml

# The same arithmetic on the OCaml backend, where a Float64 is OCaml's float.
CUSTARD_TESTS += FloatsML
GREP_FloatsML += "( +\. )"
NOGREP_FloatsML += "FStar_Float64"

# FStar.Pprint: PPrint on OCaml, ulib/FStar.Pprint-c.cherry.fst on Cherry.
CUSTARD_TESTS += PrettyDoc

# FStar.String: Batteries' UTF-8 functions on OCaml,
# ulib/FStar.String-c.cherry.fst on Cherry.
CUSTARD_TESTS += StringLib

# Section 38.  OCaml's float is binary64 and there is no binary32 to round to,
# so a single-precision program is refused rather than computed at the wrong
# precision.
REJECT_TESTS += FloatSingle
CODE_FloatSingle = 368
EGREP_FloatSingle += "no OCaml representation"
EGREP_FloatSingle += "binary32"

# of_literal's argument becomes a constant in the generated code, so it is
# checked against a grammar rather than pasted through.
REJECT_TESTS += FloatLit
CODE_FloatLit = 380
EGREP_FloatLit += "is not a floating-point literal"

# Section 125.7.  string_of_exn is Printexc.to_string, so the OCaml name
# Custard picks for an exception is observable -- the only mangled name that
# is.  Three cases in one program: [B] is unambiguous and keeps its plain
# identifier, [A] collides with ExnNameLib's and both stay mangled, and
# [Not_found] is unambiguous among the program's own exceptions and still
# stays mangled because it is one of OCaml's.  The .out.expected is the whole
# assertion; the greps pin the declarations, since a wrong declaration and a
# wrong reference would agree with each other and still run.
CUSTARD_TESTS += ExnName
GREP_ExnName += "exception B"
GREP_ExnName += "exception ExnName_A"
GREP_ExnName += "exception ExnNameLib_A"
GREP_ExnName += "exception ExnName_Not_found"
NOGREP_ExnName += "exception A"
NOGREP_ExnName += "exception Not_found"

# [Failure? e] on an [exn] used to be extracted as [true]:
# [Normalize.disc_proj_lb] took [exn] for a type with one constructor.
CUSTARD_TESTS += ExnDiscrim

# Sections 125.8 and 125.9.  Three legacy bug reports, each a value of type
# [any] reaching a position that needs a real type, each of which used to
# produce OCaml that did not compile.  The .out.expected is the assertion:
# every line is a value that had to survive a coercion.  The greps pin the
# two shapes that are invisible in the output -- the inner match section 115
# splits out of a tuple pattern under an [any] field, and the absence of one
# where the field's type is concrete.
# Section 125.10.  An effect carrying [@@erasable] makes every computation in
# it proof-level whatever its result type says, and such an effect is usually
# defined with a representation, so it is reifiable too -- reifying it built
# the representation of a value that does not exist and the definition was
# emitted as `() : int`, which does not compile.  The greps are the whole
# assertion: the three Spec definitions have unit results and empty bodies,
# the Plain one keeps its int, and no reference to the assumed spec_int
# survives.  The run is there because a program that does not compile cannot
# reach its own output.
# Section 126.6.  A lambda binder of no representation, and a call that
# over-applies a head that returns one.  Both come from type-level matches.
CUSTARD_TESTS += AnyLambda
# The whole point of the test is a value with no representation, so the
# suite-wide escalation of warning 367 is off for it.
FLAGS_AnyLambda = --warn_error -367
GREP_AnyLambda += "Obj.magic"

# Section 127.  A partial application that erasing the last binder would have
# turned into a saturated one: the thunk has to be run by [ext], not by the
# [spawn] that builds it, so the order of the two lines is the assertion.
CUSTARD_TESTS += ThunkArity

# Section 3.1.  A definition with no [Poly] binder takes no parameter once
# specialized: unless its codomain is pure, it is given a [unit] one.  The
# GREPs are that every one of them is still specialized.
CUSTARD_TESTS += MonoThunk
GREP_MonoThunk = "monoThunk_say__uint_to_t_1 (" "monoThunk_greet__Mkgreeter (" \
                 "monoThunk_double__uint_to_t_4 :"

# Section 5.2, in the two places that were reaching a backend with a free
# name: a *pattern* whose sub-pattern is deleted, and a *binder* -- top-level
# or lambda -- that is dropped.  Both are rebound to [()], which [Simplify]
# then substitutes away; the test is that the output compiles and runs, since
# what went wrong was an unbound name rather than a wrong answer.
CUSTARD_TESTS += PatDropUnit
CUSTARD_TESTS += AbsDropFree

# Section 122.3.1.  A type variable whose F* name ends in a quote: ['t'] is a
# character literal to OCaml's lexer and an undefined parameter to F#.  The
# escape is the same on both backends and has to be injective, so the module
# has a [t'] *and* a [t_] and the greps pin that the two stay apart.
CUSTARD_TESTS += TyvarQuote
GREP_TyvarQuote += "('t_, 't__)"
NOGREP_TyvarQuote += "'t'"
FS_TESTS += TyvarQuote
FSGREP_TyvarQuote += "<'t_, 't__>"
FSNOGREP_TyvarQuote += "'t'"

# An application whose head is a [match] whose arms are lambdas.  No backend
# has closures, so the argument has to meet the arm where beta can fire; the
# C leg is the one that cannot emit an arm as a value, and the run pins that
# the commuting conversion did not change which arm is taken.
C_TESTS += MatchFun
# The arms are beta-reduced where they stand, so the emitted function is two
# returns and holds no function value at all.
CGREP_MatchFun += "if (c == MATCHFUN_A) {"
CPAIR_MatchFun += "if (c == MATCHFUN_A) {@return (m + n);"
CNOGREP_MatchFun += "(*"

# Section 77.5.  [--custard_no_unfold] keeps an abbreviation of an applied
# type so that the instance carries the name the program gave it.
# [byte_pair] is named to the flag and must survive; [flag_pair] is the
# control and must unfold as every abbreviation does by default.
CUSTARD_TESTS += NoUnfold
FLAGS_NoUnfold = --custard_no_unfold NoUnfold.byte_pair
GREP_NoUnfold += "type noUnfold_byte_pair = (FStar_UInt8.t) noUnfold_pair"
GREP_NoUnfold += "let noUnfold_swap (p : noUnfold_byte_pair) : noUnfold_byte_pair"
NOGREP_NoUnfold += "noUnfold_flag_pair"
CUSTARD_TESTS += NoUnfoldNewtype

C_TESTS += CNoUnfold
FLAGS_CNoUnfold = --custard_entry CNoUnfold.swap \
                 --custard_entry CNoUnfold.swapf \
                 --custard_entry CNoUnfold.increment \
                 --custard_entry CNoUnfold.apply \
                 --custard_entry CNoUnfold.swap_named \
                 --custard_entry CNoUnfold.cli_identity \
                 --custard_entry CNoUnfoldIface.identity \
                 --custard_no_unfold CNoUnfold.cli_word
CHGREP_CNoUnfold += "typedef uint32_t CNoUnfold_word;"
CHGREP_CNoUnfold += "typedef CNoUnfold_word (*CNoUnfold_callback)(CNoUnfold_word);"
CHGREP_CNoUnfold += "CNoUnfold_byte_pair CNoUnfold_swap(CNoUnfold_byte_pair p);"
CHGREP_CNoUnfold += "CNoUnfold_word CNoUnfold_apply(CNoUnfold_callback f, CNoUnfold_word x);"
CHGREP_CNoUnfold += "typedef uint16_t CNoUnfold_cli_word;"
CHGREP_CNoUnfold += "CNoUnfold_cli_word CNoUnfold_cli_identity(CNoUnfold_cli_word x);"
CHGREP_CNoUnfold += "typedef uint32_t CNoUnfoldIface_word;"
CHGREP_CNoUnfold += "CNoUnfoldIface_word CNoUnfoldIface_identity(CNoUnfoldIface_word x);"
CHGREP_CNoUnfold += "typedef CNoUnfold_pair__uint32 CNoUnfold_named_pair__uint32;"
CHGREP_CNoUnfold += "CNoUnfold_named_pair__uint32 CNoUnfold_swap_named(CNoUnfold_named_pair__uint32 p);"
CNOGREP_CNoUnfold += "CNoUnfold_flag_pair" "CNoUnfold_unused_word"

# A match through a [NoUnfold] abbreviation names its body's constructors.
C_TESTS += CNoUnfoldMatch

$(OUTPUT_DIR)/CNoUnfold.dc: $(CACHE_DIR)/CNoUnfoldIface.fst.checked

REJECT_TESTS += NoUnfoldAttrValue NoUnfoldAttrBinder NoUnfoldAttrType
FLAGS_NoUnfoldAttrValue = --codegen C --warn_error @371
CODE_NoUnfoldAttrValue = 371
EGREP_NoUnfoldAttrValue = "not a type abbreviation"
FLAGS_NoUnfoldAttrBinder = --codegen C --warn_error @371
CODE_NoUnfoldAttrBinder = 371
EGREP_NoUnfoldAttrBinder = "on the parameter x"
FLAGS_NoUnfoldAttrType = --codegen C --warn_error @371
CODE_NoUnfoldAttrType = 371
EGREP_NoUnfoldAttrType = "not a type abbreviation"

CUSTARD_TESTS += ErasableEff
# --custard_main alone would root only what [main] reaches, and what this test
# is about is precisely the definitions that reach nothing because they were
# erased.
FLAGS_ErasableEff = --custard_entry_module ErasableEff
GREP_ErasableEff += "let erasableEff_use_spec (tmp : unit) : unit"
GREP_ErasableEff += "let erasableEff_use_spec_arg (n : Prims.int) : unit"
GREP_ErasableEff += "let erasableEff_spec_int (tmp : unit) : unit"
GREP_ErasableEff += "let erasableEff_use_plain (tmp : unit) : Prims.int"
GREP_ErasableEff += "let erasableEff_plain_int (tmp : unit) : Prims.int"
NOGREP_ErasableEff += "use_ghost"

CUSTARD_TESTS += AnyPat
FLAGS_AnyPat = --warn_error -367
GREP_AnyPat += "| (y, z) -> (AnyPat_PStrings"
GREP_AnyPat += "| { u__0 = s; u__1 = z; _ } -> (AnyPat_BString"
GREP_AnyPat += "u__2 = (z, tmp); _ } -> (AnyPat_PNats (z, z))"
NOGREP_AnyPat += "Obj.magic (Obj.magic"

# Section 125.5.  [nan] and [inf] are of_literal's two non-decimal spellings.
# Seventeen checks of the two IEEE 754 properties a program can actually
# observe -- a NaN is unordered with everything including itself, an infinity
# is ordered above every finite value -- run on every backend that has a
# binary64, and reported through the exit code because direct-to-C has no
# FStar.IO.  The C pins are on the *macros*: emitting NAN and INFINITY bare
# would compile identically, and the whole point of the macro names is that
# [mentions_float_special] can find them without matching a generated
# identifier.
CUSTARD_TESTS += FloatSpecial
C_TESTS       += FloatSpecial
FS_TESTS      += FloatSpecial
CGREP_FloatSpecial   += "\#define CUSTARD_NAN NAN"
CGREP_FloatSpecial   += "\#define CUSTARD_INF INFINITY"
CGREP_FloatSpecial   += "\#include <math.h>"
CGREP_FloatSpecial   += "(-CUSTARD_INF)"
# The support block goes only into the file that mentions the names, and
# nothing in this program is public, so that file is the source and not the
# header.
CHNOGREP_FloatSpecial += "CUSTARD_NAN"
NOGREP_FloatSpecial  += "nan_"
GREP_FloatSpecial    += "Stdlib.nan"
GREP_FloatSpecial    += "Stdlib.neg_infinity"

# The other half: karamel carries the literal as text and has no spelling for
# either value, so the crossing is refused -- naming the backend that does
# accept it, which section 46.3 says is a fact about the site.
REJECT_TESTS += FloatSpecialKrml
FLAGS_FloatSpecialKrml += --codegen KrmlC
CODE_FloatSpecialKrml := 368
EGREP_FloatSpecialKrml += "a NaN literal has no karamel representation"
EGREP_FloatSpecialKrml += "does accept it"

# Section 46.1/46.2.  FStar.Char.char is uint32_t on both C paths.  Both tests
# check their own answer rather than grepping for a spelling (section 43.2):
# ChrLit computes 97 from the constant 'a', ChrTy from a char parameter.
C_TESTS    += ChrLit
KRML_TESTS += ChrLit
# Section 59: the constant no longer carries a cast in a converting
# position, so what pins "char is uint32_t" here is the signature -- which
# says it once for the whole function rather than once per literal, and is
# the stronger assertion.  That 97 is the right *value* is checked by the
# program, as the comment above says.
CGREP_ChrLit += "static uint32_t ChrLit_letter(void)"
CGREP_ChrLit += "return 97;"

# Section 46.2.  No character constant anywhere -- a char in argument position
# alone used to produce a header that would not compile.  The absent typedef
# is pinned because its presence was the bug.
C_TESTS    += ChrTy
KRML_TESTS += ChrTy
CNOGREP_ChrTy += "FStar_Char_char_s"

# Section 46.3.  A [try] whose body never raises.  The krml backend used to
# translate it to a bare abort, discarding the protected call; it is now
# refused, so this is a reject test on that backend.  The NOEGREP pins the
# other half of 46.3: the direct C backend refuses an exception handler too,
# so the diagnostic must not send the reader there.
REJECT_TESTS += TryOk
FLAGS_TryOk += --codegen KrmlC
CODE_TryOk := 368
EGREP_TryOk += "an exception handler has no karamel representation"
NOEGREP_TryOk += "does accept it"

# Section 49.3.  Erasure silently changes an external's arity.  A *pure*
# [unit -> unit] parameter computes nothing, so Custard drops it, and the
# emitted call no longer matches the C prototype that Custard cannot see.
# Warning 382 is the only place that can be noticed.  The same test pins the
# carve-out: the [erased] parameter of [run_g] is erasure the author asked
# for, and naming it here would make section 47.2's idiom unusable, so the
# NOEGREP requires the diagnostic to name [cb] and not [w].
REJECT_TESTS += ExternErase
CODE_ExternErase := 382
EGREP_ExternErase += "external ExternErase.run: cb"
NOEGREP_ExternErase += "ExternErase.run_g"

# Section 5.1, the other half of the same story: what the arity disagreement
# does when it is not reported.  A [Dropped] binder is deleted from every
# call, so a declaration that keeps it is one parameter longer than the call
# -- and [major]'s codomain is an abbreviation, which is what makes the two
# sides split the spine differently in the first place.  Compiling is the
# assertion; the greps pin that the emitted prototypes are the header's.
C_TESTS += ExternDrop
CGREP_ExternDrop += "include \"ExternDrop_stubs.h"
CGREP_ExternDrop += "ed_major(((uint32_t)1U))"
CGREP_ExternDrop += "ed_scale(((uint32_t)3U))"
CNOGREP_ExternDrop += "ExternDrop_major" "ExternDrop_scale"

# Section 47.2.  An indexed custard_extern type, with the configuration
# chosen by a typeclass whose indices are all erased -- the shape the
# TensorCore fragment API has.  Checks its own answer: 0 + 2*3 = 6.
C_TESTS    += FragCfg
CGREP_FragCfg += "fc_mma("
CNOGREP_FragCfg += "FragCfg_frag"

# Section 51.3.  A prologue that follows the call graph, and section 51.5:
# the callees are copied once per distinct prologue, and only the copies are
# decorated.  [only] and [deep] are reached from the two seeds alone, so the
# originals go; [both] is reached from host code too, so its original stays,
# undecorated; [host_only] is reached from neither seed and [opt_out] has a
# prologue of its own, so neither is copied.  The strings are not CUDA's on
# purpose -- Custard does not read them, and a test spelling __device__ would
# be checking a spelling.
C_TESTS += DevClosure
CGREP_DevClosure += "/*ENTRY*/" "/*EXCL*/" "/*target(avx2)*/" \
                    "DevClosure_both(" "DevClosure_host_only("
# An original that only the seeds called is gone; nothing else is copied.
CNOGREP_DevClosure += "DevClosure_only(" "DevClosure_deep(" "DevClosure_down(" \
                      "DevClosure_opt_out__" "DevClosure_host_only__"
# Which function got which prologue is the whole test, and a prologue sits on
# the line before the definition it decorates, so the assertions are on pairs
# of lines rather than on lines.  CPAIR_<t> is `A@B', asserting that some A is
# immediately followed by a B; CNOPAIR_<t> asserts that none is.
CPAIR_DevClosure   += "/*EXCL*/@DevClosure_only__EXCL(" \
                      "/*EXCL*/@DevClosure_deep__EXCL(" \
                      "/*EXCL*/@DevClosure_both__EXCL(" \
                      "/*target(avx2)*/@DevClosure_only__avx2(" \
                      "/*target(avx2)*/@DevClosure_deep__avx2(" \
                      "/*target(avx2)*/@DevClosure_both__avx2(" \
                      "/*target(avx2)*/@DevClosure_down__avx2(" \
                      "/*OPT_OUT*/@DevClosure_opt_out(" \
                      "/*ENTRY*/@DevClosure_kernel("
CNOPAIR_DevClosure += "/*EXCL*/@DevClosure_both(" \
                      "/*target(avx2)*/@DevClosure_both(" \
                      "/*EXCL*/@DevClosure_host_only" \
                      "/*target(avx2)*/@DevClosure_host_only" \
                      "/*EXCL*/@static uint32_t DevClosure_host_g"
# Section 51.5.  A global is neither copied nor marked, even when seeds
# with different prologues both read it.
CNOPAIR_DevClosure += "/*EXCL*/@static uint32_t DevClosure_gk" \
                      "/*target(avx2)*/@static uint32_t DevClosure_gk"

# Section 51.6.  The seed and its copies are wrapped in [#if], the caller
# tests a [custard_c_ifdef] flag, and every prologue is an [#error], so the
# C compiler is the assertion that nothing escaped the guard.
C_TESTS += DevGuard
CGREP_DevGuard += "\#if defined(CUSTARD_TEST_NO_SUCH_ARCH)" "\#else" "\#if 1" \
                  "DevGuard_helper__error_copy_escaped_its_guard(" \
                  "    (void)x;" "    (void)z;"
CPAIR_DevGuard += "\#if defined(CUSTARD_TEST_NO_SUCH_ARCH)@\#error seed escaped"
# A flag used as anything but the whole condition of an [if].
REJECT_TESTS += DevGuardBad
CODE_DevGuardBad = 398
FLAGS_DevGuardBad := --codegen C

# Section 53.3.  One C symbol, two prototypes.  Warning 367's own advice used
# to end here, and following it alone gives a file that does not compile; the
# fix is [@@custard_c_header], which is also the answer for a variadic macro.
# Section 117.3.  A definition whose C name is an external's target.  Nothing
# renames either, and the generated file would define a symbol the program had
# declared foreign -- which no C compiler and no linker objects to.
REJECT_TESTS += ExtOwn
CODE_ExtOwn := 374
# [helper] is public: a static one would just be renamed (NameClash).
FLAGS_ExtOwn := --codegen C --custard_entry ExtOwn.run --custard_entry ExtOwn.helper
EGREP_ExtOwn += "both named \`ExtOwn_helper'"
EGREP_ExtOwn += "custard_extern"

# Section 117.2.  The same collision reached through --custard_c_no_prefix,
# which is where the rename table has to know the name is taken.
REJECT_TESTS += ExtNoPfx
CODE_ExtNoPfx := 374
FLAGS_ExtNoPfx := --codegen C --custard_c_no_prefix ExtNoPfx \
                  --custard_unit ExtNoPfx --custard_entry_module ExtNoPfx
EGREP_ExtNoPfx += "would name ExtNoPfx.helper \`helper'"

# Section 117.3.  A definition spelled like the generated initializer.
REJECT_TESTS += InitName
CODE_InitName := 374
FLAGS_InitName := --codegen C --custard_unit InitName \
                  --custard_entry_module InitName
EGREP_InitName += "the generated initializer and InitName.init_globals"

REJECT_TESTS += ExtDup
CODE_ExtDup := 384
FLAGS_ExtDup := --codegen C
EGREP_ExtDup += "the external target \`KCALL2' is declared twice"
EGREP_ExtDup += "custard_c_header"
NOEGREP_ExtDup += "has no C representation"

# Section 53.1.  A unit-returning function passed as a value.  The suite
# compiles with -Werror, so the mismatch between the pointer type and the
# definition is a build failure and needs no grep -- but one is pinned anyway,
# because "compiles" would also be satisfied by dropping the parameter from
# both ends for the wrong reason.
C_TESTS += UnitPtr
CGREP_UnitPtr += "void (*f)(uint32_t)"
CNOGREP_UnitPtr += "custard_unit (*"

# Section 50.1.  A source variable named [scrut], which is the name section
# 48.3's desugaring invented for its scrutinee binder without freshening it.
# Checks its own answers, so the capture is a nonzero exit and not a grep.
KRML_TESTS += ScrutCap

# Section 50.2.  The KrmlRust leg, which this directory did not have: every
# string test above runs on exactly one of the two backends the code under
# test is shared by.  [PatStrR] is section 48.3's desugaring, which is C-only
# because [__eq__Prims_string] is; [StrEqK] is the older half, a plain [=] on
# strings, which crashed karamel's Rust backend before there was a
# desugaring to blame.  Both must now refuse rather than crash.
RUSTREJECT_TESTS += PatStrR
CODE_PatStrR := 368
EGREP_PatStrR += "a string pattern has no representation in karamel's Rust"
EGREP_PatStrR += "--codegen KrmlC"
NOEGREP_PatStrR += "has no karamel representation"

RUSTREJECT_TESTS += StrEqK
CODE_StrEqK := 368
EGREP_StrEqK += "__eq__Prims_string"
EGREP_StrEqK += "--codegen KrmlC"


# Section 54.1.  The three PrintKrml behaviours that differ between the two
# karamel targets and had a test on one side only.  Each is *correct*; what
# was missing was a leg that could observe it, since KrmlRust appeared in one
# rule and that rule asserts refusals.
#
# LitOct and LitF32 already run on C and KrmlC; adding them here is the whole
# fix for two of the three, and costs one line each.
RUST_TESTS += LitOct
RSGREP_LitOct += "0o17u32"
RSGREP_LitOct += "0b1010u32"
RSGREP_LitOct += "0xfu32"
# The C spellings, which must not survive the trip: Rust has its own and
# section 43.1's bug was karamel reading one back as another.
RSNOGREP_LitOct += "017U"

# Custard writes the binary32 literal *without* a suffix on the krml path and
# karamel's Rust printer adds [f32] itself -- so the C-only [f] suffix must be
# absent here, and the Rust one present.  Both halves are pinned, because
# "absent" alone would also be satisfied by losing the literal.
RUST_TESTS += LitF32
RSGREP_LitF32 += "7038531f32"
RSNOGREP_LitF32 += "7038531f;"

RUST_TESTS += RustTup
KRMLRS_RustTup := -fkeep-tuples
RSGREP_RustTup += "pub fn swap(p: (u32, u32)) -> (u32, u32)"
# The monomorphized *struct*, which is the KrmlC spelling.  Not the bare name:
# karamel keeps it for the projector functions, which are names and not types,
# and asserting its total absence would be pinning a naming scheme rather than
# the representation this test is about.
RSNOGREP_RustTup += "pub struct __uint32_t_uint32_t"

# A local must not capture the function of the same name that its scope calls.
# The compilers are the real check; the greps pin that only such locals are renamed.
KRML_TESTS += KrmlShadow
RUST_TESTS += KrmlShadow
FLAGS_KrmlShadow = --custard_entry_module KrmlShadow
RSGREP_KrmlShadow += "pub fn param(twice1: u32) -> u32"
RSGREP_KrmlShadow += "pub fn unrelated(twice: u32) -> u32"
KGREP_KrmlShadow += "param(uint32_t twice1)" "unrelated(uint32_t twice)"

# Section 65.  Two F* modules, two karamel files, two [rename=] bundles, and a
# reference across the boundary.  The bundles are spelled the way EverParse
# spells theirs: an api module on the left of the [=], a pattern on the right.
RUSTSPLIT_TESTS += RustSplit
# The [*] goes on the *lower* bundle, which is EverParse's own arrangement
# read the other way up: the shared declarations -- [prims], the
# specializations Custard makes of library functions -- have to end up in a
# file both halves may refer to, and putting them above the module that uses
# them is what makes the two files circular.  karamel says so, in as many
# words, and the round spent a while learning to read it.
#
# Section 75.4.  The third clause names RustSplitIface, which is .fsti-only
# and inlined away, so no declaration carries its name.  karamel treats a
# bundle naming a module it was not given as fatal, so this clause is the
# assertion: Custard has to emit the empty module the way F*'s own extraction
# does.  It was EverParse's [CBOR.Pulse.Raw.Slice].
KRMLSPLIT_RustSplit := -fkeep-tuples \
  -bundle 'RustSplit=[rename=Upper]' \
  -bundle 'RustSplitIface=[rename=Iface]' \
  -bundle 'RustSplitLib=*[rename=Lower]'
# The point of the leg: the call across the module boundary is a [crate::]
# path, which is what a consumer's hand-written modules are reached by and
# what a single flattened file cannot produce.
RSSGREP_RustSplit += "crate::lower::"
# Section 65.1.  Custard's own [dtuple2] survives with F*'s field names.
# karamel's builtin [Prims] spells them [fst] and [snd] and used to win, so
# this is the declaration EverParse saw rejected.
RSSGREP_RustSplit += "pub _1: u32"
RSSGREP_RustSplit += "pub _2: u32"
RSSDRIVER_RustSplit := \#[path = "lower.rs"] mod lower;\n\#[path = "upper.rs"] mod upper;\nfn main() { std::process::exit(upper::main()); }\n

# Section 72.1.  A root has no call site, so a polymorphic definition cannot
# be one: specialization takes its type argument from a caller.
# --custard_entry_module therefore does not root [pick], on the same footing
# as [spec], and what comes out is the concrete instance [use_it] calls.
# Before this the whole module was refused with error 368, naming a helper the
# user never asked to compile -- six of Kuiper's modules, in section 72.0's
# sweep.
C_TESTS += PolyRoot
FLAGS_PolyRoot = --custard_entry_module PolyRoot
CGREP_PolyRoot += "PolyRoot_use_it"
# The instance is emitted; the uninstantiated helper is not a declaration at
# all.
CNOGREP_PolyRoot += "PolyRoot_pick("
CNOGREP_PolyRoot += "PolyRoot_spec"

# Section 70.1.  A module with an interface has a public surface, and it is
# the interface: --custard_entry_module roots what the interface declares and
# not what it hides.  [private_dead] is hidden and unreached, so it is gone;
# [private_live] is equally hidden and stays, because un-rooting changes only
# the root set and [exported] calls it.  The complement of this test is
# PrettyUnit, whose module has no interface and so hides nothing: the
# KrmlPrivate attribute alone does not answer the question, since
# FStar.Tactics.PrettifyType stamps it unconditionally.
ROOT_TESTS += EntryIface
FLAGS_EntryIface = --custard_entry_module EntryIface
GREP_EntryIface += "entryIface_exported"
GREP_EntryIface += "entryIface_private_live"
NOGREP_EntryIface += "private_dead"

# An effectful definition is not a specification, even when its result is
# [unit]: --custard_entry_module roots [check], which only hand-written OCaml
# calls, and still skips the pure [nothing] and the ghost [spec].  The OCaml
# backend roots the polymorphic [pick] too (section 72.1 is about C and Rust),
# and [report], an [assume val] of the module being written, is a stub rather
# than a reference to the output file itself.
ROOT_TESTS += EntryEffect
FLAGS_EntryEffect = --custard_entry_module EntryEffect
GREP_EntryEffect += "let entryEffect_check"
GREP_EntryEffect += "let entryEffect_pick"
GREP_EntryEffect += "Not yet implemented: EntryEffect.report"
NOGREP_EntryEffect += "entryEffect_nothing"
NOGREP_EntryEffect += "entryEffect_spec"
NOGREP_EntryEffect += "(EntryEffect.report"

# ... and the other half: --custard_entry names one definition, so it is taken
# at its word and still refused.  What changed is only the advice.  The
# NOEGREP is the point of the test: this refusal is correct, and telling the
# reader to report it as a Custard bug is what sent it to the issue tracker.
REJECT_TESTS += PolyRootEntry
CODE_PolyRootEntry = 368
FLAGS_PolyRootEntry = --codegen C \
                      --custard_entry PolyRootEntry.pick
EGREP_PolyRootEntry += "This declaration is a root, and a root has no call site"
EGREP_PolyRootEntry += "Root a concrete caller of it instead"
NOEGREP_PolyRootEntry += "please report it"

# Section 72.3.  Error 390 names the declaration in which the template
# argument is still a runtime value.  The request chain it already printed
# names specializations, and on a run rooted at [main] that is [main] -- which
# is not where the reader has to make a change.
REJECT_TESTS += TmplRun
CODE_TmplRun = 390
FLAGS_TmplRun = --codegen C --custard_entry TmplRun.main
EGREP_TmplRun += "It is reached while extracting"
EGREP_TmplRun += "extracting TmplRun.helper"
# Section 89.  And which declaration to change, which is not that one.  [n] is
# [make]'s own parameter, not [helper]'s: it is not [@@@monomorphize], so its
# codomain still mentions it and no caller's specialization can substitute it.
# Saying "the index is a runtime value" and leaving the reader to work out
# whose was worth four failed reductions.
EGREP_TmplRun += "which is a parameter of TmplRun.make"
# Not the whole sentence: the message is wrapped, and a pinned string that
# crosses a wrap point pins the wrapping rather than the wording.
EGREP_TmplRun += "on its own declaration"

# Section 73.  A prettified alias of a unit-typed rule: both wrapper layers
# collapse, and [evercddl_null_left]'s pattern went with them while its body
# kept the variable the pattern bound.
C_TESTS += PrettyUnit
FLAGS_PrettyUnit = --custard_entry_module PrettyUnit
CGREP_PrettyUnit += "void PrettyUnit_evercddl_null_left(void)"
CGREP_PrettyUnit += "PrettyUnit_round_trip"

# The reporter hit this on both COSE legs, so both are pinned: the karamel
# route died with a bare OCaml failure where the direct C route raised error
# 368 (section 69.4).
KRML_TESTS += PrettyUnit

# Section 74.  A [@@monomorphize] binder hiding behind an abbreviation in the
# codomain: classified, so the call dropped its argument, but not substituted,
# so the definition kept its parameter.
C_TESTS += MonoAbbrev
CGREP_MonoAbbrev += "MonoAbbrev_mk"
CNOGREP_MonoAbbrev += "tile"

# The same defect seen as error 390: the unsubstituted [Mono] binder was also
# a template argument, so it reduced to a variable and not to a constant.
C_TESTS += TmplAbbrev
CGREP_TmplAbbrev += "tpl_bitset(64) b"
CNOGREP_TmplAbbrev += "tpl_bitset(n)"

# Section 76.  A type class with a value method.  Each instance and each
# reader of the method is a parameterless definition, so a reference to one
# from another is a reference to a *variable* -- which C does not accept where
# an object with static storage duration is initialized, so the whole chain
# used to be assigned at startup in custard_init_globals.  Reported from the
# field.
#
# The assertion is the absence of the initializer, not the presence of a
# spelling: with nothing left to set there is no function, the header does not
# declare it and main does not call it.  The run pins that the folded values
# are the ones the assignments would have computed.
C_TESTS += TcConst
CGREP_TcConst += "TcConst_twice__t = "
CNOGREP_TcConst += "custard_init_globals"
# The substituted-from definitions are unreachable afterwards and have to go:
# an unreferenced static is a -Werror=unused-variable failure, which is why
# the pass runs before dce.
CNOGREP_TcConst += "TcConst_start"

# Section 80.2.  A single-field record whose field is an arrow of arity 2:
# section 30's newtype collapse makes [rec_t] *be* that arrow, so [mk] returns
# a function.  [absorb] used to move the returned lambda's binders into [mk]'s
# parameter list unconditionally, raising [mk]'s arity to 2 while its only
# call site, [mk ()], supplied one -- a partial application C cannot express.
# Bounded by the callers, the lambda stays put, [lift_lambdas] gives it a name,
# and [mk] returns a pointer to it, which is what C wanted all along.
C_TESTS += ArrowFieldPure
FLAGS_ArrowFieldPure = --custard_entry_module ArrowFieldPure
CGREP_ArrowFieldPure += "bool (*ArrowFieldPure_mk(void))(bool, bool)"
CGREP_ArrowFieldPure += "return ArrowFieldPure_mk__lam;"
CGREP_ArrowFieldPure += "ArrowFieldPure_call_it(ArrowFieldPure_mk(), true)"

# Section 81.  A top-level partial application whose remaining binders include
# a unit-shaped one that is not last.  Section 25.3 declines to eta-expand a
# partial application, so [cut] is 0, so every binder is filtered on the
# definition side by the rule for binders past the classification -- which was
# [is_erased_binder], and that is [classify]'s rule 1 minus its unit-shaped
# half.  The definition kept the unit parameter and every call site dropped it.
# The run pins the answer, so the arity is right and not merely consistent.
C_TESTS += DropRun
FLAGS_DropRun = --custard_entry_module DropRun
CGREP_DropRun += "uint32_t DropRun_g(uint32_t b, uint32_t c)"
CNOGREP_DropRun += "DropRun_g(uint32_t b, void"

# Section 82.  A single-constructor nullary datatype is erased to unit, so a
# value of it reaches a call as a unit-typed *variable*.  karamel's Rust
# backend reads a call whose whole argument list is one unit as a call to a
# nullary function and asserts the argument was the literal (), which F*'s own
# extraction never violates because it keeps the type as a one-variant enum.
# The pass passes () instead.  The grep pins the call, not the assertion:
# before the fix karamel aborted here, so any emitted Rust at all is the test.
RUST_TESTS += NullArg
FLAGS_NullArg = --custard_entry_module NullArg
RSGREP_NullArg += "nil_right()"

# Section 85.  A size index consumed as a non-type template argument has to be
# a constant, and no rule was making it one -- so it stayed a runtime parameter
# and error 390 fired on a definition whose every call site passes a literal.
# Section 138: the binder is marked [@@@monomorphize], on the definition and on
# the [assume val] whose binder sorts mention it.  C++ because the target
# spelling is a class template.
CXX_TESTS += TmplMono
FLAGS_TmplMono = --codegen C --custard_entry TmplMono.dispatch
CGREP_TmplMono += "wm::frag<16> f = (wm::mk16(rows))"
CGREP_TmplMono += "TmplMono_g_gemm__uint_to_t_16(wm::frag<16> f"
# The index reaches the target through the type, and is not also passed at
# runtime -- that is the whole of why the section 32.5 rule can be relaxed.
CNOGREP_TmplMono += "g_gemm__uint_to_t_16(size_t tm"

# [dispatch] rather than the whole module: [g_gemm]'s template index is
# compile-time known because a *caller* supplies the constant, so [g_gemm] is
# not a library function and rooting it on its own is error 390 saying exactly
# that.  See [erased_definition] in FStarC.Custard.Extract.fst -- an [ML unit]
# definition is code, so --custard_entry_module does root one.

CXX_TESTS += TmplLet
FLAGS_TmplLet = --codegen C --custard_entry_module TmplLet
CGREP_TmplLet += "wm::nfrag<16> f = (wm::nmk16(seed))"

CXX_TESTS += TmplLet2
FLAGS_TmplLet2 = --codegen C --custard_entry_module TmplLet2
CGREP_TmplLet2 += "wm::nfrag<16> f = (wm::nmk16(seed))"

CXX_TESTS += TmplLet3
FLAGS_TmplLet3 = --codegen C --custard_entry_module TmplLet3
CGREP_TmplLet3 += "wm::nfrag<16> f = (wm::nmk16(seed))"

CXX_TESTS += TmplMonoV
FLAGS_TmplMonoV = --codegen C --custard_entry TmplMonoV.dispatch
CGREP_TmplMonoV += "wm::frag<16> f = (wm::mk16(rows))"
CGREP_TmplMonoV += "TmplMonoV_g_gemm__uint_to_t_16(wm::frag<16> f"

CXX_TESTS += TmplMonoW
FLAGS_TmplMonoW = --codegen C --custard_entry TmplMonoW.dispatch
CGREP_TmplMonoW += "wm::frag<16> f = (wm::mk16(rows))"
CGREP_TmplMonoW += "TmplMonoW_g_gemm__uint_to_t_16(wm::frag<16> f"

C_TESTS += HnfSig
FLAGS_HnfSig = --codegen C --custard_entry_module HnfSig --custard_norm_budget 200000
CGREP_HnfSig += "typedef uint32_t HnfSig_t1;"
CGREP_HnfSig += "typedef bool HnfSig_t2;"
CGREP_HnfSig += "typedef uint8_t HnfSig_t3;"
CGREP_HnfSig += "typedef uint16_t HnfSig_t4;"

# Section 95.  The same program twice, once at each width.  SzWidth is the
# control: it pins that the default has not moved.
C_TESTS += SzWidth
FLAGS_SzWidth = --codegen C --custard_entry_module SzWidth
CGREP_SzWidth += "size_t len;"
CGREP_SzWidth += "uint64_t SzWidth_widen(size_t n)"
CGREP_SzWidth += "size_t SzWidth_of_u32(uint32_t n) {"
CGREP_SzWidth += "return (size_t)n;"
CNOGREP_SzWidth += "uint32_t len;"

C_TESTS += SzWidth32
FLAGS_SzWidth32 = --codegen C --custard_entry_module SzWidth32 \
                  --custard_sizet_width 32
CGREP_SzWidth32 += "uint32_t len;"
CGREP_SzWidth32 += "uint64_t SzWidth_widen(uint32_t n)"
CGREP_SzWidth32 += "uint32_t SzWidth_of_u32(uint32_t n) {"
CGREP_SzWidth32 += "return (uint32_t)n;"
# The narrowed run must not mention size_t anywhere, in either file.
CNOGREP_SzWidth32 += "size_t"

# Section 129.  A copy binding between a tuple's constructor and the match
# that consumes it.  F* elaborates [let (a, (b, ())) = p] into [let
# _letpattern = p in match _letpattern with ...] whenever the scrutinee is
# already a variable, so inlining a callee that destructures a tuple
# parameter lands one of these between the two.  Neither binding folds while
# it is there: [p] is not destructed-only, because the copy reads it, and
# [_letpattern] is not a constructor.  The NOGREPs are the assertion -- the
# tuple type must not be materialized and the copy must not survive under
# any name; one that did would be called [p_val], after what it copies.
C_TESTS += CLetCopy
FLAGS_CLetCopy = --codegen C --custard_entry_module CLetCopy
CGREP_CLetCopy += "uint32_t CLetCopy_combine(uint32_t x) {"
CNOGREP_CLetCopy += " p_val"
CNOGREP_CLetCopy += "tuple2"

# FStarLang/FStar#4630.  A nested field of a matched constructor under a
# [let]: the binding is floated out in front of the match so that iota fires,
# and no tuple is materialized.
C_TESTS += CLetField
FLAGS_CLetField = --codegen C --custard_entry_module CLetField
CGREP_CLetField += "return (x + (y + y));"
CGREP_CLetField += "return ((major * 8) + ((mm * 2) + ml));"
CNOGREP_CLetField += "tuple2"
CNOGREP_CLetField += "scrut"


# A constructor used as a function, of a type §5.2 collapses.  `Extract`
# builds an [ECtor] out of the arguments the application node carried, so
# [app W] reaches the layout pass with none, and a collapsed constructor with
# no argument has no payload to collapse to: it came out as [()], which the
# call then applied.  The layout pass eta-expands an under-applied constructor
# before it rewrites one, so the reference is the identity it denotes -- which
# is what the greps say, and what compiling the output at all asserts.
CUSTARD_TESTS += CtorFun
GREP_CtorFun += "ctorFun_app (fun u__eta -> u__eta)"
# The partially applied one: an argument given, the eta-expanded one last.
GREP_CtorFun += "ctorFun_app3 (fun u__eta -> {"
NOGREP_CtorFun += "ctorFun_app ()"

# Section 5.7.  A type whose layout is an ABI -- [FStarC.Extraction.KrmlAst],
# marshalled to a file karamel reads back into its own OCaml declaration --
# has to keep the ML extraction's boxed tuple field.  The control type next to
# it still gets the pair inlined, and a field that asks still gets it too.
CUSTARD_TESTS += BoxedFields
GREP_BoxedFields += "BoxedFields_Bar of (bool \* string)" \
                    "BoxedFields_Nested of (bool \* string)" \
                    "BoxedFields_Baz of bool \* string" \
                    "BoxedFields_W of bool \* string"
NOGREP_BoxedFields += "BoxedFields_Bar of bool \* string"

# Section 135, FStarLang/FStar#4650.  A function value is a heap closure that
# keeps every binder of its type, erased ones as [unit]; only a call to a
# top-level name drops arguments, and exactly the ones that definition's
# parameters consume.  Covers closures in lists and records, partial and over-
# application across erased arguments, constructors, local recursion, and an
# arrow behind more abbreviations than the old fuel of eight.
CUSTARD_TESTS += HeapClosures

# A curried constructor through a monad dictionary passed at run time, at the
# identity monad (FStarC.Syntax.VisitM's [Mktuple2 <$> f b <*> g a]).  Under
# Cherry the closure goes into [any] taking one argument and comes out taking
# two, a continuation's binder of arrow type is not [any] because the
# continuation is, and an argument meets a head coerced to the arrow the call
# was typed at.
CUSTARD_TESTS += DynCurry
FLAGS_DynCurry = --warn_error -367
CUSTARD_TESTS += DynPartial
FLAGS_DynPartial = --warn_error -367

# Section 5.4: the coercion pass retypes what it pushes an expectation into --
# a lambda takes its coerced body's result type, a constructor built at [any]
# takes the type its position wants -- so that Cherry does not take a value
# out of an [any] it was never put into.
CUSTARD_TESTS += CoerceLamRes CoerceCtor
FLAGS_CoerceLamRes = --warn_error -367
# Section 5.4: on OCaml a coercion is a bare [Obj.magic] whatever is on the
# other side, so a machine integer that reaches a type variable through an
# [any] comes out of it unchanged.
CUSTARD_TESTS += CoerceInt
FLAGS_CoerceInt = --warn_error -367

# Matches nested in each other's last branch, too deep for a printer that
# emits a trailing branch twice per level (PrintC's trial emission in [trim]).
CUSTARD_TESTS += DeepMatch

# A parameter that only a self tail call reads, passing it unchanged: the loop
# does not write it, so C sees it unused, and -Werror rejects that unless it is
# voided.
CUSTARD_TESTS += TailKept

# Section 4.4.  A module's initializers run before a global of a module that
# refers to it is computed, though nothing refers to them.
CUSTARD_TESTS += InitOrder

# Section 4.4.  So do those of a module the program only opens, which is known
# to the program by its interface alone: the dependency graph has the
# implementation, and OCaml links (and so initializes) every module in it.
# Nothing makes the implementation a dependence of the test, so check it here.
CUSTARD_TESTS += InitOpen
$(OUTPUT_DIR)/InitOpen.ml $(CHERRY_DIR)/InitOpen.chc: \
  $(CACHE_DIR)/InitOpenLib.fst.checked

# Section 135.1 on C, which keeps dropping erased binders everywhere: the deep
# abbreviation is unfolded to the end, so definition and call agree.
C_TESTS += CHeapArity
FLAGS_CHeapArity = --codegen C --custard_entry_module CHeapArity

# Section 135.1.  Past the limit of 1000 abbreviations, an error.
REJECT_TESTS += ArrowUnfoldLimit
CODE_ArrowUnfoldLimit := 365
EGREP_ArrowUnfoldLimit += "gave up unfolding an arrow type after 1000 layers"

# Cherry: branches whose types agree only up to an abbreviation are not
# joined to any.
CHERRY_TESTS += CherryAnyIf

# Cherry: a monomorphic local function called once in each of several
# branches stays one closure rather than a copy per branch (Simplify.reduce).
CUSTARD_TESTS += LocalFunDup
$(CHERRY_DIR)/LocalFunDup.chonce: $(CHERRY_DIR)/LocalFunDup.chc
	$(Q)test "$$(grep -c 'LocalFunDup_marker();' $<)" = 1 \
	  || { echo "ERROR: LocalFunDup's local function was copied"; exit 1; }
	$(Q)touch $@
all: $(CHERRY_DIR)/LocalFunDup.chonce

# Cherry: tail calls other than self calls -- between functions of different
# signatures, in a function returning unit, and through a closure -- run in
# constant stack, so a million iterations fit in a 1 MB stack.  Mutually
# tail-recursive definitions are one C function, which jumps between them;
# the closure call is CHERRY_MUSTTAIL_ANYSIG.
CUSTARD_TESTS += MutualTail
CHERRY_RUN_MutualTail = ulimit -s 1024 &&
# Clang turns the CHERRY_MUSTTAIL_ANYSIG call into a jump only when it
# optimizes (cherry.md, "Tail calls").
CHERRY_CFLAGS_MutualTail = -O2
$(CHERRY_DIR)/MutualTail.chgrep: $(CHERRY_DIR)/MutualTail.chc
	$(Q)for p in 'static CHERRY_ABI cherry_int MutualTail_p[io]ng__tail\(int custard_entry\)' \
	    'static CHERRY_ABI void MutualTail_t[io]ck__tail\(int custard_entry\)' \
	    'goto custard_tail_[01];' \
	    'static CHERRY_ABI cherry_int MutualTail_walk(__fallback)?__tail\(int custard_entry\)' \
	    'CHERRY_MUSTTAIL(_ANYSIG)? return cherry_apply_'; do \
	  grep -qE -- "$$p" $< \
	    || { echo "ERROR: MutualTail's C output is missing $$p"; exit 1; }; done
	$(Q)$(CHERRY_CC) -std=c11 -O2 -Wall -Wextra -Werror -Wno-free-nonheap-object \
	  -I$(CHERRY_DIR) -I$(CHERRY_INC) -c -x c $< -o $(basename $@).o
	$(Q)touch $@
all: $(CHERRY_DIR)/MutualTail.chgrep

# Cherry: a self call in the right operand of [&&] is a tail call for borrow
# inference, so it becomes a loop; the sums borrow the operands that stay
# alive (cherry.md, "Borrow inference" and "Integers, strings, exceptions").
CUSTARD_TESTS += CherryAndTail
CHERRY_RUN_CherryAndTail = ulimit -s 1024 &&
$(CHERRY_DIR)/CherryAndTail.chgrep: $(CHERRY_DIR)/CherryAndTail.chc
	$(Q)awk "/CherryAndTail_safe\\(.*\\{\$$/,/^}/" $< | grep -q 'goto custard_tail;' \
	  || { echo "ERROR: CherryAndTail's safe is not a loop"; exit 1; }
	$(Q)! awk "/CherryAndTail_safe\\(.*\\{\$$/,/^}/" $< | grep -q 'cherry_inc' \
	  || { echo "ERROR: CherryAndTail's safe increments an operand"; exit 1; }
	$(Q)touch $@
all: $(CHERRY_DIR)/CherryAndTail.chgrep

# Cherry: a function used as a closure borrows its parameters when no
# chain of its tail calls reaches a closure call (cherry.md, "Borrow
# inference").
CUSTARD_TESTS += CherryClosureBorrow
$(CHERRY_DIR)/CherryClosureBorrow.chgrep: $(CHERRY_DIR)/CherryClosureBorrow.chc
	$(Q)awk "/CherryClosureBorrow_same\\(.*\\{\$$/,/^}/" $< | grep -q . \
	  || { echo "ERROR: CherryClosureBorrow's C output has no same"; exit 1; }
	$(Q)! awk "/CherryClosureBorrow_same\\(.*\\{\$$/,/^}/" $< | grep -q 'cherry_dec' \
	  || { echo "ERROR: CherryClosureBorrow's same owns a parameter"; exit 1; }
	$(Q)touch $@
all: $(CHERRY_DIR)/CherryClosureBorrow.chgrep

# Cherry: [(fst p).a] on a borrowed tuple counts only the field it reads
# (Simplify's [depat] turns the tuple match into a projection).
CUSTARD_TESTS += CherryProjTuple
FLAGS_CherryProjTuple = --custard_entry CherryProjTuple.first_a --warn_error -377
$(CHERRY_DIR)/CherryProjTuple.chgrep: $(CHERRY_DIR)/CherryProjTuple.chc
	$(Q)awk "/CherryProjTuple_first_a\\(.*\\{\$$/,/^}/" $< | grep -q . \
	  || { echo "ERROR: CherryProjTuple's C output has no first_a"; exit 1; }
	$(Q)! awk "/CherryProjTuple_first_a\\(.*\\{\$$/,/^}/" $< | grep -q 'cherry_inc_CherryProjTuple_r\|cherry_dec' \
	  || { echo "ERROR: CherryProjTuple's first_a copies the record"; exit 1; }
	$(Q)touch $@
all: $(CHERRY_DIR)/CherryProjTuple.chgrep

# Cherry: what a match on a peeked value binds, and a value read out of a
# reference among it, are peeked at too, through an owned reference as well
# as a borrowed one (cherry.md, "References").
CUSTARD_TESTS += CherryPeekPath
$(CHERRY_DIR)/CherryPeekPath.chgrep: $(CHERRY_DIR)/CherryPeekPath.chc
	$(Q)for f in get get_in get_then_clear; do \
	  test "$$(awk "/CherryPeekPath_$$f\\(.*\\{\$$/,/^}/" $< | grep -c '_peek(')" -ge 2 \
	    || { echo "ERROR: CherryPeekPath's $$f does not peek twice"; exit 1; }; \
	  ! awk "/CherryPeekPath_$$f\\(.*\\{\$$/,/^}/" $< | grep -q 'cherry_inc(arr)\|cherry_ref[0-9]*_get(' \
	    || { echo "ERROR: CherryPeekPath's $$f counts a value it reads"; exit 1; }; done
	$(Q)touch $@
all: $(CHERRY_DIR)/CherryPeekPath.chgrep

# Cherry: a match on a tuple of variables borrows them and counts neither
# the tuple nor what its patterns bind (cherry.md, "Matching on a tuple").
CUSTARD_TESTS += CherryTupleMatch
$(CHERRY_DIR)/CherryTupleMatch.chgrep: $(CHERRY_DIR)/CherryTupleMatch.chc
	$(Q)for f in eq_step pick; do \
	  awk "/CherryTupleMatch_$$f\\(.*\\{\$$/,/^}/" $< | grep -q . \
	    || { echo "ERROR: CherryTupleMatch's C output has no $$f"; exit 1; }; \
	  ! awk "/CherryTupleMatch_$$f\\(.*\\{\$$/,/^}/" $< | grep -q 'cherry_dec' \
	    || { echo "ERROR: CherryTupleMatch's $$f releases a reference"; exit 1; }; done
	$(Q)touch $@
all: $(CHERRY_DIR)/CherryTupleMatch.chgrep

# Cherry: the branches of a match that test one component are grouped by its
# constructor, and a fallback that is not small is printed once (cherry.md,
# "Matching on a tuple").
CUSTARD_TESTS += CherryMatchGroup
$(CHERRY_DIR)/CherryMatchGroup.chgrep: $(CHERRY_DIR)/CherryMatchGroup.chc
	$(Q)awk "/CherryMatchGroup_same\\(.*\\{\$$/,/^}/" $< | grep -q 'if (cherry_tag' \
	  || { echo "ERROR: CherryMatchGroup's C output has no same"; exit 1; }
	$(Q)! awk "/CherryMatchGroup_(same|ret|ints)\\(.*\\{\$$/,/^}/" $< | grep -q ' && ' \
	  || { echo "ERROR: CherryMatchGroup tests two components at once"; exit 1; }
	$(Q)test "$$(awk "/CherryMatchGroup_bound\\(.*\\{\$$/,/^}/" $< | grep -c 'cherry_lit_fallback')" -eq 1 \
	  || { echo "ERROR: CherryMatchGroup's bound does not print its fallback once"; exit 1; }
	$(Q)touch $@
all: $(CHERRY_DIR)/CherryMatchGroup.chgrep

# Cherry: an update of an unboxed record that dies moves its fields.
CUSTARD_TESTS += CherryUnboxedUpdate
$(CHERRY_DIR)/CherryUnboxedUpdate.chgrep: $(CHERRY_DIR)/CherryUnboxedUpdate.chc
	$(Q)awk "/CherryUnboxedUpdate_upd\\(.*\\{\$$/,/^}/" $< | grep -q . \
	  || { echo "ERROR: CherryUnboxedUpdate's C output has no upd"; exit 1; }
	$(Q)! awk "/CherryUnboxedUpdate_upd\\(.*\\{\$$/,/^}/" $< | grep -q 'cherry_inc\|cherry_dec' \
	  || { echo "ERROR: CherryUnboxedUpdate's upd counts a field"; exit 1; }
	$(Q)awk "/CherryUnboxedUpdate_upd\\(.*\\{\$$/,/^}/" $< | grep -q 'memcpy' \
	  || { echo "ERROR: CherryUnboxedUpdate's upd does not copy the record"; exit 1; }
	$(Q)touch $@
all: $(CHERRY_DIR)/CherryUnboxedUpdate.chgrep

# Cherry: a forwarding wrapper is inlined without being asked; one that uses
# a parameter twice is not.
CUSTARD_TESTS += CherryWrapper
$(CHERRY_DIR)/CherryWrapper.chgrep: $(CHERRY_DIR)/CherryWrapper.chc
	$(Q)for f in lt sub_rev sub_rev_; do \
	  ! grep -q "CherryWrapper_$$f(" $< \
	    || { echo "ERROR: CherryWrapper's $$f was not inlined"; exit 1; }; done
	$(Q)grep -q 'CherryWrapper_twice(' $< \
	  || { echo "ERROR: CherryWrapper's twice was inlined"; exit 1; }
	$(Q)touch $@
all: $(CHERRY_DIR)/CherryWrapper.chgrep

# Cherry: [@@cherry_boxed] boxes a non-recursive record, mutual bundle or
# variant, and a call passing one is a guaranteed tail call.
CUSTARD_TESTS += CherryBoxedAttr
CHERRY_RUN_CherryBoxedAttr = ulimit -s 1024 &&
$(CHERRY_DIR)/CherryBoxedAttr.chgrep: $(CHERRY_DIR)/CherryBoxedAttr.chc
	$(Q)for p in 'typedef cherry_obj *CherryBoxedAttr_outer;' \
	    'typedef cherry_obj *CherryBoxedAttr_inner;' \
	    'typedef cherry_obj *CherryBoxedAttr_shape;' \
	    'CHERRY_MUSTTAIL return CherryBoxedAttr_walk('; do \
	  grep -qF -- "$$p" $< $(basename $<).h \
	    || { echo "ERROR: CherryBoxedAttr's C output is missing $$p"; exit 1; }; done
	$(Q)touch $@
all: $(CHERRY_DIR)/CherryBoxedAttr.chgrep

# Cherry: --custard_type_stats counts a nested unboxed record's fields, a
# variant's largest constructor plus a tag, and a boxed type as one
# reference, with its cell's counts alongside.
$(CHERRY_DIR)/CherryTypeStats.stats: $(CACHE_DIR)/CherryTypeStats.fst.checked $(FSTAR_EXE)
	$(call msg, "CHERRY", CherryTypeStats)
	@mkdir -p $(CHERRY_DIR)
	$(FSTAR) --codegen Cherry --custard_type_stats \
	  --custard_main CherryTypeStats.main CherryTypeStats.fst \
	  -o $(CHERRY_DIR)/CherryTypeStats.c > $@.out
	$(Q)printf '%s\t%s\t%s\t%s\t%s\n' \
	  5 5 1 - CherryTypeStats.seg \
	  5 6 1 - CherryTypeStats.shape \
	  2 2 0 - CherryTypeStats.pt \
	  1 1 1 'boxed 6/6' CherryTypeStats.big > $@.exp
	$(Q)tail -n +2 $@.out | diff $@.exp - \
	  || { echo "ERROR: unexpected --custard_type_stats output"; exit 1; }
	$(Q)touch $@
all: $(CHERRY_DIR)/CherryTypeStats.stats

# Cherry: a matched cell that dies on one arm of a conditional inside the
# branch is reused there, and so are the cells a nested pattern matches.
$(CHERRY_DIR)/CherryReuse.chgrep: $(CHERRY_DIR)/CherryReuse.chc
	$(Q)sed -n '/^static .* CherryReuse_add_new(.*{$$/,/^}/p' $< | grep -q 'cherry_reuse_' \
	  || { echo "ERROR: CherryReuse_add_new does not reuse its cell"; exit 1; }
	$(Q)for f in rot drop_left; do \
	  test "$$(sed -n "/^static .* CherryReuse_$$f(.*{\$$/,/^}/p" $< | grep -c 'cherry_reuse_')" = 2 \
	    || { echo "ERROR: CherryReuse_$$f does not reuse both matched cells"; exit 1; }; \
	done
	$(Q)touch $@
all: $(CHERRY_DIR)/CherryReuse.chgrep

# Cherry: a match that owns a dying unboxed value moves its fields out.
$(CHERRY_DIR)/CherryMoveFields.chgrep: $(CHERRY_DIR)/CherryMoveFields.chc
	$(Q)! sed -n '/^static .* CherryMoveFields_\(swap\|first\)(.*{$$/,/^}/p' $< | grep -q 'cherry_inc' \
	  || { echo "ERROR: CherryMoveFields counts the fields it takes"; exit 1; }
	$(Q)touch $@
all: $(CHERRY_DIR)/CherryMoveFields.chgrep

# Cherry: a field of an owned boxed value is borrowed from it, a leaf call
# borrows it too, and a call in a loop of tail calls that takes such a field
# owned stays a tail call.
CHERRY_TESTS += CherryAliasBorrow
$(CHERRY_DIR)/CherryAliasBorrow.chgrep: $(CHERRY_DIR)/CherryAliasBorrow.chc
	$(Q)! sed -n '/^static .* CherryAliasBorrow_first_len(.*{$$/,/^}/p' $< | grep -q 'cherry_inc' \
	  || { echo "ERROR: CherryAliasBorrow_first_len counts a borrowed field"; exit 1; }
	$(Q)! sed -n '/^static .* CherryAliasBorrow_kids_count(.*{$$/,/^}/p' $< | grep -q 'cherry_inc' \
	  || { echo "ERROR: CherryAliasBorrow_kids_count counts a field passed to a leaf"; exit 1; }
	$(Q)sed -n '/^static .* CherryAliasBorrow_walk(.*{$$/,/^}/p' $< | grep -q 'CHERRY_MUSTTAIL\(_ANYSIG\)\? return' \
	  || { echo "ERROR: CherryAliasBorrow_walk lost its tail call"; exit 1; }
	$(Q)touch $@
all: $(CHERRY_DIR)/CherryAliasBorrow.chgrep

# Cherry: a definition that only projects a field of its parameter is
# inlined, whatever its effect.
CHERRY_TESTS += CherryProjInline
$(CHERRY_DIR)/CherryProjInline.chgrep: $(CHERRY_DIR)/CherryProjInline.chc
	$(Q)! sed -n '/^static .* CherryProjInline_use(.*{$$/,/^}/p' $< | grep -q 'CherryProjInline_get_t' \
	  || { echo "ERROR: CherryProjInline_use calls a projector"; exit 1; }
	$(Q)touch $@
all: $(CHERRY_DIR)/CherryProjInline.chgrep

# Cherry: a function used as a value keeps the arity eta-reduction took from
# it, so a direct call is not a partial application.  (Being a forwarding
# wrapper, it is now inlined away; if it survives it has both parameters.)
CHERRY_TESTS += CherryEtaValue
$(CHERRY_DIR)/CherryEtaValue.chgrep: $(CHERRY_DIR)/CherryEtaValue.chc
	$(Q)! grep -q '^static CHERRY_ABI cherry_int CherryEtaValue_cmp(cherry_string [a-z0-9_]*) {$$' $< \
	  || { echo "ERROR: CherryEtaValue_cmp lost a parameter"; exit 1; }
	$(Q)touch $@
all: $(CHERRY_DIR)/CherryEtaValue.chgrep

# Cherry: eta-reduction does not leave a definition returning a partial
# application of a callee whose other arguments compute.
CHERRY_TESTS += CherryEtaAtomic
$(CHERRY_DIR)/CherryEtaAtomic.chgrep: $(CHERRY_DIR)/CherryEtaAtomic.chc
	$(Q)grep -q '^static CHERRY_ABI CherryEtaAtomic_cell CherryEtaAtomic_wrap(.*, cherry_int k) {$$' $< \
	  || { echo "ERROR: CherryEtaAtomic_wrap lost a parameter"; exit 1; }
	$(Q)! grep -q 'cherry_pap_CherryEtaAtomic_mk_node' $< \
	  || { echo "ERROR: CherryEtaAtomic_wrap builds a partial application"; exit 1; }
	$(Q)touch $@
all: $(CHERRY_DIR)/CherryEtaAtomic.chgrep

# Cherry: a [[@@@cherry_borrowed]] on an implementation binder holds when an
# interface gives the type and the function is specialized.
CHERRY_TESTS += CherryBorrowIface
$(CHERRY_DIR)/CherryBorrowIface.chgrep: $(CHERRY_DIR)/CherryBorrowIface.chc
	$(Q)grep -q '^static .* CherryBorrowIface_head_or__string(.*{$$' $< \
	  || { echo "ERROR: CherryBorrowIface_head_or is not specialized"; exit 1; }
	$(Q)! sed -n '/^static .* CherryBorrowIface_head_or__string(.*{$$/,/^}/p' $< | grep -q '_dec(r)' \
	  || { echo "ERROR: CherryBorrowIface_head_or owns its borrowed parameter"; exit 1; }
	$(Q)touch $@
all: $(CHERRY_DIR)/CherryBorrowIface.chgrep

# Cherry: a record update changes a unique record in place instead of
# building a new cell.
$(CHERRY_DIR)/CherryRecordUpdate.chgrep: $(CHERRY_DIR)/CherryRecordUpdate.chc
	$(Q)for f in set_name push; do \
	  sed -n "/^static .* CherryRecordUpdate_$$f(.*{$$/,/^}/p" $< > $@.tmp; \
	  grep -q 'cherry_unshare_' $@.tmp && ! grep -q 'cherry_new_CherryRecordUpdate_env' $@.tmp \
	    || { echo "ERROR: CherryRecordUpdate_$$f does not update in place"; exit 1; }; done
	$(Q)rm -f $@.tmp; touch $@
all: $(CHERRY_DIR)/CherryRecordUpdate.chgrep
# Cherry: a partial application raises nothing, so it is not tested.
$(CHERRY_DIR)/CherryPap.chgrep: $(CHERRY_DIR)/CherryPap.chc
	$(Q)! sed -n '/^static .* CherryPap_make(.*{$$/,/^}/p' $< | grep -q 'CHERRY_EXN_PENDING' \
	  || { echo "ERROR: CherryPap_make tests a partial application for an exception"; exit 1; }
	$(Q)touch $@
all: $(CHERRY_DIR)/CherryPap.chgrep
# Cherry: a small record on a cycle, and a constructor's payload record, are
# unboxed when another boxed type breaks the cycle.
$(CHERRY_DIR)/CherryUnboxCycle.chgrep: $(CHERRY_DIR)/CherryUnboxCycle.chc
	$(Q)grep -q 'typedef struct FStar_Pervasives_Native_tuple2__term_bool_s ' $(<:.chc=.h) \
	  || { echo "ERROR: CherryUnboxCycle: term & bool is boxed"; exit 1; }
	$(Q)grep -q 'typedef struct CherryUnboxCycle_lam_s ' $(<:.chc=.h) \
	  || { echo "ERROR: CherryUnboxCycle: lam is boxed"; exit 1; }
	$(Q)grep -q 'typedef cherry_obj \*CherryUnboxCycle_term;' $(<:.chc=.h) \
	  || { echo "ERROR: CherryUnboxCycle: term is not boxed"; exit 1; }
	$(Q)touch $@
all: $(CHERRY_DIR)/CherryUnboxCycle.chgrep
# Cherry: a partial use of an eta-reduced definition does not stop it being
# eta-expanded again, so its full calls build no closure.
$(CHERRY_DIR)/CherryEtaPartial.chgrep: $(CHERRY_DIR)/CherryEtaPartial.chc
	$(Q)! sed -n '/^static .* CherryEtaPartial_both(.*{$$/,/^}/p' $< | grep -q 'cherry_pap_\|cherry_apply_' \
	  || { echo "ERROR: CherryEtaPartial_both calls same_id through a closure"; exit 1; }
	$(Q)touch $@
all: $(CHERRY_DIR)/CherryEtaPartial.chgrep

$(CHERRY_DIR)/CherryStaticPap.chgrep: $(CHERRY_DIR)/CherryStaticPap.chc
	$(Q)grep -q 'cherry_pap_CherryStaticPap_twice_1_static(cherry_spap, ((cherry_fn)&cherry_clo_CherryStaticPap_incr))' $< \
	  && grep -q 'cherry_pap_CherryStaticPap_tag_2_static(cherry_spap, ((cherry_string)&' $< \
	  || { echo "ERROR: CherryStaticPap allocates a partial application of constants"; exit 1; }
	$(Q)touch $@

all: $(CHERRY_DIR)/CherryStaticPap.chgrep
# Cherry: an application of an application, which inlining makes, is one
# call; the inner partial application is not built only to be applied.
$(CHERRY_DIR)/CherryAppFlatten.chgrep: $(CHERRY_DIR)/CherryAppFlatten.chc
	$(Q)sed -n '/^static .* CherryAppFlatten_doubled(.*{$$/,/^}/p' $< > $@.tmp; \
	  grep -q 'CherryAppFlatten_wrap(' $@.tmp && ! grep -q 'cherry_pap_CherryAppFlatten_wrap' $@.tmp \
	    || { echo "ERROR: CherryAppFlatten_doubled builds a partial application of wrap"; exit 1; }
	$(Q)rm -f $@.tmp; touch $@
all: $(CHERRY_DIR)/CherryAppFlatten.chgrep

# Cherry: [@@custard_inline] combinators are inlined, so a lambda given to
# one is no closure, and an eta-reduced one becomes a direct call.
$(CHERRY_DIR)/CherryInlineHO.chgrep: $(CHERRY_DIR)/CherryInlineHO.chc
	$(Q)! sed -n '/^static .* CherryInlineHO_add(.*{$$/,/^}/p' $< | grep -q 'cherry_pap_\|cherry_apply_\|CherryInlineHO_apply_plus_one' \
	  || { echo "ERROR: CherryInlineHO_add builds or applies a closure"; exit 1; }
	$(Q)! sed -n '/^static .* CherryInlineHO_has_above(.*{$$/,/^}/p' $< | grep -q 'cherry_apply_\|CherryInlineHO_some' \
	  || { echo "ERROR: CherryInlineHO_has_above does not call existsb directly"; exit 1; }
	$(Q)! sed -n '/^static .* CherryInlineHO_sum(.*{$$/,/^}/p' $< | grep -q 'cherry_pap_\|cherry_apply_\|bind' \
	  || { echo "ERROR: CherryInlineHO_sum builds or applies a closure"; exit 1; }
	$(Q)touch $@
all: $(CHERRY_DIR)/CherryInlineHO.chgrep

# Cherry: a let-bound lambda that is only ever called is no closure.
$(CHERRY_DIR)/CherryLocalFn.chgrep: $(CHERRY_DIR)/CherryLocalFn.chc
	$(Q)! sed -n '/^static .* CherryLocalFn_use_twice(.*{$$/,/^}/p' $< | grep -q 'cherry_pap_\|cherry_apply_' \
	  || { echo "ERROR: CherryLocalFn_use_twice builds or applies a closure"; exit 1; }
	$(Q)! sed -n '/^static .* CherryLocalFn_use_twice_let(.*{$$/,/^}/p' $< | grep -q 'cherry_pap_\|cherry_apply_' \
	  || { echo "ERROR: CherryLocalFn_use_twice_let builds or applies a closure"; exit 1; }
	$(Q)touch $@

all: $(CHERRY_DIR)/CherryLocalFn.chgrep

# [@@@monomorphize] on a function binder (custard.md, 3.2d): a lambda or a partial
# application passed to the function builds no closure.
$(CHERRY_DIR)/CherrySpecializeHO.chgrep: $(CHERRY_DIR)/CherrySpecializeHO.chc
	$(Q)for f in add_all shift_all scale_all deep rebinds tot_ops; do \
	  ! sed -n "/^static .* CherrySpecializeHO_$$f(.*{$$/,/^}/p" $< | grep -q 'cherry_pap_\|cherry_apply_' \
	  || { echo "ERROR: CherrySpecializeHO_$$f builds or applies a closure"; exit 1; }; done
	$(Q)touch $@

all: $(CHERRY_DIR)/CherrySpecializeHO.chgrep

# The Cherry backend (cherry.md): C with reference-counted heap cells for the
# recursive datatypes.  The run is under AddressSanitizer, whose leak checker
# is the assertion that every cell allocated is freed exactly once.
CHERRY_TESTS += CherryUnboxCycle
CHERRY_TESTS += CherryEtaPartial
CHERRY_TESTS += CherryAppFlatten
CHERRY_TESTS += CherryList CherryTree CherryOpt CherryInt CherryString CherryClosure CherryGlobal CherryRef CherryBorrow CherryDeep CherryReuse CherryEq CherryIArray CherryExn CherryDyn CherryExtOwn CherryEdge CherryGuards CherryProjVal CherryMoveFields CherryRecordUpdate CherryPap CherryInlineHO CherryInlineDyn CherryErasedClosure CherryLocalFn CherrySpecializeHO CherryTRMC CherrySharedGlobal CherryClaim CherryMonoLocalRec CherryGlobalRefShare
# A low budget so that a regression fails in seconds rather than a minute.
FLAGS_CherryMonoLocalRec = --custard_norm_budget 1000000

# Deep non-tail recursion on the big stack of --custard_cherry_stack_mb,
# whatever the ulimit.
CHERRY_TESTS += CherryBigStack
FLAGS_CherryBigStack = --custard_cherry_stack_mb 1024
CHERRY_RUN_CherryBigStack = ulimit -s 8192 &&

# Overflowing that stack is reported as such, with exit status 2.
CHERRY_TESTS += CherryStackOverflow
FLAGS_CherryStackOverflow = --custard_cherry_stack_mb 1
$(CHERRY_DIR)/CherryStackOverflow.chran: $(CHERRY_DIR)/CherryStackOverflow.chexe
	$(call msg, "RUN-ASAN", CherryStackOverflow)
	$(Q)ASAN_OPTIONS=detect_leaks=1 $< 2> $(CHERRY_DIR)/CherryStackOverflow.cherr; \
	  test $$? = 2
	$(Q)grep -q "^Stack overflow: the 1 MiB stack is exhausted" \
	  $(CHERRY_DIR)/CherryStackOverflow.cherr
	$(Q)touch $@

# Freeing, marking and comparing deep values with a 1 MB stack.
CHERRY_CFLAGS_CherryDeep = -O2
CHERRY_RUN_CherryDeep = ulimit -s 1024 &&
CHERRY_CFLAGS_CherryEq = -O2
CHERRY_RUN_CherryEq = ulimit -s 1024 &&
CHERRY_CFLAGS_CherryIArray = -O2
CHERRY_RUN_CherryIArray = ulimit -s 1024 &&
CHERRY_CFLAGS_CherryExn = -O2
CHERRY_RUN_CherryExn = ulimit -s 1024 &&
CHERRY_CFLAGS_CherryDyn = -O2
# Tail recursion modulo constructors with a 1 MB stack, at -O0 so that the
# C compiler cannot turn the recursion into a loop itself.
CHERRY_RUN_CherryTRMC = ulimit -s 1024 &&

# Cherry: integer literals of 2^30 and more are static cells, never built
# at run time.
$(CHERRY_DIR)/CherryInt.chgrep: $(CHERRY_DIR)/CherryInt.chc
	$(Q)for p in 'CHERRY_INT_LIT(' 'CHERRY_INT_WIDE(INT64_C(4611686018427387903)'; do \
	  grep -qF -- "$$p" $< \
	    || { echo "ERROR: CherryInt's C output is missing $$p"; exit 1; }; done
	$(Q)! grep -q 'cherry_int_of_decimal' $< \
	  || { echo "ERROR: CherryInt builds a literal at run time"; exit 1; }
	$(Q)touch $@
all: $(CHERRY_DIR)/CherryInt.chgrep

# Locals of different initializers share one C function.  Built at -O2 as
# well (issue 4814): dropping a string literal once inlined must not trip
# GCC's -Wfree-nonheap-object.
CHERRY_TESTS += CherryInitScope
CHERRY_CFLAGS_CherryInitScope = -O2

# A local function whose type is an arrow only through a recursive type
# function is not lambda-lifted, which would read its result type off its
# type: it stays a closure returning [p].
CHERRY_TESTS += CherryLiftMatch
$(CHERRY_DIR)/CherryLiftMatch.chgrep: $(CHERRY_DIR)/CherryLiftMatch.chc
	$(Q)grep -qE '^static CHERRY_ABI cherry_string CherryLiftMatch_main__[a-z]+\(cherry_int src\)' $< \
	  || { echo "ERROR: CherryLiftMatch's local has the wrong signature"; exit 1; }
	$(Q)touch $@
all: $(CHERRY_DIR)/CherryLiftMatch.chgrep

# Likewise an equality test at exn: under --lax, [e = Stop] compiled to a
# pointer comparison that a fresh [Stop] never passed.
REJECT_TESTS += CherryExnEq
FLAGS_CherryExnEq  = --codegen Cherry
CODE_CherryExnEq   = 368
EGREP_CherryExnEq += "an equality test at exn, in CherryExnEq.main"
EGREP_CherryExnEq += "field e of CherryExnEq.cell"

# Issue 4715.  An equality test that reaches a dyn is refused, naming the
# fields that lead to it, rather than emitting a C [==] on cherry_any.
REJECT_TESTS += CherryDynEq
FLAGS_CherryDynEq  = --codegen Cherry
CODE_CherryDynEq   = 368
EGREP_CherryDynEq += "an equality test at FStar.Dyn.dyn, in CherryDynEq.main"
EGREP_CherryDynEq += "field c of constructor W of"
EGREP_CherryDynEq += "then field d of CherryDynEq.cell"

# A polymorphic method of a runtime dictionary that builds a polymorphic
# datatype is refused rather than given a layout at a type variable.
REJECT_TESTS += CherryDynPolyMethod
FLAGS_CherryDynPolyMethod  = --codegen Cherry
CODE_CherryDynPolyMethod   = 399
EGREP_CherryDynPolyMethod += "FStar.Pervasives.Native.option<'a"

# A local [let rec] that binds a type is lifted once per instantiation.
# Regressions from building the compiler with Cherry: an external in a
# reifiable effect, a dyn coerced to its concrete type, a lifted local whose
# type returns any through an abbreviation, and a local let mentioned only by
# a type argument.
CHERRY_TESTS += CherryReifyExtern CherryCoerceDyn CherryLiftAny CherryTypeLet
CHERRY_TESTS += CherryLocalPolyRec
$(CHERRY_DIR)/CherryLocalPolyRec.chgrep: $(CHERRY_DIR)/CherryLocalPolyRec.chc
	$(Q)test $$(grep -cE '^static .* CherryLocalPolyRec_keep__filter.*\(.*\{$$' $<) -eq 2 \
	  || { echo "ERROR: CherryLocalPolyRec's filter' is not lifted once per type"; exit 1; }
	$(Q)! grep -qE 'list__[a-z]+_[0-9]+\b' $< \
	  || { echo "ERROR: CherryLocalPolyRec instantiates list at a type variable"; exit 1; }
	$(Q)touch $@
all: $(CHERRY_DIR)/CherryLocalPolyRec.chgrep

# Separate compilation under Cherry: a library unit and an application linked
# against it, as SepLibC/SepAppC are for C.  Each unit has its own counting
# helpers for the library's types and its own copy of each dynamic type's
# information, which the runtime identifies by name; an exception's
# information is defined only by the unit that declares the exception.
$(CHERRY_DIR)/CherrySepLib.cui: $(CACHE_DIR)/CherrySepLib.fst.checked $(FSTAR_EXE)
	$(call msg, "CHERRY-UNIT", CherrySepLib)
	@mkdir -p $(CHERRY_DIR)
	$(FSTAR) $(WARN_ANY) --warn_error -377 --codegen Cherry \
	  --custard_unit CherrySepLib --custard_init_globals \
	  $(foreach e,mk g gd boom wrap map protect adder cell arr same count append keep peek,--custard_entry CherrySepLib.$(e)) \
	  --odir $(CHERRY_DIR) CherrySepLib.fst

$(CHERRY_DIR)/CherrySepLib.c: $(CHERRY_DIR)/CherrySepLib.cui $(FSTAR_EXE)
	$(Q)test -f $@

$(CHERRY_DIR)/CherrySepApp.c: $(CACHE_DIR)/CherrySepApp.fst.checked \
                              $(CHERRY_DIR)/CherrySepLib.cui $(FSTAR_EXE)
	$(call msg, "CHERRY-LINK", CherrySepApp)
	$(FSTAR) $(WARN_ANY) --warn_error -377 --codegen Cherry \
	  --custard_link $(CHERRY_DIR)/CherrySepLib.cui \
	  --custard_main CherrySepApp.main CherrySepApp.fst -o $@

$(CHERRY_DIR)/CherrySepApp.chran: $(CHERRY_DIR)/CherrySepLib.c $(CHERRY_DIR)/CherrySepApp.c
	$(call msg, "CC-ASAN", CherrySepApp)
	$(Q)$(CHERRY_CC) -std=c11 -Wall -Wextra -Werror -g -O2 $(CHERRY_DEBUG) -fsanitize=address,undefined \
	  -fno-sanitize-recover=undefined -I$(CHERRY_DIR) -I$(CHERRY_INC) \
	  $(CHERRY_DIR)/CherrySepLib.c $(CHERRY_DIR)/CherrySepApp.c $(CHERRY_INC)/cherry.c \
	  -o $(CHERRY_DIR)/CherrySepApp.chexe
	$(Q)for f in CherrySepLib CherrySepApp; do \
	  $(CHERRY_CXX) $(CHERRY_CXXCHECK_FLAGS) -I$(CHERRY_DIR) -I$(CHERRY_INC) \
	    -fsyntax-only -x c++ $(CHERRY_DIR)/$$f.c || exit 1; done
	$(call msg, "RUN-ASAN", CherrySepApp)
	$(Q)ASAN_OPTIONS=detect_leaks=1 $(CHERRY_DIR)/CherrySepApp.chexe
	$(Q)touch $@

all: $(CHERRY_DIR)/CherrySepApp.chran

# A chain of split Cherry units, built the way the F* compiler is:
# CherryUnitMid links CherryUnitLib and is a unit itself, and CherryUnitApp
# links both.  Mid handles Lib's exceptions, including ones whose payloads are
# instances of polymorphic types (list string, a tuple), and both units have
# an any type.  An exception's info is defined only by the unit declaring it
# (a consumer declares it extern, without free/mark helpers that would be
# unused there), and each unit's any type has its own name, so the three link
# into one program.  With @377, neither consumer warns about Lib's interface.
# Mid frees a value of Lib's [tm] whose payload types it never names, which
# leaks unless Mid imports those types along with [tm].
CHERRY_UNIT_DIR = $(CHERRY_DIR)/units
CHERRY_UNIT_FLAGS = $(WARN_ANY) --codegen Cherry --custard_split --odir $(CHERRY_UNIT_DIR)

$(CHERRY_UNIT_DIR)/CherryUnitLib.cui: $(CACHE_DIR)/CherryUnitLib.fst.checked $(FSTAR_EXE)
	$(call msg, "CHERRY-UNIT", CherryUnitLib)
	$(Q)rm -rf $(CHERRY_UNIT_DIR) && mkdir -p $(CHERRY_UNIT_DIR)
	$(FSTAR) $(CHERRY_UNIT_FLAGS) --warn_error -377 --custard_unit CherryUnitLib \
	  $(foreach e,fail_msg fail_list fail_pair names tag_of wrap_int unwrap_int delayed,--custard_entry CherryUnitLib.$(e)) \
	  CherryUnitLib.fst

$(CHERRY_UNIT_DIR)/CherryUnitMid.cui: $(CACHE_DIR)/CherryUnitMid.fst.checked \
                                      $(CHERRY_UNIT_DIR)/CherryUnitLib.cui $(FSTAR_EXE)
	$(call msg, "CHERRY-UNIT", CherryUnitMid)
	$(FSTAR) $(CHERRY_UNIT_FLAGS) --warn_error @377 --custard_unit CherryUnitMid \
	  --custard_link $(CHERRY_UNIT_DIR)/CherryUnitLib.cui \
	  $(foreach e,msg_len errs_len located mid_tag wrap_str unwrap_str wrap_bool unwrap_bool count_names is_delayed,--custard_entry CherryUnitMid.$(e)) \
	  CherryUnitMid.fst

$(CHERRY_UNIT_DIR)/CherryUnitApp.c: $(CACHE_DIR)/CherryUnitApp.fst.checked \
                                    $(CHERRY_UNIT_DIR)/CherryUnitMid.cui $(FSTAR_EXE)
	$(call msg, "CHERRY-LINK", CherryUnitApp)
	$(FSTAR) $(CHERRY_UNIT_FLAGS) --warn_error @377 \
	  --custard_link $(CHERRY_UNIT_DIR)/CherryUnitLib.cui \
	  --custard_link $(CHERRY_UNIT_DIR)/CherryUnitMid.cui \
	  --custard_main CherryUnitApp.main CherryUnitApp.fst -o $@

$(CHERRY_UNIT_DIR)/CherryUnitApp.chran: $(CHERRY_UNIT_DIR)/CherryUnitApp.c CherryUnit_stubs.h
	$(Q)grep -q 'extern const cherry_exn_info CherryUnitLib_Msg_exn_info;' \
	  $(CHERRY_UNIT_DIR)/CherryUnitMid.*.c \
	  || { echo "ERROR: CherryUnitMid does not import CherryUnitLib's exception info"; exit 1; }
	$(Q)! grep -E '^(static )?const cherry_exn_info CherryUnitLib_|CherryUnitLib_[A-Za-z]+_exn_(free|markf)' \
	  $(CHERRY_UNIT_DIR)/CherryUnitMid*.c $(CHERRY_UNIT_DIR)/CherryUnitApp*.c \
	  || { echo "ERROR: a consumer defines CherryUnitLib's exception info or helpers"; exit 1; }
	$(call msg, "CC-ASAN", CherryUnitApp)
	$(Q)$(CHERRY_CC) -std=c11 -Wall -Wextra -Werror -g -O2 $(CHERRY_DEBUG) -fsanitize=address,undefined \
	  -fno-sanitize-recover=undefined -I$(CURDIR) -I$(CHERRY_UNIT_DIR) -I$(CHERRY_INC) \
	  $(CHERRY_UNIT_DIR)/*.c $(CHERRY_INC)/cherry.c -o $(CHERRY_UNIT_DIR)/CherryUnitApp.chexe
	$(Q)for f in $(CHERRY_UNIT_DIR)/*.c; do \
	  $(CHERRY_CXX) $(CHERRY_CXXCHECK_FLAGS) -I$(CURDIR) -I$(CHERRY_UNIT_DIR) -I$(CHERRY_INC) \
	    -fsyntax-only -x c++ $$f || exit 1; done
	$(call msg, "RUN-ASAN", CherryUnitApp)
	$(Q)ASAN_OPTIONS=detect_leaks=1 $(CHERRY_UNIT_DIR)/CherryUnitApp.chexe
	$(Q)touch $@

all: $(CHERRY_UNIT_DIR)/CherryUnitApp.chran

# Cherry with [--custard_split] (cherry.md, "Split output"): one file per
# F* module, so that calls, globals, exception matches, dyn reads and the
# initializer cross files.  A tail group stays in one file.
CHERRY_SPLIT_TESTS = Exceptions AnyException DynPartial MutualTail InitOrder HeapClosures \
                     SpecHome SplitStable
# The definitions each file has, as FILE:FUNCTION.
CHERRY_SPLIT_DEFS_SpecHome = SpecHomeMid:SpecHomeLo_iter2__double SpecHomeMid:SpecHomeLo_iter__double \
                             SpecHome:SpecHomeLo_iter__triple SpecHomeLo:SpecHomeLo_iter__shared
# Helpers are named after their type, not numbered.
CHERRY_SPLIT_DEFS_InitOrder = InitOrder:cherry_ref_Prims_int_new
CHERRY_SPLIT_DEFS_DynPartial = DynPartial:cherry_any_Prims_int_mk
CHERRY_SPLIT_DIR = $(OUTPUT_DIR)/cherry-split

$(CHERRY_SPLIT_DIR)/%.chsplit: $(CACHE_DIR)/%.fst.checked %.out.expected $(FSTAR_EXE)
	$(call msg, "CHERRY-SPLIT", $*)
	$(Q)rm -rf $(CHERRY_SPLIT_DIR)/$* && mkdir -p $(CHERRY_SPLIT_DIR)/$*
	$(FSTAR) $(WARN_ANY) $(FLAGS_$*) --codegen Cherry \
	  --custard_split \
	  --custard_main $*.main $*.fst -o $(CHERRY_SPLIT_DIR)/$*/$*.c
	$(Q)test -f $(CHERRY_SPLIT_DIR)/$*/$*.$*.c \
	  || { echo "ERROR: $*'s C output was not split"; exit 1; }
	$(Q)for d in $(CHERRY_SPLIT_DEFS_$*); do \
	  grep -qE "^[^;]*\b$${d#*:}\(.*\{$$" $(CHERRY_SPLIT_DIR)/$*/$*.$${d%%:*}.c \
	    || { echo "ERROR: $*: $${d#*:} is not defined in $${d%%:*}'s file"; exit 1; }; done
	$(Q)$(CHERRY_CC) -std=c11 -Wall -Wextra -Werror -g $(CHERRY_DEBUG) -fsanitize=address,undefined \
	  -fno-sanitize-recover=undefined $(CHERRY_CFLAGS_$*) -I$(CHERRY_SPLIT_DIR)/$* -I$(CHERRY_INC) \
	  $(CHERRY_SPLIT_DIR)/$*/*.c $(CHERRY_INC)/cherry.c -o $(CHERRY_SPLIT_DIR)/$*/$*.chexe
	$(Q)$(CHERRY_RUN_$*) ASAN_OPTIONS=detect_leaks=1 $(CHERRY_SPLIT_DIR)/$*/$*.chexe \
	  > $(CHERRY_SPLIT_DIR)/$*/$*.chout
	$(Q)diff -u $*.out.expected $(CHERRY_SPLIT_DIR)/$*/$*.chout
	$(Q)touch $@

all: $(addprefix $(CHERRY_SPLIT_DIR)/, $(addsuffix .chsplit, $(CHERRY_SPLIT_TESTS)))

# What the rest of the program does must not change a module's C file.
all: $(CHERRY_SPLIT_DIR)/SplitStable.chstable
$(CHERRY_SPLIT_DIR)/SplitStable.chstable: $(CHERRY_SPLIT_DIR)/SplitStable.chsplit
	$(call msg, "CHERRY-STABLE", SplitStable)
	$(Q)rm -rf $(CHERRY_SPLIT_DIR)/SplitStable2 && mkdir -p $(CHERRY_SPLIT_DIR)/SplitStable2
	$(FSTAR) $(WARN_ANY) --codegen Cherry --custard_split \
	  --custard_main SplitStable.main2 SplitStable.fst -o $(CHERRY_SPLIT_DIR)/SplitStable2/SplitStable.c
	$(Q)diff -u $(CHERRY_SPLIT_DIR)/SplitStable/SplitStable.SplitStableLo.c \
	  $(CHERRY_SPLIT_DIR)/SplitStable2/SplitStable.SplitStableLo.c
	$(Q)touch $@

# Every direct-C test goes through Cherry too, except the ones Cherry does not
# cover yet.  This one hands a Prims.string to hand-written C expecting a
# [const char *]:
CHERRY_C_SKIP += PatStr
CHERRY_C_SKIP += DeclareInCHeader
# The boolean spelling options are direct-C only (section 6.6).
CHERRY_C_SKIP += CBoolType

ALL_TEST_NAMES := $(CUSTARD_TESTS) $(REJECT_TESTS) $(ROOT_TESTS) \
                  $(C_TESTS) $(CXX_TESTS) $(CHERRY_TESTS) $(KRML_TESTS) $(RUSTREJECT_TESTS) $(RUST_TESTS) \
                  $(RUSTSPLIT_TESTS) $(FS_TESTS) $(FSREJECT_TESTS) \
                  SepApp SepAppC CherrySepLib CherrySepApp SplitHi SplitLo FsSplitHi FsSplitLo

# Section 35.3.  A setting whose name matches no registered test.
#
# [CGREP_PulseForCapture] was set in pulse/Makefile for two rounds and read by
# no recipe, and M10-phi-phi was the same bug from the other side: a test with
# settings but no registration.  Both are silent, and both read like coverage
# that does not exist.  Any name here that is not in a test list is one or the
# other.  Recursively expanded, so that [.VARIABLES] is complete by the time a
# recipe asks.
SETTING_PREFIXES := FLAGS GREP NOGREP EGREP NOEGREP CGREP CNOGREP CODE \
                    RSGREP RSNOGREP KRMLRS RSSGREP KRMLSPLIT RSSDRIVER KGREP
ORPHAN_SETTINGS = $(strip $(foreach p,$(SETTING_PREFIXES),\
  $(foreach v,$(filter $(p)_%,$(.VARIABLES)),\
    $(if $(filter $(patsubst $(p)_%,%,$(v)),$(ALL_TEST_NAMES) TESTS),,$(v)))))

# Section 46.4.  A NOEGREP says a phrase is absent from *one test's* output.
# That is not the question worth asking about a phrase that names the wrong
# component: what matters is whether the compiler can still emit it, from any
# site, reached by any program.  Round 46 found two live sites of "not
# supported by the C backend" that a passing NOEGREP had said nothing about,
# one of which put the sentence in a Rust binary.  A grep over the sources is
# the check that would have caught them, and it costs a second.
# The interfaces too.  No .fsti carries diagnostic text today, so this is
# latent rather than live -- which is the argument for widening it now, while
# it costs four characters and cannot break.
CUSTARD_SRC := $(wildcard $(CURDIR)/../../src/custard/*.fst) \
               $(wildcard $(CURDIR)/../../src/custard/*.fsti)

.PHONY: check-sources
check-sources:
	$(Q)! grep -n "supported by the C backend" $(CUSTARD_SRC) 	  || { echo "ERROR: a diagnostic names 'the C backend' from the sources"; 	       echo "Custard has more than one C backend; name the one that is"; 	       echo "refusing, and say what the other one does (section 46.3)."; 	       exit 1; }

# Section 84.  Every row of the milestone table is keyed by an identifier that
# sections refer to, so a duplicate silently makes one of the two unreachable.
# Three were introduced in a row before anyone noticed, because the series had
# wrapped and the next free key was guessed rather than checked.  Guessing is
# the right thing to do -- the alternative is reading a 17,000-line file -- so
# the guess needs a gate rather than a discipline.
CUSTARD_DOC := $(CURDIR)/../../doc/ref/custard.md

.PHONY: check-doc
check-doc:
	$(Q)dups=`grep -oE '^\| M[^ |]+ ' $(CUSTARD_DOC) | sort | uniq -d`; \
	  test -z "$$dups" || { \
	    echo "ERROR: duplicate milestone key(s) in doc/ref/custard.md:"; \
	    echo "$$dups"; \
	    echo "A section refers to a row by its key, so a duplicate makes one"; \
	    echo "of the two unreachable.  Pick a key no row already uses."; \
	    exit 1; }

# Section 121.5.  Nine hundred `Section N' citations point from the sources
# into doc/ref/custard.md, and they are the only link the code has to the
# decision each one records.  Round 4 found one that did not resolve; a
# number that looks plausible is not something a reader can check, so the
# script checks it.
.PHONY: check-refs
check-refs:
	$(Q)python3 $(CURDIR)/checkrefs.py

.PHONY: check-settings
check-settings:
	$(Q)test -z "$(ORPHAN_SETTINGS)" || { \
	  echo "ERROR: setting(s) for no registered test: $(ORPHAN_SETTINGS)"; \
	  echo "Either register the test, or delete the setting."; exit 1; }

# Section 49.6.  The two pattern rules above that *override* a rule of the same
# name in mk/test.mk ($(OUTPUT_DIR)/%.ml and %.krml) must keep the overridden
# rule's exact prerequisite list, or make stops treating them as replacements
# and silently runs test.mk's plain --codegen OCaml recipe instead.  So those
# two get the binary as an explicit prerequisite of each concrete target
# rather than as part of the pattern.
$(addprefix $(OUTPUT_DIR)/, $(addsuffix .ml,   $(CUSTARD_TESTS))): $(FSTAR_EXE)
$(addprefix $(OUTPUT_DIR)/, $(addsuffix .krml, $(KRML_TESTS))):    $(FSTAR_EXE)

all: check-settings check-sources check-doc check-refs

# Section 49.1.  Nothing in the build catches an inexhaustive match in
# Custard's own sources: the compiler is checked with --lax, so F* does not
# prove exhaustiveness, and the extracted OCaml is compiled with -w -A, so
# OCaml does not report it.  A missing case therefore reaches a user as an
# OCaml Match_failure naming a line in generated code.  Round 49 reported one
# (flag_to_doc, missing Prologue); the sweep found nine.  ocamlfind is not
# guaranteed present and neither is a dune build tree, so the script skips
# rather than failing when it cannot run.
.PHONY: check-partial
check-partial:
	$(Q)python3 $(CURDIR)/checkpartial.py

all: check-partial

# Section 67.  A stale checked file, under --codegen with cross-module
# inlining, used to produce error 317 and nothing else: "module M was not
# checked", where M is the module on the command line and the file that
# actually went stale is a dependence several steps away.  The reason was
# computed and then discarded, because the warning that carries it is
# suppressed for a module the user named on the command line -- and under
# fly_deps the command-line module is not even the one whose load failed.
#
# This is what EverParse hit in round 63 after ulib/FStar.Attributes.fsti
# gained an attribute: every checked file downstream of it was legitimately
# stale, and nothing said so.  Rebuilt in a scratch directory rather than
# against the suite's own checked files, since the point is to make one go
# stale on purpose.
.PHONY: check-stale
check-stale:
	$(Q)rm -rf $(OUTPUT_DIR)/stale && mkdir -p $(OUTPUT_DIR)/stale
	$(Q)cd $(OUTPUT_DIR)/stale && \
	  printf 'module StaleLib\nval double : FStar.UInt32.t -> FStar.UInt32.t\n' > StaleLib.fsti && \
	  printf 'module StaleLib\nlet double x = FStar.UInt32.add_mod x x\n' > StaleLib.fst && \
	  printf 'module StaleMain\nopen FStar.All\nlet main () : ML FStar.UInt32.t =\n  if StaleLib.double 21ul = 42ul then 0ul else 1ul\n' > StaleMain.fst && \
	  $(FSTAR_EXE) --cache_checked_modules StaleLib.fsti > /dev/null && \
	  $(FSTAR_EXE) --cache_checked_modules StaleLib.fst > /dev/null && \
	  $(FSTAR_EXE) --cache_checked_modules StaleMain.fst > /dev/null && \
	  $(FSTAR_EXE) --codegen C \
	    --custard_entry StaleMain.main StaleMain.fst --odir . > /dev/null && \
	  printf '\n(* touched *)\n' >> StaleLib.fsti && \
	  ! $(FSTAR_EXE) --codegen C \
	    --custard_entry StaleMain.main StaleMain.fst --odir . > stale.out 2>&1 && \
	  grep -q "Error 317" stale.out && \
	  grep -q "StaleLib.fsti.checked" stale.out && \
	  grep -q "last checked file that could not be loaded" stale.out

all: check-stale

# Section 37.1: the gate has its own gate.  A matcher that silently stops
# recognizing one of the three shapes it was written for reads like coverage
# that is not there, so the distinguishing cases run with the suite.
.PHONY: check-checkgroup
check-checkgroup:
	$(Q)python3 $(CHECKGROUP) --self-test

all: check-checkgroup

all: $(addprefix $(OUTPUT_DIR)/, $(addsuffix .out.diff, $(CUSTARD_TESTS)))
all: $(addprefix $(OUTPUT_DIR)/, $(addsuffix .rejected, $(REJECT_TESTS)))
all: $(addprefix $(OUTPUT_DIR)/, $(addsuffix .roots, $(ROOT_TESTS)))
all: $(addprefix $(OUTPUT_DIR)/, $(addsuffix .dcran, $(C_TESTS)))
all: $(addprefix $(OUTPUT_DIR)/, $(addsuffix .dcxxran, $(CXX_TESTS)))
all: $(addprefix $(CHERRY_DIR)/, $(addsuffix .chran, $(CHERRY_TESTS)))
all: $(addprefix $(CHERRY_DIR)/, $(addsuffix .chran, \
       $(filter-out $(CHERRY_C_SKIP), $(C_TESTS))))

# The tests run on OCaml run on Cherry too, against the same expected output.
# Skipped: what only OCaml has -- functors (FunctorHashtbl, FunctorClass),
# realizations written for OCaml (Externs, KeyNames, BytesFS, ExnName), file
# input (IOUtf8), reify
# (Reify), an impure effect whose box is a function (Effects), and a
# constructor matched out of any at an instance only its uses say (AnyPat,
# IArrayAny).
CHERRY_OCAML_SKIP = Externs KeyNames FunctorHashtbl FunctorClass Reify \
  BytesFS ExnName Effects AnyPat IOUtf8 CompileTimeExtern IArrayAny

$(CHERRY_DIR)/%.chdiff: $(CHERRY_DIR)/%.chexe %.out.expected
	$(call msg, "DIFF-ASAN", $(basename $(notdir $@)))
	$(Q)$(CHERRY_RUN_$*) ASAN_OPTIONS=detect_leaks=1 $< > $(CHERRY_DIR)/$*.chout
	$(Q)diff -u $*.out.expected $(CHERRY_DIR)/$*.chout
	$(Q)touch $@

all: $(addprefix $(CHERRY_DIR)/, $(addsuffix .chdiff, \
       $(filter-out $(CHERRY_OCAML_SKIP), $(CUSTARD_TESTS))))

# FStarC.Hash-c.cherry.fst.  The test uses a compiler module, so it lives in
# hash/ (out of this directory's dependency scan) and is checked into a cache
# of its own.
HASH_SRC = $(abspath $(FSTAR_ROOT)/src/basic)
HASH_DIR = $(CHERRY_DIR)/hash
HASH_ABS = $(abspath $(HASH_DIR))
$(HASH_DIR)/CherryHash.chran: hash/CherryHash.fst \
    $(HASH_SRC)/FStarC.SmallInt.fsti $(HASH_SRC)/FStarC.SmallInt-c.cherry.fst \
    $(HASH_SRC)/FStarC.Hash.fsti $(HASH_SRC)/FStarC.Hash-c.cherry.fst $(FSTAR_EXE)
	$(call msg, "CHERRY", CherryHash)
	$(Q)rm -rf $(HASH_ABS) && mkdir -p $(HASH_ABS)
	$(Q)cd hash && for f in $(HASH_SRC)/FStarC.Effect.fsti \
	    $(HASH_SRC)/FStarC.SmallInt.fsti $(HASH_SRC)/FStarC.SmallInt-c.cherry.fst \
	    $(HASH_SRC)/FStarC.Hash.fsti $(HASH_SRC)/FStarC.Hash-c.cherry.fst \
	    CherryHash.fst; do \
	  $(FSTAR_EXE) --include $(HASH_SRC) --cache_dir $(HASH_ABS) \
	    --cache_checked_modules --already_cached 'Prims FStar' $$f \
	    > /dev/null || exit 1; done
	$(Q)cd hash && $(FSTAR_EXE) --include $(HASH_SRC) --cache_dir $(HASH_ABS) \
	  --already_cached '*' --odir $(HASH_ABS) --codegen Cherry \
	  --custard_main CherryHash.main \
	  CherryHash.fst -o $(HASH_ABS)/CherryHash.c > /dev/null
	$(call msg, "CC-ASAN", CherryHash)
	$(Q)$(CHERRY_CC) -std=c11 -Wall -Wextra -Werror -g $(CHERRY_DEBUG) -fsanitize=address,undefined \
	  -fno-sanitize-recover=undefined -I$(HASH_ABS) -I$(CHERRY_INC) \
	  -x c $(HASH_ABS)/CherryHash.c $(CHERRY_INC)/cherry.c \
	  -o $(HASH_ABS)/CherryHash.chexe
	$(call msg, "RUN-ASAN", CherryHash)
	$(Q)ASAN_OPTIONS=detect_leaks=1 $(HASH_ABS)/CherryHash.chexe
	$(Q)touch $@

all: $(HASH_DIR)/CherryHash.chran

TIMING_DIR = $(CHERRY_DIR)/timing
TIMING_ABS = $(abspath $(TIMING_DIR))
$(TIMING_DIR)/CherryTiming.chran: timing/CherryTiming.fst \
    $(HASH_SRC)/FStarC.Timing.fsti $(HASH_SRC)/FStarC.Timing-c.cherry.fst $(FSTAR_EXE)
	$(call msg, "CHERRY", CherryTiming)
	$(Q)rm -rf $(TIMING_ABS) && mkdir -p $(TIMING_ABS)
	$(Q)cd timing && for f in $(HASH_SRC)/FStarC.Effect.fsti \
	    $(HASH_SRC)/FStarC.Timing.fsti $(HASH_SRC)/FStarC.Timing-c.cherry.fst \
	    CherryTiming.fst; do \
	  $(FSTAR_EXE) --include $(HASH_SRC) --cache_dir $(TIMING_ABS) \
	    --warn_error -239 --cache_checked_modules --already_cached 'Prims FStar' $$f \
	    > /dev/null || exit 1; done
	$(Q)cd timing && $(FSTAR_EXE) --include $(HASH_SRC) --cache_dir $(TIMING_ABS) \
	  --already_cached '*' --odir $(TIMING_ABS) --codegen Cherry \
	  --custard_main CherryTiming.main \
	  CherryTiming.fst -o $(TIMING_ABS)/CherryTiming.c > /dev/null
	$(call msg, "CC-ASAN", CherryTiming)
	$(Q)$(CHERRY_CC) -std=c11 -Wall -Wextra -Werror -g $(CHERRY_DEBUG) -fsanitize=address,undefined \
	  -fno-sanitize-recover=undefined -I$(TIMING_ABS) -I$(CHERRY_INC) \
	  -x c $(TIMING_ABS)/CherryTiming.c $(CHERRY_INC)/cherry.c \
	  -o $(TIMING_ABS)/CherryTiming.chexe
	$(call msg, "RUN-ASAN", CherryTiming)
	$(Q)ASAN_OPTIONS=detect_leaks=1 $(TIMING_ABS)/CherryTiming.chexe
	$(Q)touch $@

all: $(TIMING_DIR)/CherryTiming.chran

TIME_DIR = $(CHERRY_DIR)/time
TIME_ABS = $(abspath $(TIME_DIR))
# Only the modules the test needs, linked into a directory of their own:
# including all of src/basic would put its FStar.Errors.Msg.fst, which the
# typeclass tactics depend on, in place of ulib's.
TIME_SRCS = $(HASH_SRC)/FStarC.Effect.fsti \
  $(abspath $(FSTAR_ROOT)/src/class)/FStarC.Class.Show.fsti \
  $(abspath $(FSTAR_ROOT)/src/class)/FStarC.Class.Show.fst \
  $(HASH_SRC)/FStarC.Time.fsti $(HASH_SRC)/FStarC.Time-c.cherry.fst
$(TIME_DIR)/CherryTime.chran: time/CherryTime.fst $(TIME_SRCS) $(FSTAR_EXE)
	$(call msg, "CHERRY", CherryTime)
	$(Q)rm -rf $(TIME_ABS) && mkdir -p $(TIME_ABS)/src
	$(Q)ln -s $(TIME_SRCS) $(TIME_ABS)/src/
	$(Q)cd time && for f in $(addprefix $(TIME_ABS)/src/,$(notdir $(TIME_SRCS))) \
	    CherryTime.fst; do \
	  $(FSTAR_EXE) --include $(TIME_ABS)/src --cache_dir $(TIME_ABS) \
	    --warn_error -239 --cache_checked_modules --already_cached 'Prims FStar' $$f \
	    > /dev/null || exit 1; done
	$(Q)cd time && $(FSTAR_EXE) --include $(TIME_ABS)/src --cache_dir $(TIME_ABS) \
	  --already_cached '*' --odir $(TIME_ABS) --codegen Cherry \
	  --custard_main CherryTime.main \
	  CherryTime.fst -o $(TIME_ABS)/CherryTime.c > /dev/null
	$(call msg, "CC-ASAN", CherryTime)
	$(Q)$(CHERRY_CC) -std=c11 -Wall -Wextra -Werror -g $(CHERRY_DEBUG) -fsanitize=address,undefined \
	  -fno-sanitize-recover=undefined -I$(TIME_ABS) -I$(CHERRY_INC) \
	  -x c $(TIME_ABS)/CherryTime.c $(CHERRY_INC)/cherry.c \
	  -o $(TIME_ABS)/CherryTime.chexe
	$(call msg, "RUN-ASAN", CherryTime)
	$(Q)ASAN_OPTIONS=detect_leaks=1 $(TIME_ABS)/CherryTime.chexe
	$(Q)touch $@

all: $(TIME_DIR)/CherryTime.chran

INTEXTRA_DIR = $(CHERRY_DIR)/intextra
INTEXTRA_ABS = $(abspath $(INTEXTRA_DIR))
# Only the modules the test needs, linked into a directory of their own:
# including all of src/basic would put its FStar.Errors.Msg.fst, which the
# typeclass tactics depend on, in place of ulib's.
INTEXTRA_SRCS = $(HASH_SRC)/FStarC.Effect.fsti \
  $(HASH_SRC)/FStarC.Int.Extra.fsti $(HASH_SRC)/FStarC.Int.Extra-c.cherry.fst
$(INTEXTRA_DIR)/CherryIntExtra.chran: intextra/CherryIntExtra.fst $(INTEXTRA_SRCS) $(FSTAR_EXE)
	$(call msg, "CHERRY", CherryIntExtra)
	$(Q)rm -rf $(INTEXTRA_ABS) && mkdir -p $(INTEXTRA_ABS)/src
	$(Q)ln -s $(INTEXTRA_SRCS) $(INTEXTRA_ABS)/src/
	$(Q)cd intextra && for f in $(addprefix $(INTEXTRA_ABS)/src/,$(notdir $(INTEXTRA_SRCS))) \
	    CherryIntExtra.fst; do \
	  $(FSTAR_EXE) --include $(INTEXTRA_ABS)/src --cache_dir $(INTEXTRA_ABS) \
	    --warn_error -239 --cache_checked_modules --already_cached 'Prims FStar' $$f \
	    > /dev/null || exit 1; done
	$(Q)cd intextra && $(FSTAR_EXE) --include $(INTEXTRA_ABS)/src --cache_dir $(INTEXTRA_ABS) \
	  --already_cached '*' --odir $(INTEXTRA_ABS) --codegen Cherry \
	  --custard_main CherryIntExtra.main \
	  CherryIntExtra.fst -o $(INTEXTRA_ABS)/CherryIntExtra.c > /dev/null
	$(call msg, "CC-ASAN", CherryIntExtra)
	$(Q)$(CHERRY_CC) -std=c11 -Wall -Wextra -Werror -g $(CHERRY_DEBUG) -fsanitize=address,undefined \
	  -fno-sanitize-recover=undefined -I$(INTEXTRA_ABS) -I$(CHERRY_INC) \
	  -x c $(INTEXTRA_ABS)/CherryIntExtra.c $(CHERRY_INC)/cherry.c \
	  -o $(INTEXTRA_ABS)/CherryIntExtra.chexe
	$(call msg, "RUN-ASAN", CherryIntExtra)
	$(Q)ASAN_OPTIONS=detect_leaks=1 $(INTEXTRA_ABS)/CherryIntExtra.chexe
	$(Q)touch $@

all: $(INTEXTRA_DIR)/CherryIntExtra.chran

STRING_DIR = $(CHERRY_DIR)/string
STRING_ABS = $(abspath $(STRING_DIR))
STRING_SRCS = $(HASH_SRC)/FStarC.Effect.fsti \
  $(HASH_SRC)/FStarC.SmallInt.fsti $(HASH_SRC)/FStarC.SmallInt-c.cherry.fst \
  $(HASH_SRC)/FStarC.String.fsti $(HASH_SRC)/FStarC.String-c.cherry.fst
$(STRING_DIR)/CherryString.chran: string/CherryString.fst $(STRING_SRCS) $(FSTAR_EXE)
	$(call msg, "CHERRY", CherryString)
	$(Q)rm -rf $(STRING_ABS) && mkdir -p $(STRING_ABS)/src
	$(Q)ln -s $(STRING_SRCS) $(STRING_ABS)/src/
	$(Q)cd string && for f in $(addprefix $(STRING_ABS)/src/,$(notdir $(STRING_SRCS))) \
	    CherryString.fst; do \
	  $(FSTAR_EXE) --include $(STRING_ABS)/src --cache_dir $(STRING_ABS) \
	    --warn_error -239 --cache_checked_modules --already_cached 'Prims FStar' $$f \
	    > /dev/null || exit 1; done
	$(Q)cd string && $(FSTAR_EXE) --include $(STRING_ABS)/src --cache_dir $(STRING_ABS) \
	  --already_cached '*' --odir $(STRING_ABS) --codegen Cherry \
	  --custard_main CherryString.main \
	  CherryString.fst -o $(STRING_ABS)/CherryString.c > /dev/null
	$(call msg, "CC-ASAN", CherryString)
	$(Q)$(CHERRY_CC) -std=c11 -Wall -Wextra -Werror -g $(CHERRY_DEBUG) -fsanitize=address,undefined \
	  -fno-sanitize-recover=undefined -I$(STRING_ABS) -I$(CHERRY_INC) \
	  -x c $(STRING_ABS)/CherryString.c $(CHERRY_INC)/cherry.c \
	  -o $(STRING_ABS)/CherryString.chexe
	$(call msg, "RUN-ASAN", CherryString)
	$(Q)ASAN_OPTIONS=detect_leaks=1 $(STRING_ABS)/CherryString.chexe
	$(Q)touch $@

all: $(STRING_DIR)/CherryString.chran

# Debug mode (cherry.md): each program breaks a fact F* would have proved, in
# code whose queries are admitted, and must abort with the message below.
# It is also compiled without -DCHERRY_DEBUG, to check that the release
# build compiles cleanly, but not run, as what it does then is undefined (and
# not optimized, which would let GCC diagnose that).
DEBUG_DIR = $(CHERRY_DIR)/debug
DEBUG_ABS = $(abspath $(DEBUG_DIR))
DEBUG_TESTS = DebugMatch DebugProj DebugBoxed DebugIArray DebugUnreachable
DEBUG_MSG_DebugMatch = incomplete match in DebugMatch.get
DEBUG_MSG_DebugProj = incomplete match in DebugProj.main
DEBUG_MSG_DebugBoxed = incomplete match in DebugBoxed.main
DEBUG_MSG_DebugIArray = ImmutableArray.index: index out of bounds
DEBUG_MSG_DebugUnreachable = unreachable code (FStar.Pervasives.false_elim) in DebugUnreachable.impossible
$(DEBUG_DIR)/%.chran: debug/%.fst $(FSTAR_EXE)
	$(call msg, "CHERRY", $*)
	$(Q)rm -rf $(DEBUG_ABS)/$* && mkdir -p $(DEBUG_ABS)/$*
	$(Q)cd debug && $(FSTAR_EXE) --admit_smt_queries true --cache_dir $(DEBUG_ABS)/$* \
	  --cache_checked_modules --already_cached 'Prims FStar' $*.fst > /dev/null
	$(Q)cd debug && $(FSTAR_EXE) --cache_dir $(DEBUG_ABS)/$* \
	  --already_cached '*' --odir $(DEBUG_ABS)/$* --codegen Cherry \
	  --custard_main $*.main \
	  $*.fst -o $(DEBUG_ABS)/$*/$*.c > /dev/null
	$(call msg, "CC", $*)
	$(Q)$(CHERRY_CC) -std=c11 -Wall -Wextra -Werror -I$(DEBUG_ABS)/$* -I$(CHERRY_INC) \
	  -x c $(DEBUG_ABS)/$*/$*.c $(CHERRY_INC)/cherry.c -o $(DEBUG_ABS)/$*/$*.release
	$(call msg, "CC-ASAN", $*)
	$(Q)$(CHERRY_CC) -std=c11 -Wall -Wextra -Werror -g -DCHERRY_DEBUG -fsanitize=address,undefined \
	  -fno-sanitize-recover=undefined -I$(DEBUG_ABS)/$* -I$(CHERRY_INC) \
	  -x c $(DEBUG_ABS)/$*/$*.c $(CHERRY_INC)/cherry.c -o $(DEBUG_ABS)/$*/$*.chexe
	$(call msg, "RUN-ASAN", $*)
	$(Q)if $(DEBUG_ABS)/$*/$*.chexe 2> $(DEBUG_ABS)/$*/$*.err; then \
	  echo "$*: ran to completion in debug mode"; exit 1; fi
	$(Q)grep -qF -- "Cherry debug check failed: $(DEBUG_MSG_$*)" $(DEBUG_ABS)/$*/$*.err \
	  || { cat $(DEBUG_ABS)/$*/$*.err; exit 1; }
	$(Q)touch $@

all: $(addprefix $(DEBUG_DIR)/, $(addsuffix .chran, $(DEBUG_TESTS)))

SMALLINT_DIR = $(CHERRY_DIR)/smallint
SMALLINT_ABS = $(abspath $(SMALLINT_DIR))
$(SMALLINT_DIR)/CherrySmallInt.chran: smallint/CherrySmallInt.fst \
    $(HASH_SRC)/FStarC.SmallInt.fsti $(HASH_SRC)/FStarC.SmallInt-c.cherry.fst $(FSTAR_EXE)
	$(call msg, "CHERRY", CherrySmallInt)
	$(Q)rm -rf $(SMALLINT_ABS) && mkdir -p $(SMALLINT_ABS)
	$(Q)cd smallint && for f in $(HASH_SRC)/FStarC.Effect.fsti \
	    $(HASH_SRC)/FStarC.SmallInt.fsti $(HASH_SRC)/FStarC.SmallInt-c.cherry.fst \
	    CherrySmallInt.fst; do \
	  $(FSTAR_EXE) --include $(HASH_SRC) --cache_dir $(SMALLINT_ABS) \
	    --cache_checked_modules --already_cached 'Prims FStar' $$f \
	    > /dev/null || exit 1; done
	$(Q)cd smallint && $(FSTAR_EXE) --include $(HASH_SRC) --cache_dir $(SMALLINT_ABS) \
	  --already_cached '*' --odir $(SMALLINT_ABS) --codegen Cherry \
	  --custard_main CherrySmallInt.main \
	  CherrySmallInt.fst -o $(SMALLINT_ABS)/CherrySmallInt.c > /dev/null
	$(call msg, "CC-ASAN", CherrySmallInt)
	$(Q)$(CHERRY_CC) -std=c11 -Wall -Wextra -Werror -g $(CHERRY_DEBUG) -fsanitize=address,undefined \
	  -fno-sanitize-recover=undefined -I$(SMALLINT_ABS) -I$(CHERRY_INC) \
	  -x c $(SMALLINT_ABS)/CherrySmallInt.c $(CHERRY_INC)/cherry.c \
	  -o $(SMALLINT_ABS)/CherrySmallInt.chexe
	$(call msg, "RUN-ASAN", CherrySmallInt)
	$(Q)ASAN_OPTIONS=detect_leaks=1 $(SMALLINT_ABS)/CherrySmallInt.chexe
	$(Q)touch $@

all: $(SMALLINT_DIR)/CherrySmallInt.chran

FSTARCLIST_DIR = $(CHERRY_DIR)/fstarclist
FSTARCLIST_ABS = $(abspath $(FSTARCLIST_DIR))
FSTARCLIST_SRCS = $(HASH_SRC)/FStarC.Effect.fsti \
  $(HASH_SRC)/FStarC.List.fsti $(HASH_SRC)/FStarC.List-c.cherry.fst
# The small stack checks that every function runs in constant stack.
$(FSTARCLIST_DIR)/CherryFStarCList.chran: fstarclist/CherryFStarCList.fst \
    $(FSTARCLIST_SRCS) $(FSTAR_EXE)
	$(call msg, "CHERRY", CherryFStarCList)
	$(Q)rm -rf $(FSTARCLIST_ABS) && mkdir -p $(FSTARCLIST_ABS)/src
	$(Q)ln -s $(FSTARCLIST_SRCS) $(FSTARCLIST_ABS)/src/
	$(Q)cd fstarclist && for f in $(addprefix $(FSTARCLIST_ABS)/src/,$(notdir $(FSTARCLIST_SRCS))) \
	    CherryFStarCList.fst; do \
	  $(FSTAR_EXE) --include $(FSTARCLIST_ABS)/src --cache_dir $(FSTARCLIST_ABS) \
	    --cache_checked_modules --already_cached 'Prims FStar' $$f \
	    > /dev/null || exit 1; done
	$(Q)cd fstarclist && $(FSTAR_EXE) --include $(FSTARCLIST_ABS)/src --cache_dir $(FSTARCLIST_ABS) \
	  --already_cached '*' --odir $(FSTARCLIST_ABS) --codegen Cherry \
	  --custard_main CherryFStarCList.main \
	  CherryFStarCList.fst -o $(FSTARCLIST_ABS)/CherryFStarCList.c > /dev/null
	$(call msg, "CC-ASAN", CherryFStarCList)
	$(Q)$(CHERRY_CC) -std=c11 -Wall -Wextra -Werror -g $(CHERRY_DEBUG) -fsanitize=address,undefined \
	  -fno-sanitize-recover=undefined -I$(FSTARCLIST_ABS) -I$(CHERRY_INC) \
	  -x c $(FSTARCLIST_ABS)/CherryFStarCList.c $(CHERRY_INC)/cherry.c \
	  -o $(FSTARCLIST_ABS)/CherryFStarCList.chexe
	$(call msg, "RUN-ASAN", CherryFStarCList)
	$(Q)ulimit -s 1024 && ASAN_OPTIONS=detect_leaks=1 $(FSTARCLIST_ABS)/CherryFStarCList.chexe
	$(Q)touch $@

all: $(FSTARCLIST_DIR)/CherryFStarCList.chran

FSTARCSTRING_DIR = $(CHERRY_DIR)/fstarcstring
FSTARCSTRING_ABS = $(abspath $(FSTARCSTRING_DIR))
FSTARCSTRING_SRCS = $(HASH_SRC)/FStarC.Effect.fsti \
  $(HASH_SRC)/FStarC.SmallInt.fsti $(HASH_SRC)/FStarC.SmallInt-c.cherry.fst \
  $(HASH_SRC)/FStarC.String.fsti $(HASH_SRC)/FStarC.String-c.cherry.fst
$(FSTARCSTRING_DIR)/CherryFStarCString.chran: fstarcstring/CherryFStarCString.fst \
    $(FSTARCSTRING_SRCS) $(FSTAR_EXE)
	$(call msg, "CHERRY", CherryFStarCString)
	$(Q)rm -rf $(FSTARCSTRING_ABS) && mkdir -p $(FSTARCSTRING_ABS)/src
	$(Q)ln -s $(FSTARCSTRING_SRCS) $(FSTARCSTRING_ABS)/src/
	$(Q)cd fstarcstring && for f in $(addprefix $(FSTARCSTRING_ABS)/src/,$(notdir $(FSTARCSTRING_SRCS))) \
	    CherryFStarCString.fst; do \
	  $(FSTAR_EXE) --include $(FSTARCSTRING_ABS)/src --cache_dir $(FSTARCSTRING_ABS) \
	    --cache_checked_modules --already_cached 'Prims FStar' $$f \
	    > /dev/null || exit 1; done
	$(Q)cd fstarcstring && $(FSTAR_EXE) --include $(FSTARCSTRING_ABS)/src --cache_dir $(FSTARCSTRING_ABS) \
	  --already_cached '*' --odir $(FSTARCSTRING_ABS) --codegen Cherry \
	  --custard_main CherryFStarCString.main \
	  CherryFStarCString.fst -o $(FSTARCSTRING_ABS)/CherryFStarCString.c > /dev/null
	$(call msg, "CC-ASAN", CherryFStarCString)
	$(Q)$(CHERRY_CC) -std=c11 -Wall -Wextra -Werror -g $(CHERRY_DEBUG) -fsanitize=address,undefined \
	  -fno-sanitize-recover=undefined -I$(FSTARCSTRING_ABS) -I$(CHERRY_INC) \
	  -x c $(FSTARCSTRING_ABS)/CherryFStarCString.c $(CHERRY_INC)/cherry.c \
	  -o $(FSTARCSTRING_ABS)/CherryFStarCString.chexe
	$(call msg, "RUN-ASAN", CherryFStarCString)
	$(Q)ulimit -s 1024 && ASAN_OPTIONS=detect_leaks=1 $(FSTARCSTRING_ABS)/CherryFStarCString.chexe
	$(Q)touch $@

all: $(FSTARCSTRING_DIR)/CherryFStarCString.chran

FSTARCUTIL_DIR = $(CHERRY_DIR)/fstarcutil
FSTARCUTIL_ABS = $(abspath $(FSTARCUTIL_DIR))
FSTARCUTIL_SRCS = $(HASH_SRC)/FStarC.Effect.fsti \
  $(HASH_SRC)/FStarC.SmallInt.fsti $(HASH_SRC)/FStarC.SmallInt-c.cherry.fst \
  $(HASH_SRC)/FStarC.String.fsti $(HASH_SRC)/FStarC.String-c.cherry.fst \
  $(HASH_SRC)/FStarC.List.fsti $(HASH_SRC)/FStarC.List-c.cherry.fst \
  $(HASH_SRC)/FStarC.Array.fsti $(HASH_SRC)/FStarC.Array-c.cherry.fst \
  $(HASH_SRC)/FStarC.BaseTypes.fsti $(HASH_SRC)/FStarC.BaseTypes-c.cherry.fst \
  $(HASH_SRC)/FStarC.Json.fsti $(HASH_SRC)/FStarC.Format.fsti \
  $(HASH_SRC)/FStarC.Util.fsti $(HASH_SRC)/FStarC.Util-c.cherry.fst
$(FSTARCUTIL_DIR)/CherryFStarCUtil.chran: fstarcutil/CherryFStarCUtil.fst \
    $(FSTARCUTIL_SRCS) $(FSTAR_EXE) $(CHERRY_INC)/cherry.c $(CHERRY_INC)/cherry.h
	$(call msg, "CHERRY", CherryFStarCUtil)
	$(Q)rm -rf $(FSTARCUTIL_ABS) && mkdir -p $(FSTARCUTIL_ABS)/src $(FSTARCUTIL_ABS)/tmp
	$(Q)ln -s $(FSTARCUTIL_SRCS) $(FSTARCUTIL_ABS)/src/
	$(Q)cd fstarcutil && for f in $(addprefix $(FSTARCUTIL_ABS)/src/,$(notdir $(FSTARCUTIL_SRCS))) \
	    CherryFStarCUtil.fst; do \
	  $(FSTAR_EXE) --include $(FSTARCUTIL_ABS)/src --cache_dir $(FSTARCUTIL_ABS) \
	    --cache_checked_modules --already_cached 'Prims FStar' --lax $$f \
	    > /dev/null || exit 1; done
	$(Q)cd fstarcutil && $(FSTAR_EXE) --include $(FSTARCUTIL_ABS)/src --cache_dir $(FSTARCUTIL_ABS) \
	  --already_cached '*' --odir $(FSTARCUTIL_ABS) --codegen Cherry \
	  --custard_main CherryFStarCUtil.main \
	  CherryFStarCUtil.fst -o $(FSTARCUTIL_ABS)/CherryFStarCUtil.c > /dev/null
	$(call msg, "CC-ASAN", CherryFStarCUtil)
	$(Q)$(CHERRY_CC) -std=c11 -Wall -Wextra -Werror -g $(CHERRY_DEBUG) -fsanitize=address,undefined \
	  -fno-sanitize-recover=undefined -I$(FSTARCUTIL_ABS) -I$(CHERRY_INC) \
	  -x c $(FSTARCUTIL_ABS)/CherryFStarCUtil.c $(CHERRY_INC)/cherry.c \
	  -o $(FSTARCUTIL_ABS)/CherryFStarCUtil.chexe
	$(call msg, "RUN-ASAN", CherryFStarCUtil)
	$(Q)ulimit -s 1024 && ASAN_OPTIONS=detect_leaks=1 CHERRY_UTIL_TMP=$(FSTARCUTIL_ABS)/tmp \
	  $(FSTARCUTIL_ABS)/CherryFStarCUtil.chexe arg1
	$(Q)touch $@

all: $(FSTARCUTIL_DIR)/CherryFStarCUtil.chran

FSTARCBASIC_DIR = $(CHERRY_DIR)/fstarcbasic
FSTARCBASIC_ABS = $(abspath $(FSTARCBASIC_DIR))
FSTARCBASIC_SRCS = $(FSTARCUTIL_SRCS) $(HASH_SRC)/FStarC.Format-c.cherry.fst \
  $(HASH_SRC)/FStarC.Filepath.fsti $(HASH_SRC)/FStarC.Filepath-c.cherry.fst \
  $(HASH_SRC)/FStarC.Getopt.fsti $(HASH_SRC)/FStarC.Getopt-c.cherry.fst \
  $(HASH_SRC)/FStarC.Platform.Base.fsti $(HASH_SRC)/FStarC.Platform.Base-c.cherry.fst \
  $(HASH_SRC)/FStarC.Plugins.Base.fsti $(HASH_SRC)/FStarC.Plugins.Base-c.cherry.fst
$(FSTARCBASIC_DIR)/CherryFStarCBasic.chran: fstarcbasic/CherryFStarCBasic.fst \
    $(FSTARCBASIC_SRCS) $(FSTAR_EXE) $(CHERRY_INC)/cherry.c $(CHERRY_INC)/cherry.h
	$(call msg, "CHERRY", CherryFStarCBasic)
	$(Q)rm -rf $(FSTARCBASIC_ABS) && mkdir -p $(FSTARCBASIC_ABS)/src $(FSTARCBASIC_ABS)/tmp
	$(Q)ln -s $(FSTARCBASIC_SRCS) $(FSTARCBASIC_ABS)/src/
	$(Q)cd fstarcbasic && for f in $(addprefix $(FSTARCBASIC_ABS)/src/,$(notdir $(FSTARCBASIC_SRCS))) \
	    CherryFStarCBasic.fst; do \
	  $(FSTAR_EXE) --include $(FSTARCBASIC_ABS)/src --cache_dir $(FSTARCBASIC_ABS) \
	    --cache_checked_modules --already_cached 'Prims FStar' --lax $$f \
	    > /dev/null || exit 1; done
	$(Q)cd fstarcbasic && $(FSTAR_EXE) --include $(FSTARCBASIC_ABS)/src --cache_dir $(FSTARCBASIC_ABS) \
	  --already_cached '*' --odir $(FSTARCBASIC_ABS) --codegen Cherry \
	  --custard_main CherryFStarCBasic.main \
	  CherryFStarCBasic.fst -o $(FSTARCBASIC_ABS)/CherryFStarCBasic.c > /dev/null
	$(call msg, "CC-ASAN", CherryFStarCBasic)
	$(Q)$(CHERRY_CC) -std=c11 -Wall -Wextra -Werror -g $(CHERRY_DEBUG) -fsanitize=address,undefined \
	  -fno-sanitize-recover=undefined -I$(FSTARCBASIC_ABS) -I$(CHERRY_INC) \
	  -x c $(FSTARCBASIC_ABS)/CherryFStarCBasic.c $(CHERRY_INC)/cherry.c \
	  -o $(FSTARCBASIC_ABS)/CherryFStarCBasic.chexe
	$(call msg, "RUN-ASAN", CherryFStarCBasic)
	$(Q)ulimit -s 1024 && ASAN_OPTIONS=detect_leaks=1 CHERRY_UTIL_TMP=$(FSTARCBASIC_ABS)/tmp \
	  $(FSTARCBASIC_ABS)/CherryFStarCBasic.chexe --flag -v 7 rest \
	  > $(FSTARCBASIC_ABS)/stdout.txt 2> $(FSTARCBASIC_ABS)/stderr.txt \
	  || { cat $(FSTARCBASIC_ABS)/stdout.txt $(FSTARCBASIC_ABS)/stderr.txt; exit 1; }
	$(Q)printf 'hello world\nraw\ndone\n' | cmp - $(FSTARCBASIC_ABS)/stdout.txt
	$(Q)printf 'warn w\nerr\n' | cmp - $(FSTARCBASIC_ABS)/stderr.txt
	$(Q)touch $@

all: $(FSTARCBASIC_DIR)/CherryFStarCBasic.chran

# FStarC.Json-c.cherry.fst, against what Yojson.Basic gives for the same inputs.
FSTARCJSON_DIR = $(CHERRY_DIR)/fstarcjson
FSTARCJSON_ABS = $(abspath $(FSTARCJSON_DIR))
FSTARCJSON_SRCS = $(FSTARCSTRING_SRCS) \
  $(HASH_SRC)/FStarC.Json.fsti $(HASH_SRC)/FStarC.Json-c.cherry.fst
$(FSTARCJSON_DIR)/CherryFStarCJson.chran: fstarcjson/CherryFStarCJson.fst \
    fstarcjson/CherryFStarCJson.expected $(FSTARCJSON_SRCS) $(FSTAR_EXE)
	$(call msg, "CHERRY", CherryFStarCJson)
	$(Q)rm -rf $(FSTARCJSON_ABS) && mkdir -p $(FSTARCJSON_ABS)/src
	$(Q)ln -s $(FSTARCJSON_SRCS) $(FSTARCJSON_ABS)/src/
	$(Q)cd fstarcjson && for f in $(addprefix $(FSTARCJSON_ABS)/src/,$(notdir $(FSTARCJSON_SRCS))) \
	    CherryFStarCJson.fst; do \
	  $(FSTAR_EXE) --include $(FSTARCJSON_ABS)/src --cache_dir $(FSTARCJSON_ABS) \
	    --cache_checked_modules --already_cached 'Prims FStar' --lax $$f \
	    > /dev/null || exit 1; done
	$(Q)cd fstarcjson && $(FSTAR_EXE) --include $(FSTARCJSON_ABS)/src --cache_dir $(FSTARCJSON_ABS) \
	  --already_cached '*' --odir $(FSTARCJSON_ABS) --codegen Cherry \
	  --custard_main CherryFStarCJson.main \
	  CherryFStarCJson.fst -o $(FSTARCJSON_ABS)/CherryFStarCJson.c > /dev/null
	$(call msg, "CC-ASAN", CherryFStarCJson)
	$(Q)$(CHERRY_CC) -std=c11 -Wall -Wextra -Werror -g $(CHERRY_DEBUG) -fsanitize=address,undefined \
	  -fno-sanitize-recover=undefined -I$(FSTARCJSON_ABS) -I$(CHERRY_INC) \
	  -x c $(FSTARCJSON_ABS)/CherryFStarCJson.c $(CHERRY_INC)/cherry.c \
	  -o $(FSTARCJSON_ABS)/CherryFStarCJson.chexe
	$(call msg, "RUN-ASAN", CherryFStarCJson)
	$(Q)ulimit -s 1024 && ASAN_OPTIONS=detect_leaks=1 $(FSTARCJSON_ABS)/CherryFStarCJson.chexe \
	  > $(FSTARCJSON_ABS)/stdout.txt
	$(Q)diff -u fstarcjson/CherryFStarCJson.expected $(FSTARCJSON_ABS)/stdout.txt
	$(Q)touch $@

all: $(FSTARCJSON_DIR)/CherryFStarCJson.chran

# FStarC.HashTable-c.cherry.fst, against what OCaml's Hashtbl.Make prints for
# the same operations (see the test's header).
FSTARCHT_DIR = $(CHERRY_DIR)/fstarchashtable
FSTARCHT_ABS = $(abspath $(FSTARCHT_DIR))
CLASS_SRC = $(abspath $(FSTAR_ROOT)/src/class)
DATA_SRC = $(abspath $(FSTAR_ROOT)/src/data)
FSTARCHT_SRCS = $(FSTARCBASIC_SRCS) \
  $(HASH_SRC)/FStarC.Hash.fsti $(HASH_SRC)/FStarC.Hash-c.cherry.fst \
  $(HASH_SRC)/FStarC.Order.fsti $(HASH_SRC)/FStarC.Order.fst \
  $(CLASS_SRC)/FStarC.Class.Deq.fsti $(CLASS_SRC)/FStarC.Class.Deq.fst \
  $(CLASS_SRC)/FStarC.Class.Show.fsti $(CLASS_SRC)/FStarC.Class.Show.fst \
  $(CLASS_SRC)/FStarC.Class.Ord.fsti $(CLASS_SRC)/FStarC.Class.Ord.fst \
  $(CLASS_SRC)/FStarC.Class.Hashable.fsti $(CLASS_SRC)/FStarC.Class.Hashable.fst \
  $(DATA_SRC)/FStarC.HashTable.fsti $(DATA_SRC)/FStarC.HashTable-c.cherry.fst
$(FSTARCHT_DIR)/CherryFStarCHashTable.chran: fstarchashtable/CherryFStarCHashTable.fst \
    fstarchashtable/CherryFStarCHashTable.expected $(FSTARCHT_SRCS) $(FSTAR_EXE) \
    $(CHERRY_INC)/cherry.c $(CHERRY_INC)/cherry.h
	$(call msg, "CHERRY", CherryFStarCHashTable)
	$(Q)rm -rf $(FSTARCHT_ABS) && mkdir -p $(FSTARCHT_ABS)/src
	$(Q)ln -s $(FSTARCHT_SRCS) $(FSTARCHT_ABS)/src/
	$(Q)cd fstarchashtable && for f in $(addprefix $(FSTARCHT_ABS)/src/,$(notdir $(FSTARCHT_SRCS))) \
	    CherryFStarCHashTable.fst; do \
	  $(FSTAR_EXE) --include $(FSTARCHT_ABS)/src --cache_dir $(FSTARCHT_ABS) \
	    --cache_checked_modules --already_cached 'Prims FStar' --lax $$f \
	    > /dev/null || exit 1; done
	$(Q)cd fstarchashtable && $(FSTAR_EXE) --include $(FSTARCHT_ABS)/src --cache_dir $(FSTARCHT_ABS) \
	  --already_cached '*' --odir $(FSTARCHT_ABS) --codegen Cherry \
	  --custard_main CherryFStarCHashTable.main \
	  CherryFStarCHashTable.fst -o $(FSTARCHT_ABS)/CherryFStarCHashTable.c > /dev/null
	$(call msg, "CC-ASAN", CherryFStarCHashTable)
	$(Q)$(CHERRY_CC) -std=c11 -Wall -Wextra -Werror -g $(CHERRY_DEBUG) -fsanitize=address,undefined \
	  -fno-sanitize-recover=undefined -I$(FSTARCHT_ABS) -I$(CHERRY_INC) \
	  -x c $(FSTARCHT_ABS)/CherryFStarCHashTable.c $(CHERRY_INC)/cherry.c \
	  -o $(FSTARCHT_ABS)/CherryFStarCHashTable.chexe
	$(call msg, "RUN-ASAN", CherryFStarCHashTable)
	$(Q)ulimit -s 1024 && ASAN_OPTIONS=detect_leaks=1 $(FSTARCHT_ABS)/CherryFStarCHashTable.chexe \
	  > $(FSTARCHT_ABS)/stdout.txt
	$(Q)diff -u fstarchashtable/CherryFStarCHashTable.expected $(FSTARCHT_ABS)/stdout.txt
	$(Q)touch $@

all: $(FSTARCHT_DIR)/CherryFStarCHashTable.chran

ARRAY_DIR = $(CHERRY_DIR)/array
ARRAY_ABS = $(abspath $(ARRAY_DIR))
$(ARRAY_DIR)/CherryArray.chran: array/CherryArray.fst \
    $(HASH_SRC)/FStarC.SmallInt.fsti $(HASH_SRC)/FStarC.SmallInt-c.cherry.fst \
    $(HASH_SRC)/FStarC.Array.fsti $(HASH_SRC)/FStarC.Array-c.cherry.fst $(FSTAR_EXE)
	$(call msg, "CHERRY", CherryArray)
	$(Q)rm -rf $(ARRAY_ABS) && mkdir -p $(ARRAY_ABS)
	$(Q)cd array && for f in $(HASH_SRC)/FStarC.Effect.fsti \
	    $(HASH_SRC)/FStarC.SmallInt.fsti $(HASH_SRC)/FStarC.SmallInt-c.cherry.fst \
	    $(HASH_SRC)/FStarC.Array.fsti $(HASH_SRC)/FStarC.Array-c.cherry.fst \
	    CherryArray.fst; do \
	  $(FSTAR_EXE) --include $(HASH_SRC) --cache_dir $(ARRAY_ABS) \
	    --cache_checked_modules --already_cached 'Prims FStar' $$f \
	    > /dev/null || exit 1; done
	$(Q)cd array && $(FSTAR_EXE) --include $(HASH_SRC) --cache_dir $(ARRAY_ABS) \
	  --already_cached '*' --odir $(ARRAY_ABS) --codegen Cherry \
	  --custard_main CherryArray.main \
	  CherryArray.fst -o $(ARRAY_ABS)/CherryArray.c > /dev/null
	$(call msg, "CC-ASAN", CherryArray)
	$(Q)$(CHERRY_CC) -std=c11 -Wall -Wextra -Werror -g $(CHERRY_DEBUG) -fsanitize=address,undefined \
	  -fno-sanitize-recover=undefined -I$(ARRAY_ABS) -I$(CHERRY_INC) \
	  -x c $(ARRAY_ABS)/CherryArray.c $(CHERRY_INC)/cherry.c \
	  -o $(ARRAY_ABS)/CherryArray.chexe
	$(call msg, "RUN-ASAN", CherryArray)
	$(Q)ASAN_OPTIONS=detect_leaks=1 $(ARRAY_ABS)/CherryArray.chexe
	$(Q)touch $@

all: $(ARRAY_DIR)/CherryArray.chran

# Section 122.  Extraction to F# is always testable; compiling the result
# needs the .NET 10 SDK, and a consumer who has not got one should see this
# skip rather than fail.  The probe is for the *major version* and not for the
# command: this box shipped an 8.0 SDK, which reads a net10.0 project and
# reports a restore error about a target framework, several steps away from
# anything a reader of this suite would recognize.
DOTNET ?= dotnet
DOTNET10 := $(shell $(DOTNET) --list-sdks 2>/dev/null | grep -c "^1[0-9]\.")
all: $(addprefix $(OUTPUT_DIR)/, $(addsuffix .fsrejected, $(FSREJECT_TESTS)))
all: $(OUTPUT_DIR)/FsSplitHi.fssplit
ifneq ($(DOTNET10),0)
all: $(OUTPUT_DIR)/FsSplitHi.fssplitran
all: $(addprefix $(OUTPUT_DIR)/, $(addsuffix .fsran, $(FS_TESTS)))
else
$(warning no .NET 10 SDK found: skipping the F# run tests)
all: $(addprefix $(OUTPUT_DIR)/, $(addsuffix .fsout, $(FS_TESTS)))
endif

# Section 57.4.  Same treatment as krml just below: extraction to Rust is
# always testable, but *compiling* the result needs a toolchain, and a
# consumer who has not got one should see these skip rather than fail.  The
# reject tests go under the guard too even though several of them never
# reach rustc -- splitting the list by whether it happens to shell out
# would be a rule nobody could keep, and a half-run suite is worse than a
# skipped one.
#
# The probe is a variable so that the skip branch is reachable in a test
# (RUSTC=) on a machine that has rustc, and so that a consumer whose
# toolchain is installed under another name can say so.
RUSTC ?= rustc
ifneq ($(shell command -v $(RUSTC) 2>/dev/null),)
# Section 62.1.  [.rsran] runs krml before it runs rustc, so rustc alone is
# not enough of a guard: on a machine with rustc and no karamel this list
# used to be built and every target died with "krml: not found".  That is
# exactly CI, which passes KRML_EXE= rather than installing krml on the
# PATH.  [.rustrejected] stays outside the krml guard because it shells out
# to nothing but fstar.exe.
ifneq ($(KRML_FOUND),)
all: $(addprefix $(OUTPUT_DIR)/, $(addsuffix .rsran, $(RUST_TESTS)))
all: $(addprefix $(OUTPUT_DIR)/, $(addsuffix .rssplit, $(RUSTSPLIT_TESTS)))
else
$(warning krml not found: skipping the Rust run tests)
endif
all: $(addprefix $(OUTPUT_DIR)/, $(addsuffix .rustrejected, $(RUSTREJECT_TESTS)))
else
$(warning rustc not found: skipping the Rust tests)
endif

# Only when karamel is available: the OCaml backend is always testable, the
# C one needs a toolchain.  Found by path and not by name -- see 62.1.
ifneq ($(KRML_FOUND),)
all: $(addprefix $(OUTPUT_DIR)/, $(addsuffix .cran, $(KRML_TESTS)))
# Section 42.6.  Two krml runs and a link, so it needs karamel as much as any
# of the above; the refusal test does not and stays outside.
all: $(OUTPUT_DIR)/SepAppK.ran
else
$(warning krml not found: skipping the karamel C tests)
endif

# The result type is peeled down to the last arrow, through both abbreviations.
GREP_RetArity += ") : Prims.int ="

# Section 8.2: a realized type's OCaml shape is the hand-written one.
# [FStar.Pervasives.dtuple3] is a one-constructor *variant* there, so there is
# no record to recover and no field to project.  Its second and third
# parameters are arities -- [a -> Type] and [a -> b a -> Type] -- and section
# 18.2 is what lets them be written honestly: every argument they take is a
# value, so each denotes one target type and [bool] and [string] are it.  They
# used to be [Obj.t].
FLAGS_Realized    = --warn_error -367
GREP_Realized     = "FStar_Pervasives.Mkdtuple3" \
                    "(Prims.int, bool, string) FStar_Pervasives.dtuple3" \
                    "match d with"
# No record recovery, no projection, and the erased GTot call is gone.
# No record recovery, no projection, no erased GTot call -- and no [Obj.t].
NOGREP_Realized   = "u__1" "gmagic" "Obj.t"
