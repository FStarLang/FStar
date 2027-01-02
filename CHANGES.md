master
==========

Guidelines for the changelog:
- There should be an entry, however brief, for each user-facing change to F*.
- Entries should include a link to a PR if at all possible, which can provide
  rationale and a detailed technical explanation.
- Each section lists PRs in ascending numerical order, then entries without a PR
  in roughly chronological order.
- Changes that break existing code should explain how to update the code,
  possibly with details in the PR or links to sample fixes (for example, changes
  to F*'s test suite).

## Function domains

  * Subtyping no longer relates functions with different domains, which was
    unsound (#5239): `int -> t` is not a subtype of `nat -> t`. Codomains are
    still covariant, and effects are still subsumed.
    Where a function is used at a smaller domain, F* now inserts an
    eta-expansion, so most programs are accepted as before. However, the
    result is a different function: with `f : int -> t`, the function
    `(f <: nat -> t)` is `fun (x:nat) -> f x`, which is not equal to `f`.

    In return, functional extensionality holds for all functions, without
    restricting them first: see `extensionality` in
    `FStar.FunctionalExtensionality`. `restricted_t`, `^->`, `on_dom`, `on` and
    `feq` remain, but they are now the plain arrow, identity functions and
    pointwise equality, and can be removed from client code.

    To update code:
    - An equality between functions that were related by domain subtyping only
      holds on the smaller domain: state it pointwise, or between the
      restrictions.
    - If a proof relating functions whose domains depend on different terms
      fails, call `extensionality`, or a congruence lemma with pointwise
      hypotheses for the function that takes them as arguments.
    - In the body of a `let rec`, the recursive function must be applied to all
      the arguments that its termination metric depends on.

## SMT solver

  * The default Z3 version is now 5.3.0. Binary packages include this
    version, and `.scripts/get_fstar_z3.sh` installs it for source builds.
    Proofs may need additional hints when moving from an older solver;
    `--z3version` can still select an installed older version explicitly.

## Compilation targets

  * A module can have tagged interfaces and implementations, written
    `A-ocaml.fst`, `A-s2.qemu.fst`, `A-s3-c.fst`, ...  Tags are sets of
    hierarchical atoms (`s2.qemu` implies `s2`).  A file sees, for each
    module, the most specific file whose tag its own tag implies; common
    files are the fallback.  Extraction selects files for `--target` plus a
    language atom picked from `--codegen`.  Files whose names contain a dash
    followed by a valid tag are now read this way.  See
    `doc/ref/targets.md`.

## Custard is the only extraction backend

  * The legacy extraction pipeline (`src/extraction`: the per-module OCaml,
    F#, plugin and krml backends, and `--codegen Extension`) has been removed.
    All extraction now goes through Custard, the whole-program compiler
    described in `doc/ref/custard.md`.

  * `--custard_backend` is renamed to `--codegen`, which now takes `OCaml`,
    `FSharp`, `KrmlC`, `KrmlRust`, `C` or `Plugin` (an OCaml plugin linked
    against the compiler). `--codegen Custard` and `--codegen krml` are gone:
    replace `--codegen Custard --custard_backend X` by `--codegen X`, and
    `--codegen krml` by `--codegen KrmlC` (or `KrmlRust`). Every extraction
    run needs an entry point: `--custard_main`, `--custard_entry` or
    `--custard_entry_module`.

  * Removed options: `--extract`, `--extract_module`, `--extract_namespace`,
    `--no_extract`, `--cmi`, `--codegen-lib`, `--krmloutput`,
    `--no_location_info`, `--use_nbe_for_extraction`. (`--read_krml_file`
    stays, and dumps the `.krml` files Custard writes.)

  * `--dep full` no longer emits rules or variables for `.ml`, `.fs` or
    `.krml` files (`ALL_ML_FILES`, `ALL_KRML_FILES`, ...); `--dep dune` only
    emits checking rules. Write one explicit extraction rule per program
    instead; see `examples/hello` and `mk/test.mk`.

  * The F# library (`fsharp/base`, `ulibfs`) and Pulse's `pulse2rust` are
    removed. The F# backend still exists (`--codegen FSharp`).

  * Variables that F* and Pulse introduce for subexpressions (`uu___`,
    `__anf0`) and for the scrutinee of `let (x, y) = e` (`_letpattern`) are
    named in the extracted code after what they are bound to: `a_i` for
    `a[i]`, `r_val` for `!r`, `f_result` for a call of `f`, `plus_result` for
    `x + y`. Extracted code that is checked in will change accordingly.

  * New conversions from `bool` to machine integers, giving 1 for `true` and
    0 for `false`: `FStar.Int.Cast.bool_to_uint32` (and the other signed and
    unsigned widths up to 64 bits) and `FStar.SizeT.bool_to_sizet` (issue
    #5176). They are compiled to a cast in C, `(uint32_t)b`, whereas the
    conditional `if b then 1ul else 0ul` needs a temporary.

  * `--codegen C`/`Cherry`: a global that must be assigned at run time (by
    the generated `<unit>_init_globals`, or `custard_init_globals` without
    `--custard_unit`) is now an error (401) when the output has no generated
    `main` to call the initializer (issue #4796). Pass the new option
    `--custard_init_globals` to acknowledge that the embedding code calls
    it; the initializer is then always emitted and declared in the header,
    even when it has nothing to do. Cherry plugins (`cherry_dynlink`) now
    fail to load, rather than silently registering nothing, when the shared
    object does not define `<stem>_init_globals`; `--codegen Plugin` passes
    the option and names the unit after the file.

  * The attributes `FStar.Attributes.CNoInline` and
    `FStar.Tactics.Effect.postprocess_for_extraction_with` are removed;
    Custard silently ignored both (issues #4867, #4901). Use
    `postprocess_with` (which also affects typechecking) or
    `normalize_for_extraction` instead of `postprocess_for_extraction_with`.

  * The deprecated attribute `FStar.Attributes.must_erase_for_extraction` is
    removed (issue #5209). Use `erasable` instead. An `erasable` inductive
    type must also be marked `noeq`.

  * The OCaml library `fstar.lib` no longer contains OCaml extracted from
    ulib; it holds only the hand-written realizations in `ulib/ml/app`
    (now including `FStar_SizeT`). Custard compiles the rest of ulib into
    each program. OCaml code that linked against an extracted ulib module
    (e.g. `FStar_Int_Cast`, `FStar_Seq_Base`) must now be produced by Custard
    as part of the program.

  * `[@@custard_c_closure_prologue p]` now takes a single string and *copies*
    every function the decorated definition reaches, once per distinct
    prologue, rather than adding a prologue to the shared originals (issue
    #4711). The copies are `static`, carry `p`, and are named after it
    (`f__avx2` for `__attribute__((target("avx2")))`); everything else keeps
    calling the undecorated originals. This makes CPU `target(...)` prologues
    safe: a function reached without a runtime CPU check is never given one,
    and seeds with different targets no longer share a callee. Drop the
    second ("shared") argument: for CUDA, `__device__` alone is now correct.
    Globals are no longer decorated (and error 383 is gone): a CUDA table
    read from device code needs an explicit `[@@CPrologue "__device__"]`.

  * New `[@@custard_c_closure_guard "cond"]` wraps the decorated definition
    and the copies its closure prologue makes in `#if cond ... #endif`, so
    code for one architecture (`target("avx2")`, intrinsics) is not compiled
    on another. New `[@@custard_c_ifdef "cond"]` on an `assume val x : bool`
    compiles `if x then .. else ..` to `#if cond / #else / #endif`, which is
    how a caller guards both the call and its runtime CPU check. Direct-to-C
    backend only; any other use of the flag is error 398.

  * `fstar.exe --cc_plugin`, and `--load` when it compiles a plugin's C, no
    longer require the C compiler that `fstar.exe` was built with: if it
    cannot be run, they try `clang` and then `cc` (issue #5051). A compiler
    set in `$FSTAR_CC` is still the only one used.

  * Tuples are no longer exempt from newtype collapse on the C backends
    (`--codegen C`, `Cherry` and `KrmlC`): a tuple with one field left after
    erasure is now that field, so `t & unit` is compiled to `t` rather than
    to a one-field struct `FStar_Pervasives_Native_tuple2__t_unit`. Code that
    calls extracted functions using such a type must be adapted. To keep a
    one-field struct in C, declare your own type with `[@@custard_opaque]`.

## New `Nd` effect for nondeterministic, but terminating, computations

  * `Nd` (an instance of the new primitive effect `NDET`) sits strictly
    between `Tot` and `Dv`. `Dv` relaxes `Tot` in two independent ways:
    computations may diverge, and computations are not functions (nothing
    relates the results of two calls). `NDET` only relaxes the second: an
    `Nd` computation is nondeterministic, but always terminates.

    ```fstar
    assume val f : unit -> Nd int
    let _ () : Nd unit = let x = f () in let y = f () in assert (x == y) // fails
    let rec loop (x:int) : Nd int = loop x                               // fails: termination
    ```

    The effect lattice is now `PURE ~> NDET ~> DIV`, and `NDET ~> TAC`, so
    `Tot` computations may be used where `Nd` is expected, and `Nd`
    computations where `Dv` or `Tac` is expected. As for `DIV`, there is no
    `GHOST ~> NDET` edge.

  * **Top-level `Nd` definitions no longer warn.** Because `Nd` terminates,
    `let global = f ()` really does denote a value, so it is accepted
    silently: no warning 272 (*top-level let-bindings must be total*) and no
    `Prims.nonempty` proof obligation. `Dv` at the top level is unchanged.

    The effect is still *masked*, exactly as for `Dv`: the binding gets no
    defining equation in the SMT encoding and is not delta-unfolded. So two
    globals defined by the same nondeterministic expression are not provably
    equal, which is what makes `Nd` usable for allocating global state.

    ```fstar
    assume val f : unit -> Nd int
    let g1 = f ()
    let g2 = f ()
    let _ = assert (g1 == g2)  // fails, as it must
    ```

  * **`Pulse.Lib.GlobalVar.mk_gvar` is now `Nd`** (issue #4534). It used to be
    a pure total function, so two global variables declared with the same
    initializer were provably equal, while extraction gives each `let` its own
    call to the initializer — enough to prove `False` about extracted code.

  * **`FStar.Sealed` is now an interface to nondivergent values.**
    `FStar.Sealed.unseal : sealed a -> Nd a` has been added: unsealing is
    total, but nondeterministic, which is exactly what keeps it compatible
    with `sealed_singl`. `map_seal` and `bind_seal` now take `Nd` functions
    (`a -> Nd b` and `a -> Nd (sealed b)`), so their arguments may themselves
    unseal.

    `FStar.Tactics.unseal` (i.e. `FStar.Stubs.Tactics.Unseal.unseal`) is now
    just `FStar.Sealed.unseal` coerced into `Tac`, and is kept for
    compatibility; existing metaprograms need no change. New code can use
    `FStar.Sealed.unseal` directly, in `Nd` or in any effect above it.

## `new` no longer implies that a type is distinct from every other type, unless it really declares a type constructor

  * **`assume new type b : int -> bool` used to prove `False`** (issue #4521).
    `new` made the SMT encoder emit a `constructor_distinct` axiom, fixing a
    fresh `Term_constr_id` for the declared symbol, but it could be written on
    *any* `assume val`, including ones whose result type is not a sort. Since
    the primitive types have inversion axioms phrased over the very same
    `Term_constr_id`, fixing an id for `b x : bool` contradicts
    `bool_inversion`:

    ```fstar
    assume new type b : int -> bool
    let bad (x:int) : Lemma False = (assert (b x == true); assert (b x == false))
    ```

    and likewise for `int`, `string` and `unit` result types.

    The axiom is now emitted only when the declaration really does introduce a
    type constructor, i.e. when its result type, after normalization, is a
    `Type u`. Writing `new` on anything else is ignored, with a new warning 363
    (`Warning_IgnoredNewQualifier`); just drop it. Proofs that leaned on the old
    behaviour were leaning on an inconsistency;
    `tests/bug-reports/closed/Bug185.fst` had its `decreases` clause inferred
    inside such a context and now states it explicitly.

  * **The other things `new` controlled are now inferred from the shape of the
    declaration, so they no longer need the qualifier.** Being rigid rather
    than SMT-equatable during unification, and being usable as the head of a
    match scrutinee's type, now hold for any `assume`d declaration whose result
    type is a sort, with or without `new`.

    `new` itself is *not* inferrable, and remains meaningful: an abstract type
    in an interface,

    ```fstar
    val foo : Type0
    val foo_eq_int : unit -> Lemma (foo == int)
    ```

    is indistinguishable from an assumed type constructor to a client, yet the
    implementation may perfectly well define `let foo = int`. Writing `new`
    there is rejected, since `foo` has a definition, and that is exactly the
    side condition that makes the axiom sound.

    Because `Type`-valued `assume val`s are no longer SMT-equatable, a type
    mismatch that used to be deferred to the solver may now be reported by the
    unifier instead; this uncovered a genuinely wrong type annotation in
    `FStarC.Extraction.ML.Modul`. It also makes `Prims.prop` rigid, so a
    subtyping check against it now reports a failure rather than emitting an
    SMT guard equating it with another type.

  * **The `pretype_axiom` emitted for `new` declarations is gone.** It said that
    the type of a term determines `PreType` of that term, i.e. that
    `x : t a /\ x : t b` implies `t a == t b` — note that `PreType` is an
    uninterpreted function of the *value*, so this was never injectivity of
    `t`. Nothing about an assumed type justifies it and nothing relied on it.
    Inductives are unaffected; there the constructor ids are real datatype ids.

    Changing which declarations get these axioms perturbs the solver's search,
    so a proof sitting right at the default rlimit may now need a bigger one;
    `FStar.UInt.shift_right_value_aux_3`,
    `FStar.Algebra.CommMonoid.Fold.Nested` and two lemmas in
    `Pulse.Lib.HashTable.Spec` did.

## Overloading by type

  * **A name may now denote several things at once, and F* uses the types at
    the occurrence to decide which is meant.** Previously, when two modules in
    scope defined the same name, the innermost `open` won and the other name
    could only be reached by qualifying it.

    ```fstar
    module IntOps  let f (x:int) : int = x + 1
    module BoolOps let f (x:bool) : bool = not x

    module Client
    open IntOps
    open BoolOps
    let a : int  = f 0      // IntOps.f
    let b : bool = f true   // BoolOps.f
    let c : int -> int = f  // IntOps.f, from the expected type alone
    ```

    Resolution filters the candidates by arity, then by the type of each
    explicit argument, then by the expected type; it eliminates a candidate
    only when its type definitely does not fit, comparing types by their head
    symbol alone and allowing for the coercions F* inserts. Where the type of
    an argument has a known head, candidates whose formal at that position also
    has a known head are preferred over those whose formal is, say, a type
    variable, as they are more specific. Whatever survives, the innermost is
    taken, which is the answer scope-order resolution would have given.
    Operators participate on the same terms, `( + )` being simply the name
    `op_Plus`.

    `--ext fstar:overload=off` restores the old behaviour.
    `--ext fstar:overload=strict` reports error 362 wherever more than one
    candidate survives, as a diagnostic aid.

  * **The machine integer modules name their operators `+ - * / % < <= > >=`.**
    `FStar.UInt8/16/32/64/128`, `FStar.Int8/16/32/64/128`, `FStar.SizeT` and
    `FStar.PtrdiffT` used to export `+^`, `-^`, `*^`, `/^`, `%^`, `<^`, `<=^`,
    `>^` and `>=^`, whose `^` existed only to avoid clashing with `Prims` and
    with each other. Overloading removes the need for it.

    To update existing code, drop the `^` from those nine operators. The old
    spellings remain as deprecated aliases (warning 288), so code written
    against the earlier library still checks, and a downstream project can be
    migrated at its own pace; `--warn_error -288` silences the warning
    meanwhile. The other `^`-suffixed operators are unchanged: the wrapping and
    underspecified arithmetic (`+%^`, `+?^`, `-%^`, `-?^`, `*%^`, `*?^`), the
    bitwise and shift operators (`&^`, `|^`, `^^`, `<<^`, `>>^`), and equality
    (`=^`, `<>^`). Equality keeps its `^` because `Prims.( = )` has type
    `#a:eqtype -> a -> a -> bool`, whose argument type is not a rigid head, so
    the `Prims` candidate could never be eliminated.

  * **`Pulse.Lib.BoundedIntegers` is gone.** It emulated the above with a
    typeclass. Replace `open Pulse.Lib.BoundedIntegers` with an `open` of the
    integer module you use, optionally restricted:

    ```fstar
    open FStar.SizeT { v, fits, (+), (-), ( * ), (/), (%), (<), (<=), (>), (>=) }
    ```

    Uses that were generic in the class rather than at one integer type need a
    concrete definition instead; overloading resolves a name by type but is not
    parametric polymorphism.

## Pulse

  * Breaking: the hash tables take their hash function from a type class,
    `Pulse.Class.Hashable.hashable`, instead of storing a function pointer.
    `Pulse.Lib.HashTable.alloc` and `Pulse.Lib.HashTableChained.create` no
    longer have a `hashf` argument, and `ht_t` no longer has a `hashf` field.
    To migrate, declare `instance _ : hashable key = { hash = hashf }` where
    `models` is used on such a table, and drop the argument.  The instance
    comes right after the key and value types, so calls that pass later
    implicits explicitly need one more `#_`.  `same_sz_and_hashf` is now
    `same_sz`.

  * New `Pulse.Lib.Indexable`: a type class of containers with random access,
    with instances for arrays, array pointers, slices and vectors.  `Pulse.Lib.Sort.Merge.sort`
    and `Pulse.Lib.Swap.swap` are written once for all of them, and Custard
    specializes them to each container.

    Breaking: `Pulse.Lib.Sort.Merge.Array` and `Pulse.Lib.Sort.Merge.Slice` are
    removed; use `Pulse.Lib.Sort.Merge`.  `Pulse.Lib.Swap.Array` and
    `Pulse.Lib.Swap.Slice` keep their interfaces but now call
    `Pulse.Lib.Swap`, so a karamel `-bundle` that lists the modules to include
    may also need `Pulse.Lib.Swap` and `Pulse.Lib.Indexable`.

  * `Pulse.Lib.InsertionSort.insertion_sort` sorts any `indexable` container
    instead of only arrays, and its postcondition gives the length.

  * New `Pulse.Lib.BinaryHeap`: in-place `push` and `pop` for a min-heap in the
    first elements of any `indexable` container.  `Pulse.Lib.PriorityQueue` uses
    it, and `extract_min` no longer requires `SizeT.fits (2 * n + 2)`.

  * `Pulse.Lib.ArrayPtr` works on OCaml and F#, as an array and an offset, and
    so does splitting a `Pulse.Lib.Slice`, which used to fail at run time.
    New `ArrayPtr.from_array_range` and `to_array_range` convert between a
    `pts_to_range` and a pointer to that part of the array.

  * New `Pulse.Lib.Atomic` (issue #4671): sequentially consistent atomic
    cells over `bool`, `UInt8`..`UInt64`, `Int8`..`Int64` and `SizeT`, with
    `load`, `store`, `exchange`, strong `compare_exchange`, and, on unsigned
    integers, `fetch_add`/`sub`/`and`/`or`/`xor`.  `atomic_box t` is a
    heap-allocated cell and `atomic_ref t` a reference to one.  On C they are
    `_Atomic(t)` (include `share/pulse/runtime/Pulse_Lib_Atomic_runtime.h`);
    on OCaml, `t Atomic.t`.  On C only, `Pulse.Lib.Atomic.Ref` turns any
    `ref (atomic_t t)` (a local, an array element, ...) into an
    `atomic_ref t`.

  * Breaking: `Pulse.Lib.Primitives` (and its C header
    `Pulse_Lib_Primitives_runtime.h`) is removed, and `Pulse.Lib.Pervasives`
    no longer includes it; use `Pulse.Lib.Atomic` instead.  Migrate cells
    from `ref U32.t`/`Box.box U32.t` to `atomic_ref U32.t`/`atomic_box U32.t`
    (allocate boxes with `alloc_box`), and replace `read_atomic[_box]`,
    `write_atomic[_box]` and `cas[_box]` with `load[_box]`, `store[_box]` and
    `compare_exchange[_box]`.  The new CAS postcondition is an `if ok then ..
    else ..`, eliminated by branching on `ok`, so drop the `elim_cond_true` /
    `elim_cond_false` that followed `cas`; its failure case also proves the
    values differ.  `cond`, `elim_cond_*` and `intro_cond_*` are now defined
    in `Pulse.Lib.Pervasives`.

  * Breaking: `Pulse.Lib.AVLTree` orders its keys with the
    `Pulse.Lib.TotalOrder.total_order` class.  Drop the `cmp` argument of
    `insert_avl`, `delete_avl` and `pop_min`, declare an instance for the key
    type, and write `create t ()` for `create t`.  `is_tree` now says that the
    tree is ordered and balanced, and `mem` is a binary search.  Unlike `cmp`,
    `total_order` requires keys that compare equal to be equal. Nodes store a
    balance factor, so updates no longer recompute heights, and extract with
    `--codegen C`.

  * Custard: `[@@custard_extern]` on a type abbreviation now makes it an
    external type, like on an `assume val`, so that a target-tagged
    implementation can realize an abstract type of its interface.

  * Custard: a type class method of several arguments can now be marked
    `[@@@FStar.Attributes.custard_inline]` with `--codegen C`. Calls to it
    were rejected as partial applications (error 368).

  * `x |-> y` no longer relies on `has_pts_to` instances for `erased r`,
    `frac r` and `Seq.lseq a n` (which needed the now-removed `noinst`
    attribute). Instead, `has_pts_to p ?r` is resolved from `p` before `y` is
    checked, so `y : erased r` gets a `reveal` and `y : lseq a n` is accepted
    by subtyping; and `x |-> Frac f v` is a separate overload of `( |-> )`,
    defined in `Pulse.Class.PtsTo.FracOp` and chosen by the type of its
    argument. Source syntax is unchanged. The class itself now lives in
    `Pulse.Class.PtsTo.Base` (re-exported by `Pulse.Class.PtsTo`). Instances
    of `has_pts_to` must be determined by the pointer type alone.

  * A Pulse conditional whose postcondition is annotated may now also carry a
    `requires` clause, which restricts the annotation to a part of the context:

    ```
    let mut x = 6;
    let mut y = 7;
    if (!x < !y)
      requires live y
      ensures y |-> 42
    { y := !x + 36; }
    ```

    The `requires` is proven against the context at the conditional, and the
    leftover frame (here `x |-> 6`) is added back to the `ensures` to form the
    postcondition of the conditional. Without a `requires`, an `ensures` must
    still describe the whole context, as before, so existing code is unaffected.
    Fixes https://github.com/FStarLang/FStar/issues/4417.

  * An `if` annotated with an `ensures` (with or without a `requires`) now
    infers its effect in all cases, rather than only when its branches do not
    need the annotation themselves. Previously, a divergent call in a branch
    that also allocated a mutable local (or otherwise required a postcondition
    hint) was rejected even inside a `divergent fn`. As for labeled blocks, an
    annotation on a conditional fixes only its postcondition slprop; its effect
    is that of the enclosing computation.
    Fixes https://github.com/FStarLang/FStar/issues/4418.

  * Each branch of a Pulse `match` is now checked under the additional
    hypotheses that the scrutinee does *not* match any of the *preceding*
    patterns, one hypothesis per preceding pattern, of the form
    `squash ((match sc with | p -> true | _ -> false) == false)`. Previously
    a branch only got the equation relating the scrutinee to its own pattern,
    so a wildcard or variable pattern learned nothing at all about the
    scrutinee (its own equation `sc == x` being vacuous). For instance,
    `match n { 0 -> { ... } _ -> { assert (pure (n =!= 0)); ... } }` now
    verifies. The new hypotheses are pushed *before* the branch's own
    equation, which must remain the last binding in scope for
    `Pulse.Lib.Core.match_rename_tac` to find it. This is a strict
    strengthening of the context, so existing proofs continue to work; only
    error messages that print the proof context change.

  * Pulse now distinguishes terminating from possibly-divergent computations at
    the type and surface-syntax level. The computation type `stt` is split into
    `stt` (terminating, surface keyword `fn`) and `stt_div` (possibly divergent,
    surface keyword `divergent fn`). A terminating `stt` computation lifts
    silently into `stt_div` (via `Pulse.Lib.Core.lift_stt_div`), and divergence
    is infectious: any computation that sequences a divergent step is itself
    divergent.

    Consequences for existing code:
    - A `while` loop with no `decreases` measure is now a divergent computation.
      To keep such a function terminating (a plain `fn`), add a `decreases`
      clause to the loop, placed after the `invariant`/`ensures` clauses:
      `while (...) invariant (...) decreases (<nat measure>) { ... }`.
      Genuinely non-terminating loops (e.g. spin/CAS-retry loops) must instead
      live in a function declared with `divergent fn`.
    - A recursive `fn rec` must now prove termination with a `decreases` clause,
      or be declared `divergent fn rec`. Concurrency primitives that block or
      spin (e.g. `Pulse.Lib.SpinLock.acquire`, `Mutex.lock`, `Par.par`, the task
      pool's `spawn`/`await`/`teardown_pool`) are now `divergent`, so any function
      that uses them is divergent too.
    - `Pulse.Lib.Par` gains `par_div`, a divergent-accepting sibling of `par`.
    - `Pulse.Lib.Task`'s task thunks (`task_f`) are now possibly divergent
      (`stt_div`), so `spawn`/`spawn_` can spawn divergent tasks (including
      recursively-spawning ones). A terminating task must be lifted at the call
      site, e.g. `spawn_ p (fun () -> lift_stt_div (f ()))`.

    (The PulseCore model currently defines `stt_div = stt`; a foundational model
    of divergence is future work.)

  * A destructuring `let` may now carry attributes on the whole pattern:
    `let [@@@inline_let] (a, b) = e;`. They are put on the binding of `e`,
    so `inline_let` substitutes `e`, and then its components, into the body,
    as `[@@inline_let] let (a, b) = e in ...` does in F*. Attributes written
    on `a` or `b` are still ignored.
    Fixes https://github.com/FStarLang/FStar/issues/4620.

## Core typechecker

  * Fixes https://github.com/FStarLang/FStar/issues/4401. A top-level definition
    whose body has a non-total effect (`Div`, `ML`, etc.) is only accepted if its
    type is provably inhabited. Previously such definitions silently eliminated
    divergence, which was unsound: `let bad : False = loop ()` typechecked with
    only a warning.

    Concretely, `let foo : ty = e` where `e` has a divergent effect now incurs an
    extra proof obligation `nonempty ty`. This mirrors what Lean does for
    `partial def`. The obligation is discharged automatically for the few
    obviously inhabited types the normalizer already recognizes (`bool`, `int`,
    `string`, `exn`, and arrows into those). For any other type, supply a
    witness with a top-level proof before the definition:

    ```
    let _ : nonempty (int & bool) = nonempty_intro (1, true)
    let foo : int & bool = compute_int_and_bool ()
    ```

    The obligation is a *ground* fact, so it must be stated at exactly the type
    F* computes. Note that a top-level definition is generalized, so for a
    polymorphic definition the obligation is about the whole quantified type;
    naming that type makes it easy to state the witness:

    ```
    let impossible_ty = #a:Type0 -> u:unit{False} -> Tot a
    let _ : nonempty impossible_ty =
      nonempty_intro #impossible_ty (fun (#a:Type0) (u:unit{False}) -> false_elim #a ())
    val impossible : impossible_ty
    let impossible = failwith "this won't happen"
    ```

    (Lemmas with `SMTPat (nonempty t)` are not yet useful here, since the facts
    needed are ground and F* cannot currently register a trigger-free lemma.
    Once it can, library patterns will discharge these obligations
    automatically.)

  * Fixes https://github.com/FStarLang/FStar/issues/4463. Normalizing a nested
    chain of projections that are *stuck* (because the scrutinee never reduces
    to a constructor) is no longer quadratic in the depth of the chain. The
    normalizer reduces the scrutinee of a projector to weak head normal form
    speculatively, and used to discard that work whenever the projection turned
    out to be stuck, so the enclosing pass reduced the very same subterms all
    over again; the reduced scrutinee is now kept. Two related fixes: the weak
    head normal form is memoized in its own cell instead of evicting the memo of
    the enclosing strong normalization (the pathology of #4394), and the config
    it uses is cached so that memo lookups still succeed on physical equality.

  * The `--ext no_prim_proj` option is removed. It was meant as an escape hatch
    for the switch to declaration-only projectors, but since projectors no
    longer have a definition to fall back to, all it did was make every
    projection permanently stuck.

  * `nonempty` is now a lang item and lives in `Prims`; the module
    `FStar.Nonempty` has been removed. Replace `FStar.Nonempty.nonempty` (and
    `nonempty_intro`/`nonempty_elim`) with the corresponding `Prims` names, and
    drop any `open FStar.Nonempty`. Note that `Prims.nonempty` is transparent,
    whereas `FStar.Nonempty.nonempty` was abstract.

  * PR https://github.com/FStarLang/FStar/pull/4605: the `--compat_pre_core`
    option and the `with_compat_pre_core` tactic primitive are removed. They
    let tactics skip the Core typechecker's check of the terms they solve
    goals with, or drop its proof obligations, which is unsound. Code that
    relied on them must make its tactics produce terms that Core accepts,
    e.g. by leaving their proof obligations as goals.

  * PR https://github.com/FStarLang/FStar/pull/5153: matching on a constant
    pattern with `nbe` no longer skips a branch that could match. A symbolic
    component of the scrutinee, as in `match (x, 0) with | (1, _) -> ...`, and
    a machine-integer constant were always treated as different from the
    pattern, which was unsound.

  * PR https://github.com/FStarLang/FStar/pull/5080. The positivity check now
    also looks at the scrutinee of a `match`, and, for exceptions, at earlier
    types and definitions that mention `exn`. For example,
    `noeq type t = | C : (exn -> bool) -> t` can no longer be the payload of an
    exception.

## Syntax

  * `when` clauses in `match` branches are now supported in verified code
    (previously, error 236). The clause is known to hold in its branch, and to
    be false in the later ones if the pattern matches; exhaustiveness takes
    this into account:

    ```
    let f (x:int) : y:nat{y == x \/ y == -x} =
      match x with
      | y when y >= 0 -> y
      | y when y < 0 -> -y
    ```

    The effect of a clause is one of the match: a ghost one makes the match
    ghost, and one in `Dv` or `ML` makes it effectful. As the result of an
    effectful clause cannot be named, only what its type says is known, in its
    branch and in the later ones: with `val f (x:int) : ML (b:bool{b ==> x > 0})`,
    the branch `| y when f y -> ...` knows `y > 0`. Such a branch does not count
    for exhaustiveness. An effectful clause is still error 236 if its effect, or
    that of the match, is reifiable (e.g., `Tac`).

    The effect of a clause used to be ignored in lax code: a function annotated
    as total whose only effect is that of a clause is now rejected (error 34)
    there too, and must be annotated with that effect. The reflected syntax has no
    `when` clauses: `inspect` returns `Tv_Unsupp` on a match with some, rather
    than silently dropping them. Pulse's own `match` statement does not support
    them.

  * Operator names are now mangled uniformly. An operator is turned into an
    identifier by naming each of its characters and joining the names with
    underscores, under an `op_` prefix; there are no longer any special cases.
    For instance `( + )` is `op_Plus` (not `op_Addition`), `( <= )` is
    `op_Less_Equals` (not `op_LessThanOrEqual`) and `( .[] )` is
    `op_Dot_Lbrack_Rbrack` (not `op_String_Access`). Prefix (unary) minus is now
    the operator `( ~- )`, as in OCaml and F#, hence `op_Tilde_Minus`; the name
    `op_Minus` now denotes binary subtraction. As in OCaml, `-x` remains the
    usual notation for prefix minus (it is sugar for `~-x`) and is still how F*
    prints it; only *defining* a prefix minus changes, from `let ( - ) x = ...`
    to `let ( ~- ) x = ...`. As a consequence `Prims` (and
    other libraries) declare their operators in operator syntax, e.g.
    `val ( + ) : int -> int -> Tot int`, and resolution of an operator no longer
    depends on its arity or on a table of hardwired names. Code that mentions
    mangled names directly must be updated:

    | Old                            | New                     |
    |--------------------------------|-------------------------|
    | `op_Addition`                  | `op_Plus`               |
    | `op_Subtraction`               | `op_Minus`              |
    | `op_Minus` (prefix)            | `op_Tilde_Minus`        |
    | `op_Division`                  | `op_Slash`              |
    | `op_Modulus`                   | `op_Percent`            |
    | `op_Negation`                  | `not`                   |
    | `op_AmpAmp` / `op_BarBar`      | `op_Amp_Amp` / `op_Bar_Bar` |
    | `op_LessThan` / `op_GreaterThan` | `op_Less` / `op_Greater` |
    | `op_LessThanOrEqual` / `op_GreaterThanOrEqual` | `op_Less_Equals` / `op_Greater_Equals` |
    | `op_Equality` / `op_disEquality` | `op_Equals` / `op_Less_Greater` |
    | `op_String_Access` / `op_String_Assignment` | `op_Dot_Lbrack_Rbrack` / `op_Dot_Lbrack_Rbrack_Less_Minus` |
    | `op_Array_Access` / `op_Array_Assignment` | `op_Dot_Lparen_Rparen` / `op_Dot_Lparen_Rparen_Less_Minus` |
    | `op_Brack_Lens_Access` / `op_Brack_Lens_Assignment` | `op_Dot_Lbrack_Bar_Bar_Rbrack` / `op_Dot_Lbrack_Bar_Bar_Rbrack_Less_Minus` |
    | `op_Lens_Access` / `op_Lens_Assignment` | `op_Dot_Lparen_Bar_Bar_Rparen` / `op_Dot_Lparen_Bar_Bar_Rparen_Less_Minus` |

  * The `introduce`/`eliminate` sugar for logical connectives no longer binds
    names for hypotheses, and `eliminate` no longer takes a `returns` clause.
    The eliminated hypotheses are instead available in the proof context (i.e.
    to the SMT solver) of the proof that follows `with`. Concretely:

    | Old                                          | New                              |
    |----------------------------------------------|----------------------------------|
    | `introduce P ==> Q with h. e`                | `introduce P ==> Q with e`       |
    | `eliminate exists x1..xn. P returns Q with h. e` | `eliminate exists x1..xn. P with e` |
    | `eliminate P \/ Q returns R with x. e1 and y. e2` | `eliminate P \/ Q with e1 and e2` |
    | `eliminate P /\ Q returns R with x y. e`     | `eliminate P /\ Q with e`        |

    Uses of the old syntax are reported with an error explaining the change.
    Proofs that used the name of a hypothesis (e.g. `with pf_p. f pf_p`) must
    pass `()` instead (e.g. `with f ()`), which the SMT solver discharges using
    the hypothesis now in context.

    The desugaring changed accordingly: `eliminate exists` now elaborates to a
    `let` binding using `FStar.Classical.Sugar.indefinite_descriptionN`,
    `eliminate _ \/ _` to `if FStar.Classical.Sugar.or_decide p q then e1 else e2`,
    and `eliminate _ /\ _` to `assert (p /\ q); e`.

## Tactics & Reflection

  * Typeclass constraints are now resolved as soon as the arguments that are
    not functional dependencies of the class are known, while checking an
    application, rather than only after all arguments are checked. So in
    `f #p #r {| c p r |} (x:p) (y:r)` with `[@@fundeps [1]]` on `c`, `r` is
    known when `y` is checked, and coercions (e.g. `reveal`) apply to `y`.
    Likewise, a data constructor applied at a known expected type with the
    same head, e.g. `Frac f v` at `frac (seq t)`, has its type parameters
    fixed by the expected type before its arguments are checked (when its
    result type does not depend on them), so `v : erased (seq t)` is revealed.
    `--ext compat:no_eager_tcresolve` restores the old behaviour for both.

    The `FStar.Tactics.Typeclasses.noinst` attribute is removed: instance
    search should be determined by the non-fundep arguments alone. Remove the
    attribute together with the instances that needed it; see
    `Pulse.Class.PtsTo` for an example.

  * The assumed lemmas about the reflection views no longer claim more than
    the compiler guarantees (see #4370). Inspecting a term loses information
    such as ranges, so properties of terms should be stated using
    `FStar.Reflection.TermSpec` instead of `==`.
    - The `pack_inspect_*` lemmas are removed. Use the corresponding
      `inspect_pack_*` lemma, or compare denotations (e.g. `denote_term`).
    - `inspect_pack_inv` requires `packable tv`, which excludes `Tv_Unsupp`,
      `Tv_Uvar`, and `Tv_UInst _ []` (use `Tv_FVar`).
      `NamedView.pack_ctor_matches` has the same precondition.
      `inspect_pack_sigelt` excludes `Sg_Inductive`.
    - `FStar.Reflection.TermEq.univ_eq u1 u2` now implies
      `denote_universe u1 == denote_universe u2`, not `u1 == u2`.
    - In `TermSpec`, `Us_Name` only contains the name, and `Ts_Unsupp`
      contains the unsupported term.
    - `pack_fv` keeps names apart if their components contain dots:
      `["a.b"; "c"]` and `["a"; "b"; "c"]` are different names. Pass one
      component per list element.
    - `inspect_ln` returns `Tv_Unsupp` instead of crashing on `Effect`,
      `range_of` and `set_range_of`.

  * Typeclass resolution is now implemented natively in the typechecker
    (`FStarC.TypeChecker.TcResolve`) instead of as a tactic. It only builds
    the instance; the refinements it relies on are checked afterwards like
    any other implicit. Results are cached by goal, with the functional
    dependencies of the class erased (e.g. `has_pts_to (ref int) _`) and
    modulo universe unification variables, so that searches through
    hierarchies with many diamonds no longer take exponential time (#2612).
    The cache is invalidated when an instance is added or when a variable whose
    type is a class (a local instance) is pushed. Whether a variable is a
    local instance is decided when it is pushed: in `fun x -> ...` where the
    type of `x` is still unknown, `x` is not a local instance; annotate it.
    `FStar.Tactics.Typeclasses.tcresolve` is kept and calls the new primitive
    `tcresolve_native`.

    Typeclass arguments have a new binder qualifier, reflected as `Q_TcArg`
    in `FStar.Stubs.Reflection.V2.Data.aqualv`; they used to be reflected as
    `Q_Meta (`tcresolve)`. Tactics that match on `Q_Meta` to recognize
    typeclass arguments should also handle `Q_TcArg`.

  * PR https://github.com/FStarLang/FStar/pull/4374 adds a new case
    `C_MachineInt of int -> int_signedness -> int_width -> vconst` to the
    reflected constants (`FStar.Stubs.Reflection.V2.Data.vconst`). Machine
    integer constants (e.g. `0uy`, `1l`, `2sz`) used to be inspected as a plain
    `C_Int`, losing their signedness and width; they are now inspected
    faithfully, both in patterns (`Pat_Constant`) and in terms (`Tv_Const`),
    and `pack` rebuilds the machine integer constant from them. In particular,
    this makes Pulse preserve machine integer patterns in `match` statements.

    This is a breaking change for reflection clients that match exhaustively on
    `vconst`; such code should add a `C_MachineInt` case.

  * Real literals are now parsed into an exact mantissa/exponent
    representation as soon as they enter the syntax, instead of being kept as
    raw strings. Two soundness bugs are fixed by this: the payload of
    `C_Real` used to be an unvalidated string that the SMT encoder printed
    verbatim into the query, so a crafted string could inject arbitrary
    SMT-LIB (including `(assert false)`) into it
    (https://github.com/FStarLang/FStar/issues/4481); and the normalizer's
    comparison of real literals was wrong for negative reals, disagreeing with
    the SMT solver and proving `False`
    (https://github.com/FStarLang/FStar/issues/4486).

    The payload of `FStar.Stubs.Reflection.V2.Data.C_Real` is no longer a
    string, but a value of the new type `FStar.RealLiteral.real_literal`,
    which is the very same type the compiler uses for real constants in
    terms. It is a record of a `mantissa` and an `exponent`, denoting
    `mantissa * 10^exponent`, refined to be in canonical form (see
    `FStar.RealLiteral.canonical`), so that two literals are equal exactly
    when they denote the same number. Use `FStar.RealLiteral.mk`,
    `of_int` or `of_string` to build one (all of them canonicalize), and
    `to_string` or `compare` to consume one. For example, `01.0R` and
    `1.000R` are both inspected as `C_Real (mk 1 0)`.

    This is a breaking change for reflection clients using `C_Real`.

  * Integer literals are likewise now parsed into their (mathematical)
    integer value as soon as they enter the syntax, instead of being kept as
    raw strings. The base the literal was written in (decimal, `0x`, `0o` or
    `0b`) is retained separately, as a value of the new type
    `FStar.IntegerLiteral.int_base`, and is used only for pretty-printing and
    extraction.

    Accordingly, `FStar.Stubs.Reflection.V2.Data.vconst` now reads

    ```
    | C_Int        : int -> sealed int_base -> vconst
    | C_MachineInt : int -> sealed int_base -> int_signedness -> int_width -> vconst
    ```

    The base is **sealed**: it is presentational metadata, and exposing it in
    the logical fragment would be unsound, since `0x10` and `16` are the same
    constant as far as the normalizer, the SMT solver and
    `FStar.Reflection.TermEq.term_eq` are concerned. Metaprograms can still
    read it with `FStar.Tactics.unseal`. Use `FStar.Sealed.seal Dec` when
    building a literal.

    Relatedly, the range check on machine integer literals is now performed by
    the typechecker (`tc_constant`) rather than only during desugaring, so
    out-of-range constants built through `pack_const` are rejected as well.

    This is a breaking change for reflection clients using `C_Int` or
    `C_MachineInt`.

    Note that, since only the base is retained, the pretty-printer no longer
    reproduces the exact spelling of a literal: leading zeros are dropped and
    hexadecimal digits are printed in lower case (`0X1F` is printed as `0x1f`).

## Effects

  * A pre- or postcondition can no longer determine an implicit argument. A
    specification is a proof obligation, not part of the identity of a
    computation type, so the verification condition of a term is not allowed to
    influence type inference. Concretely, given

    ```fstar
    val app (#p:(int -> prop)) ($f: (x:int -> Lemma (p x))) : Lemma (forall x. p x)
    ```

    `app (fun x -> lem x)` is now rejected with *"Failed to resolve implicit
    argument"*, because `p` would have to be read off the lambda's proof
    obligation. `p` must instead come from unification against a declared type,
    or be written down:

    | Rejected                     | Accepted                                    |
    |------------------------------|---------------------------------------------|
    | `app (fun x -> lem x)`       | `app lem`                                   |
    |                              | `app #(fun x -> q x) (fun x -> lem x)`      |
    |                              | `let g (x:int) : Lemma (q x) = lem x in app g` |
    |                              | `introduce forall x. q x with lem x`        |

  * Computation types are now invariant in their specification under an
    equality constraint. Relating two computation types that occur as the
    argument of a type application (e.g. `f (unit -> Lemma p)` and
    `f (unit -> Lemma q)`) used to succeed whenever `p ==> q`, which made every
    type constructor covariant in the specifications it mentions and was
    unsound in negative positions. Ordinary subsumption -- which is what
    accepts a merely more precise specification -- is unchanged, and so is the
    meaning of a `$`-marked binder: it demands that the argument's *type* match
    exactly, but its specification is still related by subsumption.

  * The `GHOST ~> DIV` lift has been removed from `FStar.Pervasives`. A ghost
    computation may only be used in a divergent (hence extracted) context when
    its result type is non-informative, in which case it is promoted to `PURE`
    first and reaches `DIV` through `PURE ~> DIV`. Code that relied on the old
    edge, e.g. `let leak (x:int) : Dv int = ghost x`, is now rejected. The same
    check is now also applied to computation subtyping, so it can no longer be
    bypassed by an ascription.

  * Fixes https://github.com/FStarLang/FStar/issues/5160. A top-level `let` in
    an effect marked `[@@top_level_effect]` must now have a provably inhabited
    type, and its definition is no longer visible to proofs, as for other
    effectful top-level `let`s.

  * Fixes https://github.com/FStarLang/FStar/issues/5162. `reify` is now
    rejected for an effect marked `[@@primitive_extraction]` that is not
    `total`.

## Reflection

  * The compiler and the V2 API now share the types `aqualv`, `bqualv`, `cflag`
    and `decreases_order`, defined in the new module `FStar.Syntax.Data`, and
    `int_signedness` and `int_width`, defined in `FStar.IntegerLiteral`, instead
    of declaring each of them twice.

    Metaprograms that open `FStar.Reflection.V2`, `FStar.Tactics.V2` or
    `FStar.Stubs.Reflection.V2.Data` need no change. Code that relies on the
    fully qualified names, for example by comparing the name of a constructor in
    a quoted term, has to be updated: `Q_Explicit` is now
    `FStar.Syntax.Data.Q_Explicit`. `bqualv`, `cflag` and `decreases_order`
    are abbreviations of `bqualv' term`, etc., so their constructors take the
    type of terms as an implicit argument.

  * Argument and binder qualifiers are now separate types in the V2 API.
    `aqualv`, the qualifier of an argument, is just `Q_Implicit | Q_Explicit`.
    Binders use the new `bqualv`: `BQ_Implicit | BQ_Explicit | BQ_Equality |
    BQ_Meta of term | BQ_TcArg`. `aqual_of_bqual : bqualv -> aqualv` gives the
    qualifier to use when applying a function to an argument for a given
    binder. The new types match the compiler's own syntax.

    This also fixes an unsoundness: `pack_ln` turned a `Q_Equality` or
    `Q_Meta` argument into an explicit one, so the assumed axiom
    `inspect_pack_inv` was false for such views and could be used to prove
    `False`. They can no longer be written.

    To update a metaprogram, use the `BQ_` constructors wherever a binder's
    `qual` field is matched or set (`b.qual`, `mk_binder`, `binder_set_qual`),
    and drop the `Q_Meta`, `Q_Equality` and `Q_TcArg` cases when matching on
    arguments. In `FStar.Reflection.TermSpec`, `aqualv_spec` is split in the
    same way, with `BQs_` constructors for binders.

  * `C_Eff` in the V2 computation view now carries the pre- and postcondition
    directly, `C_Eff : universes -> name -> typ -> pre:term -> post:term ->
    decreases:list term -> comp_view`, instead of an unconstrained
    `eff_args : list argv`. The old shape made the assumed axiom
    `inspect_pack_comp_inv` false, since `inspect_comp` always produced exactly
    two explicit arguments while `pack_comp` silently discarded any others.
    Tactics that matched on `C_Eff _ _ res [(pre,_); (post,_)] decrs` should
    now match on `C_Eff _ _ res pre post decrs`.

  * `inspect_pack_comp_inv` (and its re-export `inspect_pack_comp` in
    `FStar.Reflection.Typing`) now has a precondition: the view must not be a
    `C_Eff` naming `FStar.Pervasives.Lemma`. `inspect_comp` always returns a
    `C_Lemma` for that effect, so such a view is not in the image of
    `inspect_comp`; since both functions are primitive normalizer steps, the
    unconditional axiom could be refuted and used to prove `False`. Code that
    instantiates the lemma at a statically known view is unaffected; code that
    instantiates it at an arbitrary view must now rule that case out.

## SMT

  * The kinding axiom for a non-total arrow type (`Typing for non-total
    arrows`) used to be a pattern-less quantifier over the universe
    variables occurring in the types of the arrow's free variables. Z3
    therefore instantiated it over the cross product of every
    `Universe`-sorted term in the context, which could account for the vast
    majority of all quantifier instantiations in a query. The axiom is now a
    single quantifier with a multi-pattern that determines every bound
    variable.

  * Proof hints and unsat cores have been removed. The options
    `--use_hints`, `--use_hint_hashes`, `--record_hints`, `--hint_dir`,
    `--hint_file`, `--hint_info`, `--reuse_hint_for` and
    `--detail_hint_replay` no longer exist, `.hints` files are no longer
    read or written, and F* no longer asks Z3 to produce unsat cores
    (`(set-option :produce-unsat-cores true)` is gone, which also removes a
    significant Z3 performance penalty). Context pruning
    (`--ext context_pruning`) subsumes what hints used to be good for.

    The `vconfig` record in `FStar.VConfig` loses its `detail_hint_replay`
    and `reuse_hint_for` fields; metaprograms that construct a `vconfig`
    literal must drop them.

  * Verification conditions are no longer sent to Z3 as a single labelled
    formula. F* now walks the VC *before* encoding it and replays its
    structure into the solver: a universally quantified variable becomes a
    `declare-fun`, the hypothesis of an implication becomes an `assert`, and
    every leaf goal gets its own `(push) (assert (not goal)) (check-sat)
    (pop)`. All the goals of a definition are still sent in a single round
    trip, and only the goals that actually fail are retried at higher
    fuel/ifuel.

    Consequences:
    - `--split_queries` is gone: splitting a query was a coarse approximation
      of one-assertion-per-goal, which is now the default and unconditional.
      Remove `--split_queries no|on_failure|always` from `#push-options` and
      from command lines. Warning 349 (`Warning_SplitAndRetryQueries`) no
      longer exists.
    - `--detail_errors` is gone: error reporting is already per goal.
    - `--quake` and `--retry` now apply per leaf goal rather than to the whole
      query.
    - Error messages and ranges are more precise, and a definition can now
      report several independent failures at once.
    - A failed query now reports the individual proof obligation that could
      not be discharged, as `Failed to prove: ...`, together with the
      variables, local definitions and hypotheses it was proved under, as
      `In context: ...`. Both are printed in F* syntax, with the original
      binder names.
    - The `VC = ...` detail, which describes the whole definition rather than
      the individual goal, is now printed only under `--query_stats`. The
      `Env = ...` detail is gone: the context of each goal is now reported
      directly.

    Because each goal is discharged in a context that no longer contains its
    sibling goals, a proof that relied on ground terms appearing only in a
    sibling conjunct may need help. The usual fix is to state an intermediate
    `assert` in the vocabulary of the goal it is meant to feed, or to spell a
    proof out with `introduce forall ... with ...` instead of relying on
    `Classical.forall_intro`.

  * Fixes a soundness bug in the SMT encoding of local `let rec`
    expressions. Their uninterpreted symbols now take the expressions' free
    variables as arguments; previously, the encoding ignored the enclosing
    environment and could equate results obtained with different captured
    values, allowing proofs of `False`.

  * Fixes two more soundness bugs in the same encoding (#5132). The symbols
    were named after a hash code of the expression, so two different local
    functions with colliding hash codes were considered equal; they also
    ignored the universe variables of the enclosing definition, so instances
    at different universes were considered equal. Both allowed proofs of
    `False`. Symbols are now keyed on the whole expression and take its free
    universe variables as arguments.

  * Fixes a soundness bug in the SMT encoding of range constants (#5132).
    They were numbered by a counter that started over for every module, so
    ranges from different modules could be considered equal, allowing proofs
    of `False`. Similarly, terms that only differ in the position observed by
    `range_of` are no longer considered equal.

  * Fixes https://github.com/FStarLang/FStar/issues/5144. The definition of an
    `irreducible val` is no longer checked with its own type already assumed.
    A proof that relied on this may need a higher rlimit or more hints.

  * Fixes https://github.com/FStarLang/FStar/issues/5143. A `type t` or
    `type t : k` with no definition is now an error in an implementation; it
    used to be assumed, with warning 239. Write `assume type` instead.
    Interfaces are not affected.

  * PR https://github.com/FStarLang/FStar/pull/5173
    The equation for a lambda is now only used on arguments of its domain, and
    so is the equation between a top-level function used as a value (e.g., `f`
    in `map f l`) and its full applications (`f x`). Full applications of a
    top-level function still unfold unconditionally. A proof can fail if the
    solver does not know the type of an argument. `assert_norm`, `norm_spec` or
    `unfold` on the function usually help; the PR has examples.

## Libraries

  * On OCaml, `bit_eq` in `FStar.Float64` and `FStar.Float32` now holds for
    any two NaNs and `to_string` prints every NaN as `nan`. The sign and
    payload of a NaN result depend on how ocamlopt orders the operands, so
    code that compared NaN bits could see two values F* proves equal as
    different (#5035).
  * `FStar.Pprint.split` now calls its predicate only on ASCII characters and
    cuts only there, so every piece is valid UTF-8. Before, the predicate was
    also called on each byte of a multi-byte character, as if it were a code
    point below 256; a predicate that holds on such a code point no longer
    splits anything (#5036).

# Version 0.9.7.0

## Tactics & Reflection
  * PR https://github.com/FStarLang/FStar/pull/2785 changes the reflection syntax
    for computation types, by removing universe field from the Total and GTotal
    comps. It also moves the decreases clause to the general C_Eff case.

    This is a breaking change for the reflection clients, but the regressions should
    only be syntactic.

  * As a better fix for Bug2635, F* now has a memoizing core typechecker for total
    (including ghost terms that are total) terms. The unification solutions, including
    those computed in the tactics engine, are typechecked using this core typechecker.

    This is a breaking change, since the core typechecker may fail to typecheck those
    solutions, or produce SMT guards that, for example, may need to be handled by the
    tactics.

    There are a couple of ways to maintain backward compatibility.

    There is a new command line option (also settable via `#set-options` in a file)
    `--compat_pre_core <n>` , where n is either 0, 1, or 2. Value 0 is most permissive and
    value 2 is most strict, with the metric being how much of the core typechecker is applied.

    This flag is a global setting that applies "relaxed" treatment to all the unification
    solutions. For controlling this more locally, there is a new tactic primitive
    `with_compat_pre_core` (see https://github.com/FStarLang/FStar/blob/master/ulib/FStar.Tactics.Builtins.fsti),
    that applies the compat pre core setting only to the input tactic invocation.
    See https://github.com/FStarLang/FStar/blob/master/ulib/experimental/Steel.Effect.Common.fsti
    for an example usage.

  * Pat_Dot_Term now only has an `option term` as argument, where a `Some e` indicates that
    the dot pattern has been resolved to `e`.

  * Pat_Cons, the case of constructed patterns, now takes an additional argument representing
    the universe instantiation of the constructor.
  
  * The behavior of `pack` was changed to canonize arrows by flattening them in the internal
    compiler representation (https://github.com/FStarLang/FStar/pull/2609).
    An alternative version of `pack` called `pack_curried` which does not perform canonization,
    thus retrieving the previous behavior was also exposed.

  * Mutually recursive let bindings are now supported in the reflected syntax, using the
    same constructor (`Tv_Let`) as before (https://github.com/FStarLang/FStar/pull/2291.
    Inspection of a let binding now usually looks like this:
    ```
    match inspect_sigelt se with
    | Sg_Let r lbs ->
      let lbv = lookup_lb_view lbs (inspect_fv fv) in
      lbv.lb_def
    ```
    Where `lookup_lb_view` looks for a `name` in a list of let bindings, returning the corresponding let binding view. In turn, packing a let binding usually takes the form:
    ```
     let lbv = {lb_fv=fv;lb_us=us;lb_typ=ty;lb_def=def} in
     let lb = pack_lb lbv in
     let se = pack_sigelt (Sg_Let false [lb]) in
     ...
    ```

  * Bug2635, reported by Benjamin Bonneau, revealed an unsoundness in
    the way the tactic engine was using the unifier. In some cases, it
    would enable terms at a weaker type to be accepted as solutions
    for a goal at a refinement type, without presenting any goals for
    the refinement formula itself. This is now fixed by adding a phase
    at the end of tactic evaluation that checks that any
    as-yet-unchecked solution actually has the type of the goal. If
    this check fails, F* reports Error 217 and suggests to use the new
    primitive tactic
    `gather_or_solve_explicit_guards_for_resolved_goals` which
    collects all those refinement goals and presents them to the user
    tactic for furhter processing.

  * A new version of the tactics and reflection engine was started by
    PR https://github.com/FStarLang/FStar/pull/2960. The new version is
    under the `FStar.Tactics.V2` and `FStar.Reflection.V2` namespaces
    and should be considered *experimental* and subject to change. The
    old version is still supported, available under the corresponding V1
    namespaces. All the old, unqualified modules point to V1, so users
    should not need to make any change to their code to continue using
    V1.

## Typeclass argument syntax

  * The syntax for a typeclass argument (a.k.a. constraint) is now `{| ... |}`
    instead of `[| ... |]`. They are also better supported, and be used in
    `val` declarations and arrows which was not previously the case.

## Module system

  * **Interfaces are no longer syntactically interleaved into their
    implementations.** Previously, when checking `A.fst` in the presence of
    `A.fsti`, F* spliced the *parsed* declarations of the interface into the
    implementation's declaration list and rechecked everything from scratch.
    Now `A.fsti` is a genuine dependency: it is checked (or loaded from
    `A.fsti.checked`) first, and its *already-checked* declarations are kept in
    the typechecking environment as an ordered to-do list. Each declaration of
    `A.fst` discharges the matching entries; interface declarations that have no
    counterpart in the implementation (e.g. a `let` in the interface, or
    auto-generated projectors) are copied verbatim, without being rechecked.
    If any entry is left over at the end of the module, F* reports an error
    listing the declarations of the interface that the implementation does not
    define.

    The to-do list also governs *scope*: a declaration of `A.fsti` only becomes
    visible to `A.fst` once the implementation has reached it. As before, this
    means that `A.fst` cannot use a name that `A.fsti` declares after a `val`
    that `A.fst` has not implemented yet. This ordering discipline is what rules
    out circular proofs, where `A.fst` would discharge a `val` of `A.fsti` using
    a later definition of `A.fsti` that is itself justified by that very `val`.
    Declarations introduced by a language extension (a Pulse `fn`, say) are no
    different from plain `val`s in this respect.

    Consequences for existing code:
    - **`open`, `include` and module abbreviations in a `.fsti` no longer scope
      over the corresponding `.fst`.** Each file must now declare the opens it
      uses. To update existing code, copy the `open`/`include`/`module X = ...`
      declarations of `A.fsti` to the top of `A.fst`.
    - Pragmas such as `#set-options` / `#push-options` in a `.fsti` no longer
      leak into the `.fst`.
    - An implementation is now checked against the interface by *subsumption*:
      the two must have the same number of universe parameters and the
      implementation's type must be a subtype of the declared one. It is no
      longer required to be syntactically identical up to normalization.
    - Interface declarations are elaborated exactly once, so typeclass
      resolution, tactics and splices in a `.fsti` can no longer produce
      different terms in `A.fsti.checked` and in `A.fst.checked`.
    - Errors are now reported in the source order of the `.fst` (interleaving
      used to reorder declarations).
    - An `[@@expect_failure]` block in `A.fst` defines nothing, so it does not
      discharge anything of `A.fsti`. Writing `[@@expect_failure] let f = ...`
      in `A.fst` no longer admits a `val f` of `A.fsti`; the declaration is
      still reported as unimplemented.
    - `A.fsti.checked` is now required in order to check `A.fst`, so a build
      produces (and must ship) checked files for interfaces.
    - The checked-file format version was bumped; all `.checked` files must be
      regenerated.

  * Friend modules (https://github.com/FStarLang/FStar/wiki/Friend-modules)

  * F* no longer overwrites a `.checked` file that is already present and
    valid. In particular, checking `M.fst` when `M` befriends some module used
    by `M.fsti` used to rewrite an already valid `M.fsti.checked` with
    different (though equally valid) contents, which silently invalidated every
    module that had already been checked against it and broke parallel builds.
    Pass `--force` to regenerate a checked file unconditionally.
    Fixes https://github.com/FStarLang/FStar/issues/4399.

  * Relatedly, when checking `M.fst` F* now loads `M.fsti.checked` instead of
    rechecking `M.fsti`, whenever that checked file (and those of its
    dependences) are valid.

  * `--cache_checked_modules` now writes checked files only for the *files*
    given on the command line, rather than for every file of a command-line
    *module*. In particular `fstar.exe M.fst` no longer writes
    `M.fsti.checked` as a side effect; only `fstar.exe M.fsti` does. This
    guarantees that the contents of an interface's checked file never depend on
    its implementation. Builds that need `M.fsti.checked` (any consumer of `M`
    does) must ask for it explicitly, as the `--dep full` generated makefiles
    already do.

## Core typechecker
  * Auto-generated projectors (`__proj__C__item__f`) and discriminators
    (`uu___is_C`) are now *declaration-only*: the typechecker no longer emits a
    `let` with a `match` body for them.  They are instead reduced by a primitive
    iota rule (in both the normalizer and NBE), axiomatized directly by the SMT
    encoder as before, and given real code at extraction time.

    Consequences:
    - `.checked` files get substantially smaller, and projectors can no longer
      accidentally unfold into a large `match` term during unification.
    - Projectors/discriminators reduce exactly when a `match` would, i.e. under
      `iota`.  In particular they are no longer sensitive to `delta_only` /
      `delta_attr` / `delta_namespace`, and `Env.lookup_definition` returns
      `None` for them.
    - Passing a projector or discriminator unapplied where a first-class
      function is expected still works, but code that relied on the projector
      being an ordinary `let` (for instance to unfold it explicitly) may need
      adjustment.
    - `--ext no_prim_proj` was briefly available as an escape hatch, but it is
      now removed: since projectors have no definition to fall back to,
      disabling the primitive iota rule only made projections permanently
      stuck rather than restoring the old behaviour.

  * As a consequence of the above, the machinery that existed to work around
    the cost of generating projectors is gone:
    - `FStar.Tactics.MkProjectors` (the `mk_projs` tactic and the
      `mk_projectors` attribute) is removed.  Types that used it no longer need
      anything: the built-in projectors are now free.
    - The `no_auto_projectors` and `no_auto_projectors_decls` attributes are
      deprecated and ignored.  Remove them; projectors and discriminators are
      always declared.

  * PR https://github.com/FStarLang/FStar/pull/2760 introduces core typechecking for
    implicits introduced for application of indexed effects combinators. This is a
    breaking change, since indexed effects clients are subject to stricter typechecking.

    See the PR description for more details.

  * Cf. #2641, F* now supports only type-based reasoning of reification of indexed
    effects. See https://github.com/FStarLang/FStar/issues/2641 for more discussions
    and associated pull request. This may be a breaking change for clients relying on
    extraction/smt reasoning of indexed effects via reification.

  * F* now supports accessibility predicates based termination proofs. When writing a recursive function

    ```
    let rec x_i : Tot t = ...
    ```

    The decreases metric may be specified as:

    ```
    let rec x_i : Tot t (decreses {:well-founded rel e}) = ...
    ```

    where `rel` is a well-founded relation and `e` is an expression that decreases according to the relation in the recursive calls. See [this PR](https://github.com/FStarLang/FStar/pull/2307) for more details.

  * Since 2686888aab7e8fa7059b61c161ad7a2f867ee1f8, F* no longer
    supports eta equivalence. Dominique Unruh observed that the
    primitive `pointwise` tactic (which treats provable equality as a
    congruence) allows proving functional extensionality, which is
    unsound in conjunction with subtyping in F* (see below for more
    discussion of that). It turns out that a crucial step in that
    unsoundness proof is the use of eta equivalence (See Bug1966a.fst
    for a proof of that, with thanks due there also to Catalin Hritcu,
    who writes about it here
    https://github.com/FStarLang/FStar/wiki/SMT-Equality-and-Extensionality-in-F*).

    To fix this, we removed eta equivalence. One rough intuition for
    why eta reduction is incompatible with subtyping is that it can
    change the type of a function, widening its domain, e.g., for
    `f:int -> int`, reducing `(fun (x:nat) -> f x)` to `f` changes its
    type. Restricting eta reductions to only those that are type
    preserving turns out to not feasible in the presence of
    abstraction and subtyping.

    With the removal of eta, functional extensionality is now a
    theorem in F\* at least for eta-expanded functions, no longer an
    axiom, which is an improvement. The removal of eta equivalence
    introduced regressions in some proofs that were implicitly relying
    on it. See, for example,
    https://github.com/FStarLang/FStar/pull/2294
    and
    https://github.com/project-everest/hacl-star/pull/442

  * PR https://github.com/FStarLang/FStar/pull/2256 and
       https://github.com/FStarLang/FStar/pull/2464 add support for Coq-style
    dependent pattern matching. F* now supports `match e as x returns C with |...`
    syntax for typechecking the branches with `C` appropriately substituted.
    This changes the syntax of the `match` nodes to maintain an optional
    annotation. The data constructor `Tv_Match` in the reflection API changes
    accordingly.

  * Cf. issue https://github.com/FStarLang/FStar/issues/1916,
    F* has a revised treatment for the lexicographic tuples. This is a breaking change
    and may require some additional annotations in the decreases clauses, see for example:
    https://github.com/FStarLang/FStar/pull/2218/commits/0baf2277cd1e2c83ba71c4bc9659f1a84837a33a.
    F* tries to give a warning for such cases that the proof may require type annotations on
    these decreases clause elements.

  * The expected type of the `if_then_else` combinator for layered effects is now
    `a:Type -> bs -> f:repr a is -> g:repr a js -> p:bool -> Type`
    Previously, the `p` parameter used to have type `Type0`. It only needs
    change in the definition of the combinator, no changes are required in
    the client code using the effect. For example, see:
    https://github.com/FStarLang/FStar/commit/731b353aa3bb6c32f4da97170284a1f301b242e1

    The types of the combinators are also subject to stricter typing (no smt and no subtyping).
    See this commit: https://github.com/FStarLang/FStar/commit/a5b2d8818e386b2be1058061a913ffcef4bfb8ea
    for the kind of fixes this change required.

  * Cf. issue https://github.com/FStarLang/FStar/issues/1055,
    F* now enforces that unannotated, effectful functions have a
    trivial precondition (this is already the case for pure functions).

    See some testcases in `examples/bug-reports/Bug1055.fst`.

    The check is performed under a new flag `--trivial_pre_for_unannotated_effectful_fns`,
    which is `true` by-default.

    This is a breaking change, see this commit for how we fixed the F* examples:
    https://github.com/FStarLang/FStar/commit/24bbae4b93a9937695160dff381625adb6565d28

  * Revised typechecking of nested patterns and ascriptions on
    patterns, fixing unsoundnesses (issue #238, for example)

  * NBE: A call-by-value reduction strategy for F* terms is
    implemented using "normalization by evaluation". Specific calls to
    the normalizer (e.g., via `Pervasives.norm`) can request to use
    this reduction strategy by passing the `nbe:norm_step` among the
    reduction steps.

  * Polymonadic binds: See https://github.com/FStarLang/FStar/wiki/Polymonadic-binds

  * Names in the expressions are now annotated with the types at their binding sites
    rather than with the expected types at the use sites. This change resulted in
    a regression in the F* examples:
    https://github.com/FStarLang/FStar/commit/752d457bda9c0a38eef04e71886cc16899d9c13d

    The workaround is an explicit annotation (see comments in the commit above).

  * An unsoundness was discovered and fixed in the treatment of
    lexicographic tuples. In particular, we used to allow relating lex
    tuples of different arity, notably, we had `LexCons _ _ << LexTop`.
    This was intended for the convenience of writing mutual recursive
    functions with decreases clauses using lex tuples of different arities.
    However, this convenience was seldom used and it actually lead to
    an unsoundness: See examples/bug-reports/BugLexTop.fst. This
    variable arity lexicographic tuple ordering is no longer supported.


## Libraries

   * Renamed some of the types in `Prims` in https://github.com/FStarLang/FStar/pull/2461.
       - `c_False` became `empty`
       - `c_True` became `trivial`
       - `c_and` became `pair`
       - `c_or` became `sum`

   * Guido Martinez found that `FStar.WellFounded.axiom1_dep` (and its
     specialization axiom1) is unsound when instantiated across
     different universe levels. The issue and fix is discussed in
     detail here: https://github.com/FStarLang/FStar/issues/2069

     In summary, `FStar.WellFounded.axiom1_dep`,
     `FStar.WellFounded.axiom1`, and `FStar.WellFounded.apply` have
     all been removed. The user-facing universe polymorphic axiom is
     no longer needed---you should just be able to remove calls to it
     in your programs. Instead, we have enhanced F*'s SMT encoding of
     inductive types to include additional, more targeted
     well-foundedness axioms.
     tests/micro-benchmarks/TestWellFoundedRecursion.fst provides
     several small representative examples.

   * Two core axioms were discovered by Aseem Rastogi to be formulated
     in an unsound manner.

     FStar.FunctionalExtensionality has been reformulated to prevent
     equivalence proofs of a function on a given domain to be
     improperly extended to equivalence on a larger domain. The
     library was fixed to ensure that domain type used to prove the
     equivalence was recorded in the axiom. See
     examples/micro-benchmarks/Test.FunctionalExtensionality.fst for
     example uses.

     FStar.PropositionalExtensionality was found to be incompatible
     with the representation of `prop` as the type of all
     sub-singletons. `prop` has been reformulated as the type of all
     sub-types of `unit`.

     See issue #1542 for more discussion.

   * The ulib directory has been restructured with old modules in
     legacy (consider them deprecated), an experimental directory as a
     staging ground, and a .cache directory in which .checked and
     .hints files are maintained.

   * FStar.UInt[N].mul_div has been removed. This operation was not
     supported uniformly, with only an implementation for UInt64
     provided (using UInt128).

## Syntax
   * PR #2812 allows defining variants whose constructors carry
     records, for example:
     ```fstar
     type foo = | A
                | B { x: int; y: int }
     ```

     See `examples/misc/VariantsWithRecords.fst` for more examples.

   * PR #2727 allows for custom unicode operators. As long as a
     character belongs to the ["Math Symbol" unicode
     category](https://www.compart.com/unicode/category/sm), it is
     seen as a right-associative binary operator. Example:
	 ```fstar
	 let ( ∈ ) = List.Tot.memP
	 let _ = assert_norm (3 ∈ [1;2;3;4])
	 ```
	 
	 See `tests/micro-benchmarks/UnicodeOperators.fst` for more
     examples.
    
   * PR #2745 adds support for `if` operators: the syntax `if* a then
     ...` (with `*` an operator) is now accepted and desugared as
     `let* [c] = a in if [c] then ...`.

   * PR #2671 allows operators as field names in record expressions
     and record type declaration. Example:

	 ```fstar
	 type foo = { ( ^ ): int  }
	 let _: foo = { ( ^ ) = 3 }
	 ```

	 See `tests/micro-benchmarks/RecordFieldOperator.fst` for details.

   * PR #2670 makes F*'s parser accept unparenthesised record
     expressions on function application. `f {x = 1}` is now legal
     F\*, while before one was forced to write `f ({x = 1})`.

	   Note that in the context of a (possible) refinement, this is not
     allowed since it is a parser conflict.

   * PR #2669 allows name quotes in patterns, i.e. ``%`foo`` is a
     valid pattern and is desugared to the constant string
     pattern `"X.Y.Z.foo"`, with `X.Y.Z` being `foo`'s module.

   * PR #2686 forbids the sequence `//` in operators. For instance,
     `+//` used to be a legal operator, it is not the case anymore,
     since it is ambiguous with the comment syntax.

   * PR #2644 introduces monadic let operators in the surface
     syntax. One can now write:

	 ```
	 let (let?) (x: option 'a) (f: 'a -> option 'b): option 'b
       = match x with
       | Some x -> f x
       | None   -> None

     let foo (x: option (int * option int)) =
	    let? (a, b) = x in
		match? b with
		...
	 ```

     Where `?` is any operator sequence; there is also support for
     `and?`, `;?`, etc. See [example module
     `MonadicLetBindings`](./examples/misc/MonadicLetBindings.fst) for
     more details.

   * PR #2603 introduces universes in the reflection syntax.
     It is a potentially breaking change for reflection clients.
     See the PR for more description.


   * `as` is a keyword now. One use of it is to (optionally) name the
     scrutinee in dependent pattern matching, e.g.:

     ```
     match e as x in t with
     | ...
     ```

     This is a breaking change, code that uses `as` as a variable name
     will require changes (cf. https://github.com/FStarLang/FStar/pull/2464)

   * Type-based disambiguation for projectors and record
     constructors. You can now write:

     ```
     type t = { f : bool }
     type s = { f : bool }
     let test1 (x:t) (y:s) = x.f && y.f
     let test2 (x:t) : s = { f = x.f }
     ```

     Where types are used to disambiguate the field names of `t` and
     `s`. See tests/micro-benchmarks/RecordFieldDisambiguation.fst for
     more examples.

   * `eliminate` and `introduce` are now keywords. They are used to
     implement sugar for manipulating classical logic connectives, as
     documented here:
     https://github.com/FStarLang/FStar/wiki/Sugar-for-manipulating-connectives-in-classical-logic

   * Record opening syntax: Inspired in part by Agda's records as
     modules, you can now write

     ```
     type ty = {x:int; y:bool}

     let f (r:ty) : int =
       let open r <: ty in
       if y then x else -x
     ```

     See tests/micro-benchmarks/RecordOpen.fst for more examples.

   * Support for binder attributes in the reflection APIs `pack_binder`
     and `inspect_binder`. This is a breaking change, see
     https://github.com/project-everest/hacl-star/commit/7a3199c745b69966e54a313e648a275d21686087
     commit for how to fix the breaking code.

   * `abstract` qualifier and the related option `--use_extracted_interfaces`
     are no longer supported. Use interfaces instead.

   * We now overload `&` to construct both dependent and non-dependent
     tuple types. `t1 & t2` is equivalent to `tuple2 t1 t2` whereas
     `x:t1 & t2` is `dtuple2 t1 (fun x -> t2)`. See
     examples/micro-benchmarks/TupleSyntax.fst. The main value
     proposition here is that in contrast to `*`, which clashes with
     the multiplication on integers, the `&` symbol can be used for
     tuples while reserving `*` for multiplication.

   * Attributes are now specified using the notation `[@@ a1; ... ; an]` i.e.,
     a semicolon separated list of terms. The old syntax will soon
     be deprecated.

   * Attributes on binders are now using a different syntax `[@@@ a1; ... ; an]` i.e.,
     @@@ instead of @@. This is a breaking change that enables
     using attributes on explicit binders, record fields and more. See
     https://github.com/FStarLang/FStar/pull/2192 for more details.

## Extraction

   * [PR #2489] Due to the renaming of KReMLin into KaRaMeL,
     `--codegen Kremlin` has been turned into `--codegen krml`, and
     the `(noextract_to "Kremlin")` attribute has been turned into
     `(noextract_to "krml")`. This is a breaking change.

   * Cross-module inlining: Declarations in interfaces marked with the
     `inline_for_extraction` qualifier have their definitions inlined
     in client code. Currently guarded by the --cmi flag, this will
     soon be the default behavior. Also see:
     https://github.com/FStarLang/FStar/wiki/Cross-module-Inlining
     and https://github.com/FStarLang/FStar/tree/master/examples/extraction/cmi.

   * `--use_nbe_for_extraction`: A new option that enables the use of
     the call-by-value normalization-by-evaluation reduction strategy
     for normalizing code prior to extraction.

## SMT Encoding

   * A soundness bug was fixed in the encoding of recursive functions
     to SMT. The flaw resulted from omitting typing guards in the
     axioms corresponding to the equational behavior of pure and ghost
     recursive functions. The fix makes reasoning about recursive
     functions with SMT slightly more demanding: if the typing of an
     application of a recursive functions requires some non-trivial
     proof, the SMT solver may require some assistance with that proof
     before it can unfold the definition of the recursive
     function. For an example of the kind of additional proof that may
     be needed, see these commits:
     https://github.com/FStarLang/FStar/commit/936ce47f2479af52f3c3001bd87bed810dbf6e1f
     and https://github.com/project-everest/hacl-star/commit/2220ab81bbae735495a42ced6485665d9facdb0b.
     We need to call lemmas
     to prove that the recursive function that appears in the
     inductive hypothesis is well-typed
     (e.g. calling `wp_monotone` lemma for well-typedness of `wp_compute` in the second commit) .
     In some cases, it may also be possible to use the normalizer to
     do the unfolding:
     https://github.com/project-everest/hacl-star/commit/6e9175e607e591faa5b6a0d6052fc4a336f7bf41#diff-127ee9d47350eff0fa0d79847257d493R290.
     Another kind of change required hoisting some type declarations:
     https://github.com/FStarLang/FStar/commit/819ad64065f1e70aec3665f5df6b58a7d43cdce1
     to get around imprecision in the SMT encoding. This can be handled in F*
     with an additional SMT axiom on type constructors like `list`, but
     we only found a couple of instances of this. So, for now, we are going with the
     hoisting workaround.

   * The encoding of nullary constants changed. See the documentation
     in https://github.com/FStarLang/FStar/pull/1645

   * An optimization of the SMT encoding removes, by default,
     expensive axioms about validity from the prelude.

     The axiom in question is the following:

     ```
       (assert (forall ((t Term))
                       (! (iff (exists ((e Term)) (HasType e t))
                               (Valid t))
                        :pattern ((Valid t)))))
     ```

     The axiom is justified by our model of squash types and
     effectively capture the monadic structure of squash: the forward
     implication is related to `return_squash` and the backwards
     direction to `bind_squash`.

     However, this axiom is now excluded by default, for two reasons:

     1. The axiom is very expensive for the SMT solver, showing up a
        lot on most SMT profiles. Every occurrence of `Valid t`
        introduces a quantifier in scope (and a skolemized occurrence
        of `HasType e t`).

     2. Most code doesn't actually need these axioms.

     Instead, we now provide two flags to add versions of this axiom
     on demand.

     The option `--smtencoding.valid_intro true` adds the following
     axiom to the prelude:

      ```
        (assert (forall ((e Term) (t Term))
                      (! (implies (HasType e t)
                                  (Valid t))
                       :pattern ((HasType e t)
                                 (Valid t))
                       :qid __prelude_valid_intro)))
      ```

     The option `--smtencoding.valid_elim true` adds the following
     axiom to the prelude:

     ```
       (assert (forall ((t Term))
                      (! (implies (Valid t)
                                  (exists ((e Term)) (HasType e t)))
                       :pattern ((Valid t))
                       :qid __prelude_valid_elim)))
     ```

     Currently, in the F* tree, these axioms are enabled in our
     makefiles (see ulib/gmake/fstar.mk), since a few core libraries
     (FStar.Squash, e.g.) rely on it. But we are working on more
     tightly scoping the use of these axioms in the F* tree.

     Meanwhile, other projects using F* in project-everest no longer
     use these axioms by default.

## Calculational proofs

   * F\* now supports proofs in calculational style, i.e. where an
     equality between two expressions is expressed via a sequence of
     equalities each of which is proven individually. In fact, these
     proofs can be done for any relation, provided that steps compose
     properly (e.g., `a < b == c` implies `a < c`, but `a <= b == c`
     does not imply `a < c`). For some examples, see `examples/calc/`.

## Miscellaneous

   * [Issue #2444](https://github.com/FStarLang/FStar/issues/2444) The
     definition of the type `ident` exposed `FStar.Reflection.Types`
     is now `string * range` instead of `range * string`.

   * Development builds of F\* no longer report the date of the build
     in `fstar --version`. This is to prevent needlessly rebuilding
     F\* even when the code does not change.

## Dependence analysis and build

   * --already_cached provides a way to assert that some modules, and
     only those modules, have already been verified, i.e, valid
     .checked files exist for them. In case a module that is marked
     `--already_cached` does not have a valid .checked file, Error 317
     is raised. Otherwise, if we find a checked file for a module that
     is not already_cached in a location that is not the same as its
     expected output location, we raise Warning 321.

## Command line options
   * F* no longer supports the vcgen.optimize_bind_as_seq command line
			  option for tweaking the verification condition generation.
					The option was not on by-default, and hence was not maintained well.
					Further, as issue #2868 observed, it relied on a strange SMT axiom.

   * [Issue #2385](https://github.com/FStarLang/FStar/issues/2385).
     The behavior of the --extract option was changed so that it no
     longer treats the OCaml and Karamel targets
     differently. Previously, when used with --dep full, F* would
     disregard the --extract setting when emitting the
     `ALL_KRML_FILES` variable.

   * [PR #1711](https://github.com/FStarLang/FStar/pull/1711): Where
     options take lists of namespaces as arguments
     (`--already_cached`, `--extract`, `--using_facts_from`, etc.),
     those lists of namespaces can be given under the form `+A -B +C`
     (space-separated) or `+A,-B,+C` (comma-separated).

   * [PR #1985](https://github.com/FStarLang/FStar/pull/1985): The
     `--profile` flag changed to take instead a set of modules on
     which to enable profiling. The output of F* on its finished
     message changed to not print the time it took to verify a module.

   * [PR #2776](https://github.com/FStarLang/FStar/pull/2776): The
     `--split_queries` option now takes an argument, one of `no`,
     `on_failure` and `always`. The default is `on_failure`, with
     the same behavior as previously (split a query and retry when
     the SMT solver does not return a helpful error). Using
     `--split_queries always` mimics the old `--split_queries`,
     splitting all queries eagerly. Using `--split_queries no` disables
     splitting altogether.

## Editors

   * Support for vscode via LSP (https://github.com/FStarLang/FStar/wiki/Using-F*-with-vscode)

# Version 0.9.6.0

## Command line options

   `--use_two_phase_tc` is no longer a command line option.

   F* reads .checked files by default unless the `--cache_off` option is provided.
   To write .checked files, provide `--cache_checked_modules`

   `--use_two_phase_tc true` is now the default. This improves type
   inference for implicit arguments and reduces our trust in type
   inference, since the result of type inference is type-checked
   again.

   `--use_extracted_interfaces` now takes a boolean string as an
   option, i.e., `--use_extracted_interfaces true` or
   `--use_extracted_interfaces false`. The latter is the default. The
   next release of F* aims to turn this on always with no option to
   turn it off. This feature is more demanding in enforcing
   abstraction at module boundaries; without out it, some abstractions
   leak. See
   https://github.com/FStarLang/FStar/wiki/Revised-checking-of-a-module's-interface
   for more information.

   `--keep_query_captions true|false` (default `true`) when set to `true`,
   and when `--log_queries` is enabled, causes .smt2 files to be logged with
   comments; otherwise comments are not printed. Note, the comments
   can be quite verbose.

   `--already_cached "(* | [+|-]namespace)*"`, insists that .checked files be
   present or absent for modules that match the namespace pattern provided.

   `--smtencoding.valid_intro` and `--smtencoding.valid_elim`: See PR
   #1710 and the discussion above in the SMT encoding section.

## Type inference

   We had a significant overhaul of the type inference algorithm and
   representation of unification variables. The new algorithm performs
   significantly better, particularly on memory consumption.

   But, some of the heuristics changed slightly so you may have to add
   annotations to programs that previously required none.

   For the changes we had to make to existing code, see the commits
   below:

```
commit d4c0161c22ab9ac6d72900acd7ed905d43cb92b7
Author: Nikhil Swamy <nikswamy@users.noreply.github.com>
Date:   Tue May 8 15:27:19 2018 -0700

    ***SOURCE CODE CHANGE*** in support of new inference; need an annotation in Synthesis.fst


commit 362fa403c45def14fb2e2809e04405c39e88dfcb
Author: Nikhil Swamy <nikswamy@users.noreply.github.com>
Date:   Tue May 1 15:55:08 2018 -0700

    ***SOURCE CODE CHANGE*** for inference; the inferred type is more precise than previously, which leads to failure later; annotated with a weaker type

commit ec17efe04709e4a6434c05e5b6f1bf11b033353e
Author: Nikhil Swamy <nikswamy@users.noreply.github.com>
Date:   Mon Apr 30 22:11:54 2018 -0700

    ***SOURCE CODE CHANGE** for new inference; a repacking coercion needs an annotation

commit f60cbf38fa73d5603606cff42a88c53ca17fbd37
Author: Nikhil Swamy <nikswamy@users.noreply.github.com>
Date:   Mon Apr 30 22:11:17 2018 -0700

    ***SOURCE CODE CHANGE*** for new inference; arguably an improvement

commit c97d42cae876772a18d20f54bba2a7d5fceecd69
Author: Nikhil Swamy <nikswamy@users.noreply.github.com>
Date:   Mon Apr 30 20:59:50 2018 -0700

    **SOURCE CODE CHANGE** for new type inference; arguably an improvement

commit 936a5ff7a8404c5ddbdc87d0dbb3a86af234e71b
Author: Nikhil Swamy <nikswamy@users.noreply.github.com>
Date:   Mon Apr 30 16:57:21 2018 -0700

    ***SOURCE CODE CHANGE*** for type inference; could be reverted once prop lands
```


# Version 0.9.6.0~alpha1

## Syntax

* The syntax of type annotations on binders has changed to eliminate a
  parsing ambiguity. The annotation on a binder cannot itself contain
  top-level binders. For example, all of the following previously
  accepted forms are now forbidden:

  ```
    let g0 (f:x:a -> b) = ()
    let g1 (f:x:int{x > 0}) = ()
    let g2 (a b : x:int{x> 0}) = ()
    let g3 (f:a -> x:b -> c) = ()
   ```

  Instead, you must write:


  ```
    let g0 (f: (x:a -> b)) = ()
    let g1 (f: (x:int{x > 0})) = ()
    let g2 (a b : (x:int{x> 0})) = ()
    let g3 (f : (a -> x:b -> c)) = ()
   ```

  In the second case, this version is also supported and is preferred:

  ```
    let g1 (f:int{f > 0}) = ()
  ```

  See the following diffs for some of the changes that were made to
  existing code:

  https://github.com/FStarLang/FStar/commit/6bcaedef6d91726540e8969c5f7a6a08ee21b73c
  https://github.com/FStarLang/FStar/commit/03a7a1be23a904807fa4c92ee006ab9c738375dc
  https://github.com/FStarLang/FStar/commit/442cf7e4a99acb53fc653ebeaa91306c12c69969

## Basic type-checking and inference

* A revision to implicit generalization of types
    (Since [commit FStar@e15c2fa4eb4cd7a10dd74fc5532b6cac8e23b4f1])

  F* has for a while supported implicit generalization of types in
  support of ML-style, let-polymorphism. E.g., `let id x = x` would
  have the implicitly generalized type `#a:Type -> a -> Tot a`.

  However, F* would incorrectly also allow implicitly generalizing
  over variables of types other than `Type`. For example, this program
  would type-check, at a rather counter-intuitive type.

  ```
  type empty (x:False) =
  let rec t (#x:False) (n:nat) : empty x = t #x n
  let f () = t 0
  ```

  where, `f` would be given the type `#x:False -> unit -> empty x`.

  Worse, sometimes F* would generalize over types with free variables,
  leading to crashes as in bug #1091.

  We now restrict implicit generalization to variables whose type is a
  closed refinement of `Type`, e.g.,
    `let id x = x` has the same type as before;
    `let eq = op_Equals` has the type `#a:eqtype -> a -> a -> bool`;
     etc.

  This restriction is a breaking change. For a sampling of the changes
  needed to accommodate it see:

       [commit mitls/hacl-star@c93dd40b89263056c6dec8c606eebd885ba2984e]
       [commit FStar@8529b03e30e8dd77cd181256f0ec3473f8cd68bf]

* More predictable and uniform inlining behavior when computing wps

  When computing wp of `let x = e1 in e2`, F* computes the wp of `e1`,
  say `wp1`, and that of `e2`, say `wp2` (where `x` is free in
  `wp2`), and binds the twp wps to get the final wp.

  Earlier the typechecker would perform inlining of `e1` in `wp2` in
  certain cases (i.e. `wp2[e/x]`), e.g. when both `e1` and `e2` are
  `Tot`, or both `e1` and `e2` are `GTot`, etc. If none of these
  optimizations applied, the typechecker would simply use the
  effect-specific `bind` to compute the final wp. This behavior was
  quite brittle. See PR 1350 for an example.

  Now the typechecker follows a more uniform, and predictable inlining
  strategy. Term `e1` is inlined into `wp2` if all the following
  conditions hold:

  1. `e1` is a `Pure` or `Ghost` term
  2. The return type of `e1` is not `unit`
  3. The head symbol of `e1` is not marked `irreducible` and it is not an `assume val`
  4. `e1` is not a `let rec`

  This is a breaking change. Consider the following example (adapted
  from `ulib/FStar.Algebra.Monoid.fst`):

  ```
  let t (m:Type) (u:m) (op:m -> m -> m) =
    forall (x:m). x `op` u == x

  let foo :unit =
    let u : prop = True in
    let conj (p q : prop) : prop = p /\ q in
    assume (forall (p:prop). p `conj` u == p);  //extensionality of props
    assert (t prop u conj) ;
    ()
  ```

  Previously, the inlining of `u` and `conj` didn't kick in, and so,
  when the query goes to Z3, the `assume` remains in the precondition
  of the query, and Z3 is able to then prove `p /\ True == p`.

  With the new inlining behavior, `u` and `mult` get inlined, and the
  assumption then becomes `p /\ True == p`. Before giving it to Z3,
  the normalizer simplifies `p /\ True` to `squash p` (roughly, see PR
  380), and then Z3 is no longer able to prove the query.

  To get around this inlining behavior, `prims` now provides a
  `singleton` function. Wrapping `u` in `singleton` like:

  ```
    ...
    let u : prop = singleton True in
    ...
  ```

  prevents inlining of `u`, leaving the assumption as is for Z3.

  See [commit
  FStar@02707cd0](https://github.com/FStarLang/FStar/commit/02707cd037f1d297452bb150c7a7e84dc11d5ee7)
  for an example.

  Only `ulib/FStar.Algebra.Monoid.fst` needed to be tweaked like this.

## IDE

* F* now prints `progress` messages while loading dependencies in `--ide` mode
  (https://github.com/FStarLang/FStar/commit/084638c12ae83ecfa975abd6bbc990f6a784a873)

* Sending an interrupt (C-c / SIGINT) to F* in `--ide` mode does not kill the
  process any more.  Instead, it interrupts the currently running query or
  computation.  Not all queries support this (at the moment only `compute` and
  `push` do); others simply ignore interrupts
  (https://github.com/FStarLang/FStar/commit/417750b70ae0d0796a480627149dc0a09f9437d2).
  This feature is experimental.

* The `segment` query can now be used to split a document into a list of
  top-level forms.

* Some `proof-state` messages now contain location information.

## Standard library

* Related to the change in implicit generalization of types, is the
  change to the standard libraries for state.

  This program is no longer accepted by F*:

  ```
  module Test
  open FStar.ST
  let f x = !x
  ```

  It fails with:

  ```
  test.fst(4,0-4,12):
        (Error) Failed to resolve implicit argument of type
        'FStar.Preorder.preorder (*?u538*) _'
         in the type of f
         (x:FStar.ST.mref (*?u538*) _ (*?u542*) _ -> FStar.ST.STATE (*?u538*) _)
  ```

  This is because `FStar.ST` is now designed to work with monotonic
  references which are indexed by preorders.

  If you do not intend to use preorders, open `FStar.Ref` instead. The
  program below is accepted.

  ```
  module Test
  open FStar.Ref
  let f x = !x
  ```

* FStar.Char.char: In support of unicode, FStar.Char.char is now an
  abstract alias for a 21 bit integer represented within a
  FStar.UInt32.t.

* contrib/Platform/fst/*: These modules are deprecated. Their
  functionality is now moved to FStar.Bytes, FStar.Error, FStar.Tcp,
  FStar.Udp, and FStar.Date.

* Implentation of the HyperStack memory model and monotonic libraries
  (refs, sequences, and maps)


  1. `Monotonic.RRef` is gone. Following is the mapping of the
     functions that have been removed (`MR` is `Monotonic.RRef`, `HS`
     is `FStar.HyperStack`, `HST` is `FStar.HyperStack.ST`):

     1.  `MR.reln a` --> `Preorder.preorder a`
     2.  `MR.monotonic a b` --> `Preorder.preorder_rel a b`
     3.  `MR.m_rref r a b` --> `HST.m_rref r a b`
     4.  `MR.as_hsref` --> this coercion is not needed anymore
     5.  `MR.m_contains r m` --> `HS.contains m r`
     6.  `MR.m_fresh r m0 m1` --> `HS.fresh_ref r m0 m1`
     7.  `MR.m_sel m r` --> `HS.sel m r`
     8.  `MR.m_alloc r init` --> `HST.ralloc r init`
     9.  `MR.m_read r` --> `!r` (where `!` is defined in `HST`)
     10. `MR.m_write r x` --> `r := x` (where `:=` is defined in `HST`)
     11. `MR.witnessed p` --> `HST.witnessed p`
     12. `MR.m_recall r` --> `HST.recall r`
     13. `MR.rid` --> `HST.erid`
     14. `MR.witness` --> `HST.mr_witness`
     15. `MR.testify` --> `HST.testify`
     16. `MR.testify_forall` --> `HST.testify_forall`
     17. `MR.ex_rid` --> `HST.ex_rid`
     18. `MR.ex_rid_of_rid` --> `HST.witness_region`

     See the following commits for examples:

     https://github.com/mitls/mitls-fstar/commit/be1b8899a344e885bd3a83a26b099ffb4184fd06
     https://github.com/mitls/mitls-fstar/commit/73299b71075aca921aad6fbf78faeafe893731db
     https://github.com/mitls/hacl-star/commit/1fb9727e8193e798fe7a6091ad8b16887a72b98d
     https://github.com/mitls/hacl-star/commit/c692487d970730206d1f3120933b85d46b87f0a3


  2. `HyperStack` references (`reference, mref, stackref, ...` etc.)
     are now defined in `FStar.HyperStack.ST`. So, the clients must
     `open` `FStar.HyperStack.ST` after `FStar.HyperStack` so that the
     correct ref types are in the context. If the clients also open
     `FStar.Monotonic.RRef`, then it can be opened after
     `FStar.HyperStack.ST`, since it defines its own ref type.

  3. When allocating a new region or a reference, the caller has to
     now satisfy a precondition `witnessed (region_contains_pred r)`,
     where `r` is the parent region. If `r` is an eternal region, this
     predicate can be obtained using the
     `HyperStack.ST.witness_region` function (by showing that the
     region is contained in the memory). See for example:

     https://github.com/FStarLang/FStar/commit/29c542301e2589d76869b4663b9b21884ea9fcfa#diff-eaa8cd4efc632ac485423c4eae117fedR208

     Further, in some cases ref allocation may need some annotation
     about the default, trivial preorder (see the change regarding
     implicit generalization of types above). For example:

     https://github.com/FStarLang/FStar/commit/f531ce82a19aa7073856cea8dd14fa424bbdd5dd#diff-86e8502a719a3b2f58786f2bdabc4e75R491

  4. `FStar.Monotonic.HyperStack.is_eternal_region` is
     deprecated. Client should instead use
     `FStar.HyperStack.ST.is_eternal_region`. To migrate the code, the
     script `renamings.sh` in `FStar/.scripts` can be used as:
     `renamings.sh replace "HS\.is_eternal_region" "is_eternal_region"`.
     Most of the stateful code already includes `FStar.HyperStack.ST`,
     so the above should just work. This change simplifies the point 3
     above, in that there is no extra proof obligation when creating
     regions now.

  5. `FStar.HyperStack.mem` is now `abstract`. The client changes include
     the following mappings (where `h` has type `mem`):

     1. `h.tip` --> `HS.get_tip h`
     2. `h.h` --> `HS.get_hmap h`

     The script `FStar/.scripts/renamings.sh` has a new option
     `rename_hs_mem_projectors` that tries to do this renaming
     in all the `fst` and `fsti` files. If you use this script,
     make sure the gloss over the renamings (using `git diff`) to
     see that the changes are fine.

     The change is only syntactic in the clients, there shouldn't
     be any other proof changes.

* Consolidation of HyperHeap and HyperStack memory models, and
  corresponding APIs for `contains`, `modifies`, etc.

  Client should now only work with `FStar.HyperStack`, in fact `open
  FStar.HyperHeap` will now give an error. Following is a (partial)
  mapping from `HH` (`HyperHeap`) API \to `HS` (`HyperStack`) API:

  1. `HH.contains_ref` --> `HS.contains`
  2. `HH.fresh_rref` --> `HS.fresh_ref`
  3. `HH.fresh_region` --> `HS.fresh_region`
  4. `HH.modifies` --> `HS.modifies_transitively`
  5. `HH.modifies_just` --> `HS.modifies`
  6. `HH.modifies_one` --> `HS.modifies_one`
  7. ...

  For a complete list of the mapping implemented as a crude script to
  rewrite source files, see:
  https://github.com/mitls/mitls-fstar/blob/quic2c/src/tls/renamings.sh

  `HyperHeap` now only provides the map structure of the memory, and
  is `include`d in `HyperStack`, meaning client now get `HS.rid`,
  `HS.root`, etc. directly.

  There is no `HyperHeap.mref` anymore. `HyperStack` refs are
  implemented directly over `Heap.mref`, which means,
  `HS.mk_mreference` now takes as argument `Heap.mref`, and there is
  no `HS.mrref_of` function anymore.

  The `HyperStack` API has also been consolidated. Different versions
  of API (`weak_contains`, `stronger_fresh_region`, etc.) are not
  there anymore.

  There is one subtle change. The `HS.modifies` functions earlier also
  established `m0.tip == m1.tip`, where `m0` and `m1` are two `HS`
  memories. This clause is no longer there, it seemed a bit misplaced
  in the `modifies` clauses. It also meant that if the clients wanted
  to talk only about modified refs, regions, etc. without getting into
  tip, they had to use `HH` functions (e.g. in `Pointer`). With this
  clause no longer there, at some places, `m0.tip == m1.tip` had to be
  added separately in postconditions, e.g. see the commit in HACL*
  below. But note that this should be quite easy to prove, since the
  `ST` effect provides this directly.

  https://github.com/mitls/hacl-star/commit/f83c49860afc94f16a01994dff5f77760ccd2169#diff-17012d38a1adb8c50367e0adb69c471fR55

## Extraction

* Pure terms are extracted while preserving their local `let`-structure.
This avoids code blow-up problems observed in both HACL and miTLS.
To recover the old behavior, at the cost of larger code size,
use the option `--normalize_pure_terms_for_extraction`.
Changed since 45a120988381de410d2c1c5c99bcac17f00bd36e

* Since 393835080377fff79baeb0db5405157e8b7d4da2, erasure for
  extraction is substantially revised. We now make use of a notion of
  "must_erase" types, defined as follows:

   ```
   must_erase ::= unit
               | Type
               | FStar.Ghost.erased t
               | x:must_erase{t'}            //any refinement of a must_erase type
               | t1..tn -> PURE must_erase _ //any pure function returning a must_erase type
               | t1..tn -> GHOST t' _        //any ghost function
   ```

  Any must_erase type is extracted to `unit`.
  Any must_erase computation is extracted as `()`.
  A top-level must_erase computation is not extracted at all.

## Command line options

* --verify_all, --verify_module, --extract_all, --explicit_deps are
    gone. The behavior of `--dep make` has changed. See the section on
    dependence analysis below.

## Dependence analysis; which files are verified and extracted

* When a file `f` (either an implementation or an interface file)
  refers to a symbol from a module `A`, then `f` depends only on the
  interface of `A` if one exists on the search path. If no interface
  exists for `A` then `f` depends on the implementation of `A`.

* Additionally, an implementation file always depends on its
  interface, if one exists. An interface does not depend on its
  implementation.

* The `--dep full` option:

  Invoking `fstar --dep full f1 ... fn`

     - emits the entire dependence graph D of `f1 ... fn`

     - additionally, for every interface file `a.fsti` in D whose
       implementation `a.fst` is not in D, we also emit the
       dependence graph of `a.fst`.

  This means, for instance, that you can run `fstar --dep full` on all
  the root files of your project and get dependences (in make format)
  for all the files you need to verify in order to be sure that your
  project is fully verified.

* When you invoke `fstar f1 ... fn`, the only files that are verified
  are those that are mentioned on the command line. The dependences of
  those files are computed automatically and are lax-checked.

* Given an invocation of `fstar --codegen OCaml f1 ... fn`, all (and
  only) implementation files in the dependence graph of `f1 ... fn`
  will be extracted.

* The `--expose_interfaces` option:

  In rare cases, we want to verify module `B` against a particular,
  concrete implementation of module `A`, disregarding the abstraction
  imposed by an interface of `A`.

  In such a situation, you can run:

     `fstar --expose_interfaces A.fsti A.fst B.fst`

  Note, this explicitly breaks the abstraction of the interface
  `A.fsti`. So use this only if you really know what you're doing.

* We aim to encourage a style in which typical invocations of `fstar`
  take only a single file on the command line. Only that file will be
  verified.

* Only that file will be verified and extracted (if --codegen is
  specified).

* The --cache_checked_modules flag enables incremental, separate
  compilation of F* projects. See examples/sample_project for how this
  is used.

Expected changes in the near future:

* We will make --cache_checked_modules the default so that the cost of
  reloading dependences for each invocation of fstar is mininimized.

* The --extract_namespace and --extract_module flags will be removed.

## Error reporting

* Every error or warning is now assigned a unique number. Error
  reports now look like this:

```
.\test.fst(2,22-2,23): (Error 19) Subtyping check failed; expected type Prims.nat; got type Prims.int (see also D:\workspace\everest\FStar\ulib\prims.fst(316,17-316,23))
```

  Notice the `19`: that's the unique error number.

  Warnings can be silenced or turned into errors using the new
  `--warn_error` option.

## Tactics

* Let bindings are now part of the reflected syntax (Tv_Let), and can be
  inspected/created in the usual manner.

* New primitive: `launch_process` which runs an external command
  and returns its output. For security reasons, this only works if
  `--unsafe_tactic_exec` is provided (which can only be set externally).

* New primitive: `norm_term` to call the normalizer on a quoted term.

* [commit
  FStar@06948088](https://github.com/FStarLang/FStar/commit/0694808861d2428b2a552e3291c643b2d13b2fcc)
  The tactics normalization interface is now on par with the normalization
  available to the type checker. This included some backwards-incompatible
  changes to how reduction steps are referenced in tactics. See [the changes to
  Normalization.fst](https://github.com/FStarLang/FStar/commit/0694808861d2428b2a552e3291c643b2d13b2fcc#diff-a06134671d813bd28252d8520210edb5)
  for some examples. The biggest breaking change is that `UnfoldOnly` (which
  used to take a `list fv`) has been replaced with `delta_only`, which takes a
  list of fully-qualfied identifiers (eg, `FStar.Map.map`). The other reduction
  steps are nullary and have simply been renamed.

* `clear`, which removed the innermost binder from the context, now takes a binder as
   an argument an will attempt to remove it from any position (given that dependency allows it).
   The old behaviour can be recovered with `clear_top` instead.

# Version 0.9.5.0

## Standard library

* [commit FStar@f73f295e](https://github.com/FStarLang/FStar/commit/f73f295ed0661faec205fdf7b76bdd85a2a94a32) The specifications for the machine integer libraries (`Int64.fst`,
  `UInt64.fst`, etc) now forbid several forms of undefined behavior in C.

  The signed arithmetic `add_underspec`, `sub_underspec`, and `mul_underspec`
  functions have been removed.

  Shifts have a precondition that the shift is less than the bitwidth.

  Existing code may need additional preconditions to verify (for example, see
  a
  [fix to HACL*](https://github.com/mitls/hacl-star/commit/c8a61ab189ce163705f8f9ff51e41cab2869f6d6)).
  Code that relied on undefined behavior is unsafe, but it can be extracted
  using `assume` or
  `admit`.

## C Extraction

* [PR #1176](https://github.com/FStarLang/FStar/pull/1176)
  `inline_for_extraction` on a type annotation now unfolds it at extraction
  time. This can help to reveal first-order code for C extraction;
  see [FStarLang/karamel #51](https://github.com/FStarLang/karamel/issues/51).

## Command line options

* --hint_stats and --check_hints are gone
    b50c88930e3f2655704696902693941525f6cf9f. The former was rarely
    used. The latter may be restored, but the code was too messy to
    retain, given that the feature is also not much used.

* --hint_info and --print_z3_statistics are deprecated. They are
    subsumed by --query_stats.

* --cache_checked_modules: writes out a .checked file from which the
  typechecker can reconstruct its state, instead of re-verifying a
  module every time

## Error reporting

* The error reports from SMT query failures have been substantially
  reworked. At least a diagnostic (i.e., an "Info" message) is issued
  for each SMT query failure together with a reason provided by the
  SMT solver. To see that diagnostic message, you at least need to
  have '--debug yes'. Additionally, localized assertion failures will
  be printed as errors. If no localized errors could be recovered
  (e.g., because of a solver timeout) then the dreaded "Unknown
  assertion failed" error is reported.

* --query_stats now reports a reason for a hint failure as well as
  localized errors for sub-proofs that failed to replay. This is
  should provide a faster workflow than using --detail_hint_replay
  (which still exists)

## Miscellaneous

* A file can now contain at most one module or interface
