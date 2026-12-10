# Native exceptions in the Pulse compiler

*A reference for F* compiler developers.*

Pulse's native exception support consists of `raises` contracts, `raise`
statements, and `try ... catch` blocks. Checking uses ordinary F* stateful
contracts. Extraction of native exceptions is not yet supported: the checker
marks every function that uses them with `FStar.ExtractAs.extraction_error`,
so extracting one fails with a diagnostic on every backend, including from a
checked file, rather than producing code without the exception semantics.
Custard also refuses every definition whose extraction meets a raising
function type (`stt_raises`, `stt_div_raises`), such as a caller whose
exceptional branch the checker proved unreachable and so has no native node of
its own.

For verification, a raising function is an ordinary `stt` or `stt_div`
computation returning a tagged outcome. Its postcondition describes ownership
on either exit. Lexical forward-jump destinations enforce the existing
obligations for scopes crossed by an exceptional exit. The checked terms keep
the control structure (`Tm_NativeRaise`, `Tm_NativeScope`) that a future
extraction can lower directly.

The checker does not construct or interpret effect trees. The graded effects
library provides a reference model and derives corresponding two-exit rules;
the compiler implements the surface constructs directly.

## 1. Code map and compilation pipeline

Most of the implementation is in the Pulse plugin, not in `src/typechecker`.
The following paths are relative to the repository root.

| Area | Entry points |
| --- | --- |
| Surface syntax and dependency scanning | [`PulseSyntaxExtension.Sugar.fst`](../../pulse/src/syntax_extension/PulseSyntaxExtension.Sugar.fst), [`Grammar.fst`](../../pulse/src/syntax_extension/PulseSyntaxExtension.Grammar.fst) |
| Declaration, lambda, and statement lowering | [`PulseSyntaxExtension.Desugar.fst`](../../pulse/src/syntax_extension/PulseSyntaxExtension.Desugar.fst): `check_raises_allowed`, `desugar_computation_type`, `desugar_stmt'` |
| Checker AST | [`Pulse.Syntax.Base.fsti`](../../pulse/src/checker/Pulse.Syntax.Base.fsti): computation types `C_ST_Exn`, `C_STDiv_Exn`; source `Tm_Raise`, `Tm_ExceptionScope`, `Tm_Try`; checked `Tm_NativeRaise`, `Tm_NativeScope` |
| Exception checking | [`Pulse.Checker.Exceptions.fst`](../../pulse/src/checker/Pulse.Checker.Exceptions.fst): `posts`, `check_scope`, `check_raise`, `unwrap`, `check_try` |
| Function bodies | [`Pulse.Checker.Abs.fst`](../../pulse/src/checker/Pulse.Checker.Abs.fst): `preproc_ascription`, `check_abs_core` |
| Stateful call integration | [`Pulse.Checker.ST.fst`](../../pulse/src/checker/Pulse.Checker.ST.fst): `check` |
| Comp types to F* types and back | [`Pulse.Elaborate.Pure.fst`](../../pulse/src/checker/Pulse.Elaborate.Pure.fst): `elab_comp`; [`Pulse.Readback.fst`](../../pulse/src/checker/Pulse.Readback.fst): `readback_comp`; [`Pulse.Typing.fst`](../../pulse/src/checker/Pulse.Typing.fst): `exn_comp_as_st` |
| Other consumers of exception comp types | [`Pulse.Main.fst`](../../pulse/src/checker/Pulse.Main.fst): `check_fndecl`; [`Pulse.Recursion.fst`](../../pulse/src/checker/Pulse.Recursion.fst): `add_knot`; [`Pulse.Checker.ImpureSpec.fst`](../../pulse/src/checker/Pulse.Checker.ImpureSpec.fst): `symb_eval_stateful_app`; [`Pulse.Checker.Base.fst`](../../pulse/src/checker/Pulse.Checker.Base.fst): `is_stateful_arrow` |
| Dispatch and payload evaluation | [`Pulse.Checker.fst`](../../pulse/src/checker/Pulse.Checker.fst): `maybe_elaborate_stateful_head`, `check` |
| Lexical exits and cleanup obligations | [`Pulse.Typing.Env.fsti`](../../pulse/src/checker/Pulse.Typing.Env.fsti), [`Pulse.Checker.Goto.fst`](../../pulse/src/checker/Pulse.Checker.Goto.fst), [`Pulse.Checker.Defer.fst`](../../pulse/src/checker/Pulse.Checker.Defer.fst) |
| Result-type convention (checker ABI) | [`Pulse.Lib.Outcome.fst`](../../pulse/lib/pulse/lib/Pulse.Lib.Outcome.fst) |
| Reference rules (verified library) | [`Pulse.Lib.Effects.Rules.fsti`](../../pulse/lib/pulse/lib/effects/Pulse.Lib.Effects.Rules.fsti), [`Rules.fst`](../../pulse/lib/pulse/lib/effects/Pulse.Lib.Effects.Rules.fst) |
| Extraction refusal | [`Pulse.Extract.Main.fst`](../../pulse/src/checker/Pulse.Extract.Main.fst): `uses_native_exceptions`; [`Pulse.Main.fst`](../../pulse/src/checker/Pulse.Main.fst): `check_fndefn`; [`FStarC.Parser.Const.ExtractAs.fst`](../../src/parser/FStarC.Parser.Const.ExtractAs.fst): `check_extraction_error`; [`FStarC.Custard.Effects.fst`](../../src/custard/FStarC.Custard.Effects.fst): `refuse_exn_comp` |

The pipeline is:

```text
Pulse source
  raises annotations  ------> C_ST_Exn/C_STDiv_Exn comps (stt_raises types)
  raise/try           ------> transient exception AST
                                  |
                            Pulse checker
                                  |
                 checked native raise/scope/try
                 + ordinary local/defer/label constructs
                                  |
             extraction_error attribute (no implementation)
                                  |
             Custard: refuses extraction_error definitions and
             any definition meeting a stt_raises/stt_div_raises type
```

Source exception AST nodes must disappear during checking. The separate
checked-native nodes retain runtime control structure only after validating
the two-exit contracts. Non-native functions retain the existing extraction
pipeline, including `ElimGoto`; see Section 9.

## 2. Two exits, two dedicated computation types

`Pulse.Lib.Outcome`, part of the standard Pulse library, defines the ABI shared
by the checker, the syntax extension, and extraction. It depends on no effects
library; `Pulse.Lib.Effects.Rules` re-exports it with `include`.


```fstar
type outcome (exn a:Type0) =
  | Normal : value:a -> outcome exn a
  | Raised : payload:exn -> outcome exn a

let stt_raises (exn a:Type0) (pre:slprop) (q:a -> slprop) (r:exn -> slprop) =
  stt (outcome exn a) pre (fun v -> exit_post q r v)
let stt_div_raises ... (* the same, with stt_div *)
```

`exit_post q r v` is `q x` when `v = Normal x` and `r e` when
`v = Raised e`. It is marked `pulse_unfold` so the checker can expose the
appropriate spatial assertion after a match.

Schematically, this declaration:

```pulse
fn f (arg:t)
  requires p
  returns x:a
  ensures q x
  raises (fun (e:exn_ty) -> r e)
{ body }
```

has the Pulse computation type `C_ST_Exn exn_ty r { pre=p; res=a; post=q }`,
which elaborates to the F* type

```text
Outcome.stt_raises exn_ty a p q r
```

For `divergent fn`, the computation type is `C_STDiv_Exn` and the F* type is
`stt_div_raises`. There are no atomic or ghost raising computation types. Raising and divergence are
independent: a terminating function can raise, and catching an exception does
not make a potentially divergent computation terminating. Accordingly,
`Recursion.add_knot` treats `C_ST_Exn` like `C_ST` (a recursive raising `fn`
needs a `decreases` clause) and `C_STDiv_Exn` like `C_STDiv`.

A raising `fn` may also be declared in an interface. `Main.check_fndecl`
elaborates its type by checking a dummy admitted body, which for an exception
computation type is checked inside the exception scope against the normal
contract. Raising functions cannot be called from impure specifications
(`ImpureSpec.symb_eval_stateful_app` rejects them).

An exceptional postcondition is an **ownership protocol indexed by the
payload**, not merely an exception set. For example:

```text
r e = pts_to cell (state_of e) ** pure (allowed e)
```

The handler receives this assertion at the throwing state, not the function's
original precondition. `raises (fun _ -> emp)` permits exceptions carrying no
resources. To exclude exceptional completion, use `is_unreachable` (defined as
`pure False`, but recognized by the prover, so an impossible branch also
discharges ownership goals; a literal `pure False` is only a pure fact).
Dually, `ensures is_unreachable` describes a computation with no normal
completion.

### Exception computation types are distinct from outcome data

`C_ST_Exn` and `C_STDiv_Exn` are not `comp_st`: bind, frame, join, and the
prover never see them. They occur only in function types and function
annotations. Their meaning is the unfolding

```text
exn_comp_as_st (C_ST_Exn exn r s)
  = C_ST { s with res = outcome exn s.res;
                  post = fun v -> exit_post exn s.res s.post r v }
```

(`Pulse.Typing.exn_comp_as_st`; likewise `C_STDiv_Exn` to `C_STDiv`).
`stt_raises` is a transparent definition, so F* considers both spellings of a
function type equal; Pulse, however, distinguishes them when it reads a type
back as a computation type:

| Callee F* type | Pulse computation type | Call behavior |
| --- | --- | --- |
| `stt_raises exn a p q r` | `C_ST_Exn` | Automatically split normal and exceptional exits; expose `a` to the ordinary continuation. |
| `stt (outcome exn a) p (fun v -> exit_post q r v)` | `C_ST` | Leave the result as ordinary data for explicit matching. |

Recognition is syntactic, on the `stt_raises`/`stt_div_raises` head in
`Readback`, not a definitional-equality test. Both heads carry the attribute
`Pulse.Lib.Outcome.exn_comp_head`, which the checker's head normalization
(`RuntimeUtils.hnf_lax`) does not unfold, so a type abbreviation for a raising
function type is still recognized. Recognition is also not a test of whether an
exception scope is active. A polymorphic function instantiated at an outcome
type does not acquire an exception computation type. For instance, a generic
`apply (f: fn () returns x:t ...)` instantiated at `t := outcome exn a` does
not split its callback's result: the callback returns its `Raised` value as
data, `apply` continues, and its caller can match the value. There is no
effect polymorphism over raising: a function parameter with a raising type
must be written `fn ... raises ...`.

The library's `stt_exn` and `stt_exn_div` aliases use the unfolded `stt`
form, deliberately, so that semantic clients handle outcomes as data. Raw
semantic callbacks need literal `stt`/`stt_div` types for Pulse readback; the
`raw_raise` example supplies such an adapter.

## 3. Parsing and desugaring

The Pulse grammar adds `Raises` annotations and `Raise`/`Try` statements.
`raises` is a Pulse keyword; `raise` is recognized contextually at statement
head, and `catch` is checked as an identifier following a protected block.
They are not globally reserved identifiers that would invalidate qualified
library operations with those names.

### Contracts

`Desugar.desugar_computation_type` turns a contract with a `raises` clause
into `C_ST_Exn` (or `C_STDiv_Exn` for `divergent`). The payload type is
initially unknown and is inferred from the exceptional postcondition when the
checker elaborates the annotation (`Checker.Abs.preproc_ascription`).
Duplicate `raises` clauses are rejected by `parse_annots` (and by the
grammar's `build_fn_type_term` for higher-order `fn` types), `raises` on
ghost/atomic contracts by `check_raises_allowed`, and `opens` on a raising
contract by `desugar_computation_type`, as for any `stt` contract.

Where a contract must become an F* type, as in the grammar's higher-order
`fn` types and `comp_to_ast_term`, `Sugar.raises_comp_type` builds
`stt_raises _ a pre q r` (or `stt_div_raises`).

Dependency scanning must also know about generated references: the `Raises`
case of `Sugar.scan_annot` scans a synthetic reference to `stt_raises`,
as well as the user-written exceptional assertion. A file can therefore
depend on `Pulse.Lib.Outcome` without explicitly naming it in its source.

### Function bodies and ordinary return

When `Checker.Abs` checks a function body annotated with an exception
computation type, it wraps the body in:

```text
Tm_ExceptionScope {
  normal      = the C_ST/C_STDiv contract, with raises removed;
  exceptional = payload -> slprop;
  body        = ...
}
```

The ordinary `_return` forward-jump block is **inside** this wrapper:

```text
exception scope {
  _return block {
    original function body
  }
}
```

Thus `return x` targets `_return` and remains a normal function exit; the
exception scope subsequently wraps that value in `Normal`. It is not a raise,
and it does not become normal completion of an intervening `try` block.

### Try blocks

A `try` must have an explicit `raises` contract for its protected body.
`returns` and `ensures` are optional; their defaults follow ordinary contract
parsing (`unit` and `emp`). The normal contract applies both to protected
normal completion and to normally returning catch clauses. `requires`,
`preserves`, and `opens` on a `try` are rejected: its entry precondition is the
current context.

Desugaring produces `Tm_Try { normal; exceptional; body; handler }`.
`handler` binds the caught payload at de Bruijn index zero and contains an
ordinary ordered match:

```text
match caught {
  user_pattern_1 -> user_handler_1;
  ...
  _ -> raise caught
}
```

The fallback is appended unless some clause has an irrefutable variable or
wildcard pattern, after which it would be dead. Otherwise exhaustiveness comes
from proving this forwarding path unreachable when necessary, not from
dropping it.
Try blocks also work as binding initializers.

### AST binding invariants

`Tm_Raise` contains a payload term. `Tm_ExceptionScope` binds no variable in
its source body: the checker creates its label later. `Tm_Try` binds one
payload variable in `handler`, but not in `body`, `normal`, or `exceptional`.
The checked nodes `Tm_NativeRaise { exn_ty; result_ty; arg }` and
`Tm_NativeScope { exn_ty; result_ty; body }` bind nothing; the main checker
rejects them as input (they are output only). `Tm_Defer` also gained a
`result_ty` field, unknown in source, in which `Defer.check` records the
body's result type.

These conventions are reflected in
[`Pulse.Syntax.Naming.fsti`](../../pulse/src/checker/Pulse.Syntax.Naming.fsti)
and [its proofs](../../pulse/src/checker/Pulse.Syntax.Naming.fst),
[`Pulse.Typing.FV.fst`](../../pulse/src/checker/Pulse.Typing.FV.fst),
syntactic equality in
[`Pulse.Syntax.Base.fst`](../../pulse/src/checker/Pulse.Syntax.Base.fst),
and [printing](../../pulse/src/checker/Pulse.Syntax.Printer.fst).
Any AST extension must update these traversals together; in particular,
substitution under the handler shifts by one.

## 4. Checking exception scopes and raises

### Constructing the destination

`Exceptions.posts` checks that the ambient computation is stateful, checks the
exceptional expression against a function type `exn_ty -> slprop`, and requires
both the payload and normal result types to be in `Type0`. It constructs two
post hints: the original normal contract and the outcome contract.

`check_scope` then:

1. Builds the outcome computation using the current precondition.
2. Installs a fresh `_exception` label with `push_exception`.
3. Checks the body against the **normal** post hint.
4. On normal completion, returns `Normal x` against the outcome post hint.
5. Closes the proof scope and emits `Tm_NativeScope` containing the checked
   composition, including its `Normal` wrapper.

The label contract is constructed by `goto_comp_of_block_comp` in
[`Pulse.Typing.fst`](../../pulse/src/checker/Pulse.Typing.fst). For a block
with postcondition `Q v`, jumping with argument `v` requires `Q v`, and the
jump itself has postcondition `is_unreachable`. For an exception scope,
`Q (Raised e)` reduces to the exceptional ownership protocol.

The verification discipline is schematically:

```text
forward_label L : outcome exn_ty a {
  x = check body against normal post, with exception destination L;
  Normal x
}
```

### Raising

Before dispatching a `Tm_Raise`, `Checker.maybe_elaborate_stateful_head`
hoists stateful payload expressions. For example, `raise (!r)` reads the
reference before transferring control. `check_raise` therefore checks a total
payload term, rather than evaluating an arbitrary stateful expression inside
the jump.

`check_raise` finds the nearest exception label, reads its payload/result
types, checks the payload against the required type, and delegates:

```text
raise e  ==>  Goto.check (goto L (Raised e))
```

Concretely, `Goto.check_native_raise` shares `Goto.check`'s payload,
unreachable-post, and exact ownership checks, but returns `Tm_NativeRaise`.
The exception label is implemented by the innermost enclosing
`Tm_NativeScope`, which catches the raise and yields `Raised e`. Nested
functions clear goto labels (`Checker.Abs`), so this scope is always in the
same function body as the raise.

There is no search by payload type or constructor. Labels are lexical; no
implicit embedding from one payload type to another is inserted.

With **no** exception destination, `check_raise` requires a proof of
`squash False` and calls the ghost `Pulse.Lib.Core.unreachable`; the prover
then closes the branch with `Tm_Unreachable`, a runtime abort. This supports impossible
fallback branches and provably nonraising calls outside exception scopes.
A reachable unhandled raise is a verification failure, not a runtime escape
or a silently discarded outcome.

### Why checked native nodes

`Tm_NativeRaise` and `Tm_NativeScope` carry no proof content: a raise is
checked exactly as `goto L (Raised e)`, and a scope exactly as a forward-jump
label whose body ends in `Normal x`. The checker could emit
`Tm_Goto`/`Tm_ForwardJumpLabel` instead. Distinct nodes are kept for
extraction. Currently they mark the definitions whose extraction is refused
(Section 9), and keep exception control flow out of `ElimGoto`'s flag-based
lowering. A follow-on native lowering is to compile `Tm_NativeRaise` to a
host-language raise and `Tm_NativeScope` to a handler that converts a raise
targeting it into `Raised` data. Raises never escape their function, because
every raise targets a scope in the same body (`clear_goto`). Neither node binds
the label variable: the innermost enclosing `Tm_NativeScope` is the target.

## 5. Calls, catches, and residual exceptions

### Automatically splitting calls

`Checker.ST.check` first performs ordinary call checking: it reads back the
computation, proves its precondition, resolves arguments, and checks the
application with F*. If the callee's computation type is `C_ST_Exn` or
`C_STDiv_Exn`, it uses `exn_comp_as_st` to obtain the outcome-valued
`C_ST`/`C_STDiv`, adds the caller's remaining frame to the computation,
and invokes `Exceptions.unwrap`.

For a call with postcondition `exit_post q r`, and a caller frame `F`, the
continuations are:

```text
Normal x: q x ** F   -> ordinary continuation with x
Raised e: r e ** F   -> raise e to the nearest lexical destination
```

`unwrap` uses `Checker.Match.check`, substituting `Normal x` into the checked
call's postcondition to construct the normal post hint. It does not erase
payload-dependent facts or restart from the pre-call state.
The checked match is also the runtime term: the callee returns outcome data,
`Normal x` continues with `x`, and `Raised e` raises to the caller's own
nearest scope (or is an unreachable branch).

The split is unconditional on the existence of an exception scope and on
whether the caller uses the value. In particular, `let _ = f (); ...` and a
semicolon-discarded result cannot swallow an exception. With no destination,
the exceptional branch must prove `False`.

### Catching outside the protected scope

`check_try` first invokes `check_scope` on the protected body, obtaining an
outcome computation. It then matches the result:

```text
Normal x -> return x
Raised e -> handler e
```

Crucially, this match is checked **outside** the new exception label. A catch
clause that raises again targets the enclosing exception destination, not
itself. It may change the state or translate the payload, provided it
establishes the outer exceptional contract.

At runtime the try is exactly this checked composition: the protected
`Tm_NativeScope` yields outcome data, and the match dispatches it. The
handler therefore runs after the protected scope has been exited.

The payload match generated by desugaring uses the ordinary match checker's
ordered-pattern facts. In
[`Pulse.Checker.Match.fst`](../../pulse/src/checker/Pulse.Checker.Match.fst),
`push_not_matches_hyps` records that each earlier pattern failed; the branch
also gets its own pattern equality. Thus the fallback receives, logically:

```text
r e ** pure (e matches none of the preceding patterns)
```

This is the native counterpart of `Rules.residual`. There is no operation
testing satisfiability of an `slprop`: handler selection tests payloads.
The branch facts either justify forwarding to an outer contract or prove the
fallback impossible.

For example, after catching `First`, forwarding may establish
`failed r e ** pure (e == Second)` from a closed two-constructor payload
type. With extensible `exn`, failure to match one constructor instead gives
an exclusion fact; it does not enumerate every remaining constructor.

Forwarding still typechecks the original payload against the outer
destination's type, even on an impossible fallback. Nested payload types must
therefore be compatible unless a catch-all clause makes forwarding
syntactically dead (then no fallback is generated); dead-code reasoning does
not synthesize a sum injection or exception translation.

## 6. Ownership, locals, and cleanup

This is the main difference from simply adding an error-result datatype.
An abortive exit has no continuation in which to retain a private frame.

### Calls may frame; jumps must account for the frame

An ordinary call can preserve unrelated ownership around both outcomes.
Once its `Raised` branch jumps, however, that ownership must be transferred
to the destination, consumed by crossed cleanup, or otherwise discharged.

`Checker.Goto.check'` uses `Prover.prove_exact`, not ordinary precondition
framing. `prove_exact` proves the destination obligation and then calls
`check_remaining` on the leftover context. Unconsumed nonduplicable resources
cause an error. Duplicable assertions may remain, and an unreachable context
is treated specially; "exact" does not mean syntactic equality of assertions.

For example, if the caller owns `cell |-> 0 ** other |-> 17` and a callee
raises with `cell |-> 1`, propagating to an outer contract mentioning only
`cell |-> 1` is invalid. The `other` resource is still owned. Put it in the
outer protocol, reclaim it, or handle the exception within its scope.

This exact-transfer check applies to **all gotos**, including ordinary
`return`, `break`, and `continue`. Otherwise an early return inside a `try`
could abandon resources by bypassing an impossible protected continuation.

### Lexical cleanup obligations

The environment represents an exception destination as an ordinary
`BindingGotoLabel` with `is_exception = true`. `exception_label` selects the
nearest such binding. Separately, `lookup_goto` accumulates `BindingPost`
assertions between the jump site and its destination.

[`Checker.WithLocal`](../../pulse/src/checker/Pulse.Checker.WithLocal.fst)
and [`Checker.WithLocalArray`](../../pulse/src/checker/Pulse.Checker.WithLocalArray.fst)
push these assertions when entering local scopes. A jump crossing the scope
must provide the permission needed to reclaim the local, in addition to the
destination's ownership protocol. For references this uses `pts_to_uninit`:
the final value need not be known, but reclamation still needs ownership.

Lexical placement determines whether a local is reclaimed. A handler inside
the local's scope sees the local alive; a jump to a handler outside crosses
its reclamation obligation. Exporting half of a local's permission cannot
also satisfy the obligation to reclaim the whole local.

### Defer cannot replace a pending exit

`Checker.Defer.check` pushes the cleanup precondition as another `BindingPost`
while checking the protected body. On normal completion, the body must also
return that assertion. The cleanup itself is checked from its precondition
to `emp`, with the pending exit's ownership kept out of its working context.

While checking cleanup, the environment contains `BindingCleanupBoundary`.
Both `exception_label` and `lookup_goto` stop there. A cleanup may create and
use its own local catches or loop exits, but cannot raise, return, break, or
jump to a destination outside the boundary. An automatically split native
call is subject to the same restriction.

Without this boundary, a replacement exception or return could abandon the
resources reserved for the pending exit. Supporting escaping cleanup would
require a different ownership rule, not just relaxing label lookup.

### Functions cannot capture exits

[`Checker.Abs.check_abs_core`](../../pulse/src/checker/Pulse.Checker.Abs.fst)
uses `clear_goto` before checking an abstraction's body. This keeps variable
bindings but removes labels and cleanup bookkeeping. A local function must
have its own native contract; it cannot capture and jump to its defining
function's exception destination. Its caller subsequently propagates the
outcome through the usual call rule.

## 7. Extensible F* exceptions

Native payloads can be numbers, closed datatypes, or the shared F* `exn` type.
The native checker does not require `exn` specifically.

```fstar
exception BadRequest of nat
exception ConnectionLost of string
```

These declarations use the existing F* front end:
[`FStarC.ToSyntax.ToSyntax.fst`](../../src/tosyntax/FStarC.ToSyntax.ToSyntax.fst)
handles `Exception` by emitting a constructor of `exn`, qualified
`ExceptionConstructor`, without generated projector/discriminator declarations.
Use explicit matches rather than expecting closed-datatype `C?` helpers.

Using `exn -> slprop` at each native boundary gives nested scopes a common
payload type without inserted embeddings. Constructors retain their identity:
two exception constructors carrying `nat` are not interchangeable. An
additional constructor declared later can pass through an existing selective
handler.

This reuses exception **values**, not host-language exception control flow.
Listing all constructors currently used by a client is not an exhaustive
match for arbitrary `exn`; only its exceptional contract can rule out the
implicit forwarding branch.

## 8. Relationship to the graded effects library

The canonical model is
[`Pulse.Lib.Effects.Core`](../../pulse/lib/pulse/lib/effects/Pulse.Lib.Effects.Core.fsti),
with the exception layer in
[`Pulse.Lib.Effects.Exception`](../../pulse/lib/pulse/lib/effects/Pulse.Lib.Effects.Exception.fsti).
There is no separate native tree interpreter.

`Core.tree ops grade a pre post` distinguishes returning operations from
aborting operations. `Perform` has a continuation and can retain a private
frame. `Abort` has neither: its precondition is exactly the operation's
request protocol. The exception layer adds an aborting `Throw` operation
whose request is the exceptional postcondition.

Framing a tree strengthens **every abortive protocol**, including outer
exception layers. Otherwise a raise could strand ownership in a continuation
that never resumes. `Terminating` and `MayDiverge` grades select `stt` and
`stt_div`; composition and interpretation join the relevant bounds.

`Rules` connects ordinary two-exit computations to this model:

```text
of_outcome action =
  Step action (Normal x -> Return x | Raised e -> Abort Throw e)

observe tree =
  handle tree (x -> Return (Normal x)) (e -> Return (Raised e))

run_tree tree = Core.run_closed (observe tree)
```

`run_tree_div` uses the divergent interpreter. The implementations of
`return_`, `raise_`, `bind`, `frame`, `consequence`, and `handle` construct
these tree transformations and run the common interpreter. `with_local`
places ordinary Pulse local allocation around interpretation and reclaims
the local on either outcome.

These are derived library rules, not additional assumed logical control
operators. However, the native checker does **not** elaborate to calls to
these combinators: it emits matches and lexical control flow using existing
Pulse checking infrastructure. The library derivation and the native checker
share the two-exit contracts and ownership discipline. They are not yet
connected by a general simulation theorem for native lowering, nor is there
a full observational-equivalence theorem for arbitrary opaque callbacks.

## 9. Extraction refusal

No backend implements native exceptions yet. Extraction must therefore fail
with a diagnostic rather than produce code that silently drops an exit. Two
independent mechanisms enforce this.

**Definitions with native nodes.** `Extract.Main.uses_native_exceptions`
walks the checked body for `Tm_NativeRaise`/`Tm_NativeScope` (and, defensively,
the source exception nodes). Every function with a `raises` clause has at
least a `Tm_NativeScope`, and so does any function containing a `try`. For
such a body, `Main.check_fndefn` (in `maybe_add_impl`) installs no
`extract_as` implementation and instead adds the attribute

```fstar
[@@FStar.ExtractAs.extraction_error "Extraction of Pulse native exceptions is not yet supported."]
```

built by `Extract.CompilerLib.mk_extraction_error_attr`. This check precedes
the `pulse.noextract` test, so that debugging option cannot bypass it. The
attribute is part of the definition, so it survives in checked files. Custard's
`fixup_extract_as` calls `ExtractAs.check_extraction_error` on every
definition it extracts, from source or from cache, and raises
`Fatal_ExtractionUnsupported` with the attribute's message.
`FStar.ExtractAs.extraction_error` is a general ulib attribute; its message
must be a string literal.

**Callers without native nodes.** A function that calls a raising function
whose exceptional branch is provably unreachable (e.g. `raises (fun _ ->
is_unreachable)`) needs no exception scope: its `Raised` branch is closed with
`unreachable`, so `uses_native_exceptions` is false. Since `stt_raises` is not
`extract_as_impure_effect`, Custard would treat such a call as pure and could
drop it when its result is unused. So `Custard.Effects.refuse_exn_comp`, called
from `head_is_impure_marker` and `impure_effect_result`, raises the same error
whenever extraction meets a type whose head carries
`Pulse.Lib.Outcome.exn_comp_head`. This covers callers, parameters with a
raising `fn` type, and raising functions passed as data. A function whose type
is spelled as the unfolding, `stt (outcome exn a) ...`, still extracts as
ordinary outcome data.

**Phase guards.** `ElimGoto.conditionalize`/`elim_gotos` and the extraction
passes in `Extract.Main` (`simplify_st_term`, `erase_ghost_subterms`,
`extract_dv`) fail with an internal error on any exception node. They should be
unreachable given the refusal above; they prevent a future change from
silently lowering native control flow through the flag-based goto
elimination.

## 10. Regression scenarios and maintenance checklist

The primary native suites are
[`Example.NativeExceptions.Basic.fst`](../../pulse/share/pulse/examples/native_exceptions/Example.NativeExceptions.Basic.fst)
and
[`Example.NativeExceptions.Rejected.fst`](../../pulse/share/pulse/examples/native_exceptions/Example.NativeExceptions.Rejected.fst).
The [scenario guide](../../pulse/share/pulse/examples/native_exceptions/README.md)
describes their exact contracts.
These clients depend only on `Pulse.Lib.Outcome`, not on the effects
libraries.
`Stress` verifies nested cleanup on normal, raise, return, break, and continue
paths, deep unwinding, and repeated exceptions.
`Boundary.fsti`/`.fst` exercise a separately checked polymorphic native
interface and callbacks capturing managed payloads and owned state.
`NoExtract` and `Callers` exist for the extraction-refusal checks below.

Each definition in these files is preceded by a comment stating the property
it tests; accepted definitions are positive tests, and each `expect_failure`
declaration in `Rejected` (and `Basic.test_frame_capture`) names the invariant
whose violation it must be rejected for.

The rejected suite uses `expect_failure`; its declarations must fail at the
intended proof/checking boundary, not merely fail later during extraction.
The library's `Example.Effects.Rules`, `Graded`, and `Rejected` suites cover
the derived rules and semantic ownership/grade constraints separately.

After rebuilding the compiler/plugin, `make verify` in
`pulse/share/pulse/examples/native_exceptions` verifies the native examples.
To force the native roots rather than reuse their checked files, the existing
rules support:

```sh
make -C pulse/share/pulse/examples/native_exceptions \
  SIL='--force --z3refresh' \
  -W Example.NativeExceptions.Basic.fst \
  -W Example.NativeExceptions.Rejected.fst verify
```

`make check-extraction-refused` in that directory checks that extraction of
native exception code is refused for OCaml and C, from source and from checked
files, including under `pulse.noextract` and for callers of raising functions,
with a raw-outcome function and an ordinary function as positive controls.

For changes to this implementation, preserve the distinction between exception
computation types and outcome data, unconditional splitting of native calls, exact ownership transfer
at jumps, lexical cleanup/function boundaries, and the extraction refusal for
native code. Check these invariants before attributing a failure to SMT:
each determines which control paths and resources the proof actually sees.
