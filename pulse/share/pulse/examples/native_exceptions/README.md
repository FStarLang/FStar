# Native exception clients

These examples use the Pulse checker's native exception support directly:
`raises` clauses, `raise`, `try`/`catch`, and `defer`. They depend only on the
checker ABI in [`Pulse.Lib.Outcome`](../../../../lib/pulse/lib/Pulse.Lib.Outcome.fst)
(`outcome`, `exit_post`, `stt_raises`, `stt_div_raises`), not on the verified effect
libraries in [`lib/pulse/lib/effects`](../../../../lib/pulse/lib/effects/README.md),
whose clients are in [`../effects`](../effects/README.md). The design is
documented in [`doc/ref/pulse_exceptions.md`](../../../../../doc/ref/pulse_exceptions.md).

`Runtime` executes native exceptions through Custard on OCaml, F#, and Cherry C.
Standalone C extraction is rejected.

## File map

| File | What to look for |
| --- | --- |
| [`Example.NativeExceptions.Basic.fst`](Example.NativeExceptions.Basic.fst) | Native raises contracts, partial catches, re-raising, exact state transfers, framing, local reclamation, cleanup, loops, recursion, and higher-order calls. Verification only. |
| [`Example.NativeExceptions.Rejected.fst`](Example.NativeExceptions.Rejected.fst) | Expected rejections for lost ownership, unhandled calls, incomplete handlers, escaping cleanup, invalid local reclamation, ghost/atomic raises and trys, payload typing, and calls through F* arrow types. Verification only. |
| [`Example.NativeExceptions.Abi.fst`](Example.NativeExceptions.Abi.fst) | Runtime regressions for the native calling convention: `stt_raises` versus outcome data, raw/native callback confusion, polymorphic intermediaries, owned payloads, and raises from hoisted expressions, loop conditions, and nested catch clauses. Called from `Runtime.test`. |
| [`Example.NativeExceptions.Callers.fst`](Example.NativeExceptions.Callers.fst) | Callers of raising functions with no exception node of their own extract as ordinary code over outcome data, to OCaml and standalone C; a call whose outcome is unused is kept. |
| [`Example.NativeExceptions.Extraction.fst`](Example.NativeExceptions.Extraction.fst) | Standalone-C refusals for implicit native calls and nonraising native scopes, with raw outcome data as an extractable control. |
| [`Example.NativeExceptions.NoExtract.fst`](Example.NativeExceptions.NoExtract.fst) | The `pulse.noextract` debugging option must refuse native extraction, including from a checked file. |
| [`Example.NativeExceptions.Runtime.fst`](Example.NativeExceptions.Runtime.fst) | Native runtime regressions: early return, non-unit cleanup results, unwinding, separate control exits, locally handled cleanup, extensible and managed payloads, re-raising, recursion, higher-order calls, loops, framing, and raw outcome data. |
| [`Example.NativeExceptions.Stress.fst`](Example.NativeExceptions.Stress.fst) | Independently observed cleanup order/count, nested loop/handler exits, deep and repeated unwinding, managed record/list payloads, capturing callbacks, and exception-name collisions. |
| [`Example.NativeExceptions.Boundary.fsti`](Example.NativeExceptions.Boundary.fsti), [`.fst`](Example.NativeExceptions.Boundary.fst) | A separately checked native interface with a polymorphic raising function and a stateful native callback; also compiled as a separate Custard unit. |
| [`Native_runtime.ml.expected`](Native_runtime.ml.expected) | Complete expected OCaml extraction of the native runtime suite, including its example callees. |
| [`Native_runtime.c.expected`](Native_runtime.c.expected), [`Native_runtime.h.expected`](Native_runtime.h.expected) | Complete expected Cherry implementation and header, including exception descriptors, payload ownership helpers, and the exported ABI. |
| [`native_driver.ml`](native_driver.ml), [`.c`](native_driver.c), [`.fsx`](native_driver.fsx) | External drivers that check the runtime suite's results and cleanup trace on each backend. |
| [`Makefile`](Makefile) | Verifies all modules, checks extraction refusals and goldens, and runs the native runtime on each backend. |

## Building and running

`make check-native-extraction` checks that native exception entry points fail
with the intended diagnostic for standalone C, from source and from checked
files, while raw outcomes, raise-free scopes, and callers of raising functions
still extract.

`make CHERRY_CC=gcc-15 native-ocaml native-fsharp native-cherry native-separate`
executes the native runtime regressions. The three `native_driver.*` files check
the same returned booleans and exact cleanup trace. Cherry runs distinct `-O0`
and `-O2` executables with `CHERRY_DEBUG`, strict warnings,
address/undefined-behavior sanitizers, and leak detection: the cleanup cases
must free their boxes exactly once. These checks run under
`make all`, with the F# leg enabled when `dotnet` is available (SDK 10 required).
Cherry requires GCC 15 or later; set `CHERRY_CC` if the default C compiler is
older. `NOCHERRY=1` skips the default build's Cherry execution legs, not its
Cherry extraction/golden comparisons.

## Cleanup and boundary stress tests

The observer callback has an ordinary `emp`-to-`emp` Pulse contract. Each driver
implements it using driver-private state, outside the verified heap. Cleanup
does not discard an owned log reference or rely on a new axiom. The callback
must return normally and must not modify Pulse-owned memory.

The drivers assert this exact trace:

```text
100, 2, 1, 101, 2, 1, 102, 2, 1,
200, 3, 5, 4, 5, 201, 8, 7, 300,
0, 1, ..., 256, 400, [1000 occurrences of 6]
```

The first three groups distinguish nested LIFO cleanup on normal completion,
early return, and raise. The next groups exercise continue/break through a
handler and two defers, then return through a handler and two defers. The
recursive case unwinds 257 frames, each owning a box with a dynamically
constructed string list. Its ascending trace distinguishes unwind order from
call-entry order. The final loop catches 1,000 exceptions, freeing a fresh box
each time; it checks pending-exception reset and payload preservation across
successive handlers. These are bounded CI regressions, not stack-depth or
throughput benchmarks.

`Boundary.choose` is used at record, string, and integer types.
Its concrete `deliver` wrapper forces Cherry's record calls across the unit
boundary; other polymorphic instantiations are specialized in the client.
(The Cherry split does not export `choose` itself: its outcome result is a
datatype instantiated at a type variable, which Cherry cannot export.)
`Boundary.invoke` calls a closure capturing a reference and managed
payload; its exceptional ownership crosses the interface while a separate
cell remains framed. A user exception named `NativeException` deliberately
collides with the runtime carrier's short name, but must remain a distinct
constructor.

`native-separate` extracts `Boundary` first, writes its `.cui`, and then
extracts the same runtime client with `--custard_link`. OCaml links two generated
modules; Cherry links two generated C translation units at both optimization
levels. These executables use the same drivers and observations as the
whole-program builds. The OCaml build also checks that the client imports,
rather than redefines, the library function; Cherry checks that the client
object has unresolved references to both `deliver` and `invoke` before linking
the library. F# currently exercises whole-program extraction only.

## Reviewing native exception extraction

The three `Native_runtime.*.expected` files are the actual generated code, not
handwritten sketches or filtered excerpts. They cover the executable cases in
`Runtime.test` and `Runtime.stress`, including their callees.
The golden checks compare all lines using the shared `test.mk` diff rules
(only CRLF line endings are ignored). Names, control-flow keys, reference
counting, and unreachable code are not normalized away.

From this directory:

```sh
make check-native-goldens
make CHERRY_CC=gcc-15 native-ocaml native-cherry
```

The first command extracts and compares OCaml, Cherry C, and its header; it
does not require a C compiler. The second also compiles and runs the matching
code, with sanitizers and leak detection for Cherry. `make all` includes the
golden checks, even with `NOCHERRY=1`. A changed implementation or header fails
with a unified diff; normal test targets never update the expected files.

Start with `handled_bool`, the smallest example of an actual raise and catch.
OCaml function names have the prefix `example_NativeExceptions_`; Cherry names use
`Example_NativeExceptions_`. Cherry's `__cloN` functions are lifted protected bodies:
read them together with their callers, rather than as independent examples.

| Source definitions to locate in the snapshots | What to review |
| --- | --- |
| `Extraction.handled_bool` | OCaml raises the `Pulse_Lib_NativeExceptions_NativeException` carrier and uses `try ... with`. Cherry constructs the exception, calls `cherry_raise`, tests `CHERRY_EXN_PENDING()`, takes the exception, checks its descriptor, and unboxes its payload. Both return an ordinary `bool`. |
| `Runtime.early`, `return_through_try` | The OCaml and F# drivers call `early` directly and receive `Normal 7` or `Raised 9` as data. `ControlFlow` carries lexical returns on a separate channel; the user catch cannot intercept them. The result slot starts at `None` and is written before the control exception is raised. |
| `Runtime.cleanup`, `cleanup_return` | Normal completion preserves the body result. Exceptional completion frees the box and re-raises the saved exception; an early return crosses the same cleanup. In OCaml, `B.free` becomes `()` because references are garbage collected; Cherry emits `cherry_pbuf1_free`. |
| `Runtime.cleanup_handles` | Cleanup catches a local Boolean exception and a local loop break without losing the pending integer exception. Follow `_cexn` through cleanup to its final re-raise. |
| `Runtime.reraises`, `Basic.reraised` | A handler can translate or re-raise a payload without catching its own raise. The stateful example updates the owned cell before re-raising and before final recovery. |
| `Runtime.stack_payload`, `return_payload` | Dynamically allocated strings survive boxing and unwinding. Cherry drops the scoped local's owned value before leaving on an exception, and drops the return slot after acquiring its result. |
| `Runtime.recurse`, `Basic.invoke`, `Basic.locally_defined` | Recursive and higher-order calls return outcome data; each frame matches it and re-raises to its own scope. No host exception crosses a call. |
| `Abi.polymorphic_intermediary`, `native_as_raw`, `raw_as_native` | A generic function instantiated at an outcome type, and callbacks whose type spelling differs from the callee's, run exactly as verified. |
| `Stress.nested`, `loop_exits`, `return_handled`, `unwind` | Each exit must execute the same cleanup calls in the driver-observed order, exactly once. User handlers must not catch lexical control exits. Recursive calls are not tail calls: each frame still owes cleanup. |
| `Stress.captured`, `Boundary.choose`, `invoke` | Managed payloads and closures survive boxing and cross-module calls. Compare the whole-program snapshots with `_output/native-ocaml-split/` and `_output/native-cherry-split/` to review imported calls and shared exception identity. |
| `Extraction.raw_outcome` | This deliberately remains an ordinary tagged datatype. Its `Normal`/`Raised` constructors in the snapshots and header are not the native exception ABI. |

Cherry's `cherry_dummy` and `CHERRY_INT_SMALL(0)` returns are placeholders on exceptional exits,
not successful results: the caller must test the pending-exception flag before
using the return value. Tail calls delegate that test to their caller. Some
generated cleanup/unreachable scaffolding remains after unconditional returns;
it is included in the snapshots, but is not executed a second time.

For an intentional extraction change, inspect the failing diffs against the
source examples and the checks above, then explicitly regenerate the baseline:

```sh
make accept-native-goldens
git diff -- Native_runtime.ml.expected Native_runtime.c.expected Native_runtime.h.expected
make CHERRY_CC=gcc-15 check-native-goldens native-ocaml native-cherry
```

Do not accept a change merely to make the diff pass. Fresh source verification
and re-extraction should reproduce the same snapshots; executable checks remain
necessary because an unchanged snapshot alone does not establish correctness.

## Native syntax and exact two-exit contracts

For example, `Basic.maybe_value` specifies both paths:

```pulse
fn maybe_value (b:bool)
  returns x:int
  ensures pure (not b /\ x == 7)
  raises (fun (e:nat) -> pure (b /\ e == 1))
{
  if (b) { raise 1 } else { 7 }
}
```

A handler gives an explicit contract for exceptions leaving its protected body:

```pulse
try
  returns x:int
  ensures pure (x == (if b then 42 else 7))
  raises (fun (e:nat) -> pure (b /\ e == 1))
{ maybe_value b }
catch { 1 -> { 42 } }
```

The implicit fallback forwards unmatched payloads. Without an outer exception
scope, its reachability must be refuted. `raises (fun _ -> emp)` allows an
exception with no resources; only an impossible assertion such as `pure False`
rules it out. Omitting `raises` does not let a caller discard a possible
exception by ignoring the call's result.

| Definitions | What they establish |
| --- | --- |
| `raise_code`, `catch_code` | A direct throwing call and complete recovery with result 7. |
| `failure`, `failed`, `update_and_raise` | A payload-indexed ownership protocol, state update, and reclamation of an exited local scope. |
| `partial`, `framed_call` | Only `Second` escapes, with its resources and an unrelated framed cell preserved. |
| `reraised`, `translate` | Clauses execute outside their own catch; they can change owned state and re-raise or replace the payload. |
| `handler_inside_scope` | A catch still inside a local's scope can read and update it. |
| `maybe_value`, `catch_then_continue`, `increment_result`, `known_normal` | Precise normal/exceptional branch facts, try as an initializer, native call sequencing, and elimination of an impossible exceptional exit without a handler. |
| `invoke`, `locally_defined`, `countdown` | Higher-order, local, and recursive native functions retain their exceptional contracts. |
| `raw_raise`, `raw_outcome` | Raw semantic outcomes remain explicit data rather than being mistaken for native control effects. |
| `deferred_free`, `cleanup_handles_locally`, `cleanup_local_loop` | Nonraising cleanup frees real heap ownership, and cleanup may use internally contained catches and loop exits. |
| `loop_exit`, `skipped_write`, `raise_read`, `early_return` | Propagation across loops, unreachable continuation code, stateful payload evaluation, and ordinary early return in a native function. |

See [`doc/ref/pulse_exceptions.md`](../../../../../doc/ref/pulse_exceptions.md) for
the native result-type convention and current restrictions.
Native scenarios are not included in `Runtime.test` or its five observations.

## Extensible exceptions

The final group in `Basic` uses F*'s shared extensible `exn` rather than raw
numbers or a closed exception datatype:

```fstar
exception BadRequest of nat
exception ConnectionLost of string
```

Both constructors produce `exn`, so every nested contract has type
`exn -> slprop`. Forwarding needs no payload embedding. The exceptional
assertions describe which constructors can occur and what resources they carry;
they do not change the exception value's type.

| Definitions | What they establish |
| --- | --- |
| `is_bad_request` | An explicit match defines the handled domain; exception declarations do not generate closed-datatype `C?` discriminators. |
| `exn_raise` | Raising an arbitrary `exn` transfers ownership at state 1 and reclaims a temporary local. |
| `exn_recover_request` | `BadRequest code` recovers with state and result `code + 1`. Every other exception propagates unchanged, with state 1 and a fact excluding `BadRequest`. |
| `exn_nested` | The inner recovery handles `BadRequest 4`; the outer handler handles `ConnectionLost "database"`. The final state/result is exactly 5 or 42, according to the input flag. |
| `exn_reraised` | Re-raising preserves the string payload while transferring the updated state 2 to the outer handler, which finishes at state 3 with result 42. |
| `RetryLater`, `exn_later_extension` | A constructor declared after the selective handler is forwarded through it without changing its contract. `RetryLater 9` is distinct from `BadRequest 9` despite carrying the same payload type. |

The general selective handler never assumes that it knows all constructors.
Complete recovery in its clients is justified by their precise exceptional
contracts, not by treating `exn` as a closed datatype. The corresponding
rejection scenario below checks that distinction.

## Expected rejections

`Rejected` separately checks:

| Definitions | Rejected behavior | Error |
| --- | --- | --- |
| `ignored_exception`, `cleanup_call_escapes` | Ignoring a native call result to swallow an exception, including across a cleanup boundary. | 19 |
| `captured_exception_exit` | Capturing an enclosing function's exception exit in a local function. | 19 |
| `catch_is_not_termination` | Claiming termination just because a potentially divergent call's exceptions are caught, including under defer. | 228 |
| `cleanup_return_abandons_exception` | Returning out of cleanup and abandoning a pending exception's ownership. | 228 |
| `missing_exception_resource` | Raising without the promised ownership. | 228 |
| `lost_frame`, `reraise_abandons_resource` | Propagating a call or re-raising while abandoning owned resources. | 228 |
| `unmatched`, `unhandled_reraise` | Leaving a possible payload unhandled, or treating a clause as protected by its own catch. | 19 |
| `stale_handler_state` | Recovering with the pre-call state instead of the exceptional state. | 19 |
| `ghost_raise`, `atomic_raise` | Raising in a non-stateful computation. | 228 |
| `escaping_cleanup` | Replacing a pending exit by an exception escaping `defer`. | 19 |
| `escaped_local_permission` | Exporting half a local's permission while also claiming to reclaim it. | 19 |
| `return_abandons_frame` | Using ordinary return inside a try to hide lost ownership behind an impossible normal continuation. | 228 |
| `exn_known_cases_are_not_exhaustive` | Treating the example constructors as exhaustive for an arbitrary value of extensible type `exn`. | 19 |

These are seventeen expected failures, not admitted programs. Both direct
raises and automatically propagated calls must satisfy the ownership checks.

