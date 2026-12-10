# Native exception clients

These examples use the Pulse checker's native exception support directly:
`raises` clauses, `raise`, `try`/`catch`, and `defer`. They depend only on
[`Pulse.Lib.Outcome`](../../../../lib/pulse/lib/Pulse.Lib.Outcome.fst)
(`outcome`, `exit_post`, `stt_raises`, `stt_div_raises`), not on the verified effect
libraries in [`lib/pulse/lib/effects`](../../../../lib/pulse/lib/effects/README.md),
whose clients are in [`../effects`](../effects/README.md). The design is
documented in [`doc/ref/pulse_exceptions.md`](../../../../../doc/ref/pulse_exceptions.md).

Extraction of native exceptions is not yet supported. The checker marks every
function that uses them with `FStar.ExtractAs.extraction_error`, so extraction
fails with a diagnostic, on every backend and also from checked files, instead
of producing code without the exception semantics. That marking only sees a
function's own `raise`, `try` and exception scopes, so Custard also refuses any
definition whose extraction meets a raising function type (`stt_raises`,
`stt_div_raises`): a caller of a raising function, even one whose exceptional
branch the checker proved unreachable, a raising callback parameter, or a
raising function passed as data.

## File map

| File | What to look for |
| --- | --- |
| [`Example.NativeExceptions.Basic.fst`](Example.NativeExceptions.Basic.fst) | Native raises contracts, partial catches, re-raising, exact state transfers, framing, local reclamation, cleanup, loops, recursion, and higher-order calls. |
| [`Example.NativeExceptions.Rejected.fst`](Example.NativeExceptions.Rejected.fst) | Expected rejections for lost ownership, unhandled calls, incomplete handlers, escaping cleanup, invalid local reclamation, ghost/atomic raises and trys, payload typing, and calls through F* arrow types. |
| [`Example.NativeExceptions.Stress.fst`](Example.NativeExceptions.Stress.fst) | Nested cleanup with loop/handler exits, deep and repeated unwinding, managed record/list payloads, capturing callbacks, and exception-name collisions. |
| [`Example.NativeExceptions.Boundary.fsti`](Example.NativeExceptions.Boundary.fsti), [`.fst`](Example.NativeExceptions.Boundary.fst) | A separately checked native interface with a polymorphic raising function and a stateful native callback. |
| [`Example.NativeExceptions.NoExtract.fst`](Example.NativeExceptions.NoExtract.fst) | The `pulse.noextract` debugging option does not bypass the extraction refusal. |
| [`Example.NativeExceptions.Callers.fst`](Example.NativeExceptions.Callers.fst) | Callers of raising functions with no exception node of their own are refused too; ordinary code beside them extracts to OCaml and C. |
| [`Makefile`](Makefile) | Verifies all modules and checks that extraction is refused. |

## Building

`make` verifies every module. `make check-extraction-refused` (part of
`make all`) checks that native exception entry points fail extraction to OCaml
and C with the intended diagnostic, from source and from checked files, and
that ordinary functions beside them, including one returning raw `outcome`
data, still extract.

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
| `no_raise` | A raise with no destination is accepted when its branch is unreachable, so the function needs no `raises` clause. |
| `failure`, `failed`, `update_and_raise` | A payload-indexed ownership protocol, state update, and reclamation of an exited local scope. |
| `partial`, `framed_call` | Only `Second` escapes, with its resources and an unrelated framed cell preserved. |
| `reraised`, `translate` | Clauses execute outside their own catch; they can change owned state and re-raise or replace the payload. |
| `handler_inside_scope` | A catch still inside a local's scope can read and update it. |
| `test_partial_catch_1`, `test_nested_partial_catch_2` | A literal catch clause forwards the remaining payload to the function's `raises` clause, or to a lexically enclosing try. |
| `test_frame_capture`, `test_frame_capture_ok` | A raise must carry other owned state to the handler through the `raises` contract; the first (an `expect_failure`) leaves it behind. |
| `maybe_value`, `catch_then_continue`, `increment_result`, `known_normal` | Precise normal/exceptional branch facts, try as an initializer, native call sequencing, and elimination of an impossible exceptional exit without a handler. |
| `invoke`, `locally_defined`, `countdown` | Higher-order, local, and recursive native functions retain their exceptional contracts. |
| `raw_raise`, `raw_outcome`, `raw_outcome_as_data` | Raw semantic outcomes, including the unfolding of `stt_raises`, remain explicit data rather than being mistaken for native control effects. |
| `thrower`, `call_thrower` | A call through a type abbreviation for `stt_raises` is still split into two exits. |
| `deferred_free`, `cleanup_handles_locally`, `cleanup_local_loop` | Nonraising cleanup frees real heap ownership, and cleanup may use internally contained catches and loop exits. |
| `loop_exit`, `skipped_write`, `raise_read`, `early_return` | Propagation across loops, unreachable continuation code, stateful payload evaluation, and ordinary early return in a native function. |

See [`doc/ref/pulse_exceptions.md`](../../../../../doc/ref/pulse_exceptions.md) for
the exception computation types and current restrictions.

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
| `ignored_exception`, `ignored_interface_exception`, `ignore_raising_result`, `cleanup_call_escapes` | Ignoring a native call result to swallow an exception: for a callee in another module, behind a separately checked interface, or in the same module, and across a cleanup boundary. | 19 |
| `native_via_fstar_arrow`, `native_via_abbrev` | The same, for a call through an F* arrow type or a type abbreviation for `stt_raises`. | 19 |
| `captured_exception_exit` | Capturing an enclosing function's exception exit in a local function. | 19 |
| `catch_is_not_termination` | Claiming termination just because a potentially divergent call's exceptions are caught, including under defer. | 228 |
| `cleanup_return_abandons_exception` | Returning out of cleanup and abandoning a pending exception's ownership. | 228 |
| `missing_exception_resource` | Raising without the promised ownership. | 228 |
| `lost_frame`, `reraise_abandons_resource` | Propagating a call or re-raising while abandoning owned resources. | 228 |
| `unmatched`, `unhandled_reraise` | Leaving a possible payload unhandled, or treating a clause as protected by its own catch. | 19 |
| `stale_handler_state` | Recovering with the pre-call state instead of the exceptional state. | 19 |
| `ghost_raise`, `atomic_raise`, `ghost_try`, `atomic_try` | Raising or catching in ghost or atomic code. | 228 |
| `raise_in_invariant` | Raising inside an invariant body, which is an atomic closure. | 228 |
| `escaping_cleanup` | Replacing a pending exit by an exception escaping `defer`. | 19 |
| `cleanup_continue_escapes`, `cleanup_break_escapes` | Continuing or breaking from cleanup to a surrounding loop. | 228 |
| `escaped_local_permission` | Exporting half a local's permission while also claiming to reclaim it. | 19 |
| `return_abandons_frame` | Using ordinary return inside a try to hide lost ownership behind an impossible normal continuation. | 228 |
| `exn_known_cases_are_not_exhaustive` | Treating the example constructors as exhaustive for an arbitrary value of extensible type `exn`. | 19 |
| `payload_refinement`, `partial_literal_catch` | Raising a payload, or forwarding one past a literal catch clause, that the destination's exceptional post does not accept. | 19 |
| `innermost_destination_wins` | Raising an `int` past a try whose payload type is `bool`: the innermost destination is used regardless of payload type. | 189 |
| `large_payload` | A payload type outside `Type0`. | 189 |

Each is an `expect_failure` with the listed error code, not an admitted program.
Both direct raises and automatically propagated calls must satisfy the ownership
checks. Each definition in the sources is preceded by a comment stating the
property it checks.

