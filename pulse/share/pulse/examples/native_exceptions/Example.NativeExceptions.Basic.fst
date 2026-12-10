module Example.NativeExceptions.Basic
#lang-pulse

(* Native exception scenarios. These use raises/raise/try/catch directly,
   without constructing effect trees. Custard extraction is a separate stage. *)

open Pulse.Lib.Pervasives
module R = Pulse.Lib.Reference
module O = Pulse.Lib.Outcome
module B = Pulse.Lib.Box

// An abortive function has an impossible normal postcondition and transfers
// the exact payload fact on its exceptional exit.
divergent fn raise_code (code:nat)
  returns x:int
  ensures is_unreachable
  raises (fun (e:nat) -> pure (e == code))
{
  raise code
}

// A function that is semantically guaranteed to not raise
// need not be marked as raising
fn no_raise (b:bool)
requires pure b
ensures emp
{
  if b {
    ()
  }
  else {
    raise 1
  }
}

// The call is automatically split into normal and exceptional continuations.
// Only payload 1 is possible, so the implicit unmatched branch is unreachable.
divergent fn catch_code ()
  returns x:int
  ensures pure (x == 7)
{
  try
    returns x:int
    ensures pure (x == 7)
    raises (fun (e:nat) -> pure (e == 1))
  {
    raise_code 1
  }
  catch {
    1 -> { 7 }
  }
}

// Each exception constructor carries ownership of the updated cell. The
// exceptional contract is a resource protocol, not just a set of names.
type failure = | First | Second

[@@pulse_unfold]
let failed (r:ref int) (e:failure) =
  R.pts_to r (match e with First -> 1 | Second -> 2)

// A local scope is crossed by the exceptional exit. Its temporary is reclaimed
// automatically, while the caller-owned cell is transferred through failed.
divergent fn update_and_raise (r:ref int) (second:bool)
  requires R.pts_to r 0
  returns x:int
  ensures is_unreachable
  raises (failed r)
{
  let mut temporary = 10;
  temporary := 11;
  if (second) {
    r := 2;
    raise Second
  } else {
    r := 1;
    raise First
  }
}

// Only First is handled. Second is forwarded, and the outer raises contract
// excludes First using a payload fact. No satisfiability test on slprops occurs.
divergent
fn partial (r:ref int) (second:bool)
  requires R.pts_to r 0
  returns x:int
  ensures R.pts_to r 3 ** pure (x == 30)
  raises (fun (e:failure) -> failed r e ** pure (e == Second))
{
  try
    returns x:int
    ensures R.pts_to r 3 ** pure (x == 30)
    raises (failed r)
  {
    update_and_raise r second
  }
  catch {
    First -> { r := 3; 30 }
  }
}

// A caught First is re-raised after changing its owned state. The inner catch
// must not intercept its own clause's exception. The outer handler receives 4,
// not the original throwing state 1, and the inner local has already gone away.
fn reraised (r:ref int)
  requires R.pts_to r 0
  returns x:int
  ensures R.pts_to r 5 ** pure (x == 50)
{
  try
    returns x:int
    ensures R.pts_to r 5 ** pure (x == 50)
    raises (fun (e:failure) -> R.pts_to r 4 ** pure (e == First))
  {
    try
      returns x:int
      ensures R.pts_to r 5 ** pure (x == 50)
      raises (fun (e:failure) -> R.pts_to r 1 ** pure (e == First))
    {
      let mut temporary = 10;
      r := 1;
      raise First
    }
    catch {
      First -> { r := 4; raise First }
    }
  }
  catch {
    First -> { r := 5; 50 }
  }
}

// A handler inside the local's scope retains access to it. Only the eventual
// function exit reclaims that cell.
fn handler_inside_scope ()
  returns x:int
  ensures pure (x == 12)
{
  let mut local = 0;
  try
    returns x:int
    ensures R.pts_to local 12 ** pure (x == 12)
    raises (fun (e:nat) -> R.pts_to local 11 ** pure (e == 1))
  {
    local := 11;
    raise 1
  }
  catch {
    1 -> { local := 12; !local }
  }
}

// Both exits of a call are framed with other |-> 17. Second still propagates,
// so preserving that unrelated cell cannot rely on a handler running.
divergent fn framed_call (r other:ref int) (second:bool)
  requires R.pts_to r 0 ** R.pts_to other 17
  returns x:int
  ensures R.pts_to r 3 ** R.pts_to other 17 ** pure (x == 30)
  raises (fun (e:failure) ->
    failed r e ** R.pts_to other 17 ** pure (e == Second))
{
  partial r second
}

// Normal completion and throwing are independent of divergence. The payload
// and return facts identify exactly which branch ran.
fn maybe_value (b:bool)
  returns x:int
  ensures pure (not b /\ x == 7)
  raises (fun (e:nat) -> pure (b /\ e == 1))
{
  if (b) { raise 1 } else { 7 }
}

// A try expression can initialize a local binding; its ordinary continuation
// runs after either normal completion or recovery.
fn catch_then_continue (b:bool)
  returns x:int
  ensures pure (x == (if b then 43 else 8))
{
  let result = try
    returns x:int
    ensures pure (x == (if b then 42 else 7))
    raises (fun (e:nat) -> pure (b /\ e == 1))
  {
    maybe_value b
  }
  catch {
    1 -> { 42 }
  };
  result + 1
}

// Higher-order native computation types carry the same two exits as declared
// functions. Calling action must propagate its exception, not return an outcome
// value to the user-written continuation.
fn invoke
  (action:fn (b:bool)
    returns x:int
    ensures pure (not b /\ x == 7)
    raises (fun (e:nat) -> pure (b /\ e == 1)))
  (b:bool)
  returns x:int
  ensures pure (not b /\ x == 7)
  raises (fun (e:nat) -> pure (b /\ e == 1))
{
  action b
}

// Nonraising cleanup runs on exceptional exit and consumes real heap ownership.
// The box is not a scoped local and would leak without the defer.
divergent fn deferred_free ()
  returns x:int
  ensures is_unreachable
  raises (fun (e:nat) -> pure (e == 1))
{
  let box = B.alloc 0;
  defer (B.pts_to box 0) { B.free box };
  raise 1
}

// Cleanup may raise and handle exceptions internally; only an escaping raise is
// prohibited. This is not a restriction on re-raising in ordinary catch clauses.
divergent fn cleanup_handles_locally ()
  returns x:int
  ensures is_unreachable
  raises (fun (e:nat) -> pure (e == 1))
{
  let box = B.alloc 0;
  defer (B.pts_to box 0) {
    try
      ensures B.pts_to box 0
      raises (fun (e:nat) -> B.pts_to box 0 ** pure (e == 2))
    { raise 2 }
    catch { 2 -> { () } };
    B.free box
  };
  raise 1
}

// A break targeting a loop inside cleanup is local control flow, not an escape
// from cleanup. It leaves the pending exception and its ownership unchanged.
divergent fn cleanup_local_loop ()
  raises (fun (e:nat) -> pure (e == 1))
{
  defer emp {
    while (true)
      invariant emp
      ensures True
    { break };
  };
  raise 1
}

// Exceptional control crosses a loop without having to establish another
// iteration's invariant. Ownership of r moves to the enclosing raises contract.
divergent fn loop_exit (r:ref int)
  requires R.pts_to r 0
  ensures R.pts_to r 0 ** is_unreachable
  raises (fun (e:nat) -> R.pts_to r 1 ** pure (e == 1))
{
  while (true)
    invariant R.pts_to r 0
  {
    r := 1;
    raise 1
  }
}

// The ordinary continuation receives an int, not the internal outcome. It is
// skipped on the exceptional path, preserving the callee's payload facts.
fn increment_result (b:bool)
  returns x:int
  ensures pure (not b /\ x == 8)
  raises (fun (e:nat) -> pure (b /\ e == 1))
{
  let x = maybe_value b;
  x + 1
}

// A native call needs no handler when its instantiated exceptional post is
// impossible. The result still reaches the ordinary continuation as an int.
fn known_normal ()
  returns x:int
  ensures pure (x == 8)
{
  let x = maybe_value false;
  x + 1
}

// Raw outcomes are data, even inside a native exception scope. This
// distinction lets the verified effect libraries, whose rules return raw
// outcomes, remain usable as ordinary libraries from native code.
fn raw_raise (code:nat)
  returns v:O.outcome nat int
  ensures O.exit_post (fun _ -> emp) (fun _ -> emp) v
{
  O.Raised #nat #int code
}

// Calling raw_raise inside a raises function yields its outcome as a value to
// match on; its Raised result does not propagate to this function's exit.
fn raw_outcome ()
  returns x:int
  ensures pure (x == 9)
  raises (fun (_:nat) -> is_unreachable)
{
  let v = raw_raise 1;
  match v {
    O.Normal _ -> { 9 }
    O.Raised _ -> { 9 }
  }
}

// A handler may replace the caught exception as well as update its resources.
// This catch translates either failure constructor to Second.
divergent fn translate (r:ref int)
  requires R.pts_to r 0
  returns x:int
  ensures is_unreachable
  raises (fun (e:failure) -> R.pts_to r 4 ** pure (e == Second))
{
  try
    returns x:int
    ensures is_unreachable
    raises (failed r)
  { update_and_raise r false }
  catch { _ -> { r := 4; raise Second } }
}

// Recursive calls use the declared exceptional contract just like other calls.
divergent fn rec countdown (n:nat)
  returns x:int
  ensures is_unreachable
  raises (fun (e:nat) -> pure (e == 0))
{
  if (n = 0) { raise 0 }
  else { countdown (n - 1) }
}

// The write after raise is unreachable. The handler gets ownership at 1,
// irrespective of the normal postcondition of the abandoned continuation.
fn skipped_write (r:ref int)
  requires R.pts_to r 0
  ensures R.pts_to r 99
  raises (fun (e:nat) -> R.pts_to r 1 ** pure (e == 1))
{
  r := 1;
  raise 1;
  r := 99;
}

// A stateful payload expression is evaluated before transferring control.
fn raise_read (r:ref nat)
  requires R.pts_to r 7
  ensures is_unreachable
  raises (fun (e:nat) -> R.pts_to r 7 ** pure (e == 7))
{
  raise (!r)
}

// The existing return label remains a normal exit inside a raises function.
fn early_return (b:bool)
  returns x:int
  ensures pure (b /\ x == 7)
  raises (fun (e:nat) -> pure (not b /\ e == 1))
{
  if (b) { return 7 }
  else { raise 1 }
}

// A local function gets its own exception scope; calling it propagates through
// its declared contract rather than jumping across a function boundary.
fn locally_defined (b:bool)
  returns x:int
  ensures pure (not b /\ x == 7)
  raises (fun (e:nat) -> pure (b /\ e == 1))
{
  fn local (b:bool)
    returns x:int
    ensures pure (not b /\ x == 7)
    raises (fun (e:nat) -> pure (b /\ e == 1))
    {
      if (b) { raise 1 }
    else { 7 }
  };
  local b
}

// These independently declared constructors extend the shared exn type. Their
// payloads have different types, but every raises contract below is exn -> slprop.
exception BadRequest of nat
exception ConnectionLost of string

// Exception declarations do not generate the C? discriminators of closed
// datatypes. An explicit match describes the handled part of the open exn type.
let is_bad_request (e:exn) : bool =
  match e with BadRequest _ -> true | _ -> false

// Accept an arbitrary exception value, including constructors unknown here.
// Raising transfers the updated caller-owned cell and reclaims the temporary.
fn exn_raise (r:ref int) (error:exn)
  requires R.pts_to r 0
  returns x:int
  ensures is_unreachable
  raises (fun (e:exn) -> R.pts_to r 1 ** pure (e == error))
{
  let mut temporary = 10;
  temporary := 11;
  r := 1;
  raise error
}

// Recover only BadRequest, using its payload as the new state and result.
// Every other constructor is forwarded unchanged with ownership at 1. This
// contract does not enumerate, or assume a closed set of, other exceptions.
fn exn_recover_request (r:ref int) (error:exn)
  requires R.pts_to r 0
  returns x:int
  ensures R.pts_to r x **
    pure (match error with BadRequest code -> x == code + 1 | _ -> False)
  raises (fun (e:exn) ->
    R.pts_to r 1 ** pure (e == error /\ not (is_bad_request e)))
{
  try
    returns x:int
    ensures R.pts_to r x **
      pure (match error with BadRequest code -> x == code + 1 | _ -> False)
    raises (fun (e:exn) -> R.pts_to r 1 ** pure (e == error))
  { exn_raise r error }
  catch {
    BadRequest code -> { r := code + 1; code + 1 }
  }
}

// The inner handler recovers BadRequest 4; the outer one recovers ConnectionLost
// "database". Different payload shapes need no embedding: both values are exn.
// Their contracts exclude every other constructor, making the final fallback
// unreachable despite exn itself being extensible.
fn exn_nested (r:ref int) (offline:bool)
  requires R.pts_to r 0
  returns x:int
  ensures R.pts_to r x ** pure (x == (if offline then 42 else 5))
{
  try
    returns x:int
    ensures R.pts_to r x ** pure (x == (if offline then 42 else 5))
    raises (fun (e:exn) ->
      R.pts_to r 1 ** pure (offline /\ e == ConnectionLost "database"))
  {
    exn_recover_request r
      (if offline then ConnectionLost "database" else BadRequest 4)
  }
  catch {
    ConnectionLost endpoint -> {
      assert pure (endpoint == "database");
      r := 42;
      42
    }
  }
}

// Re-raise the same exception and payload after changing the owned state.
// The outer handler gets state 2, not the original throwing state 1; the inner
// handler must not catch its own re-raise. No payload-type conversion is involved.
fn exn_reraised (r:ref int)
  requires R.pts_to r 0
  returns x:int
  ensures R.pts_to r 3 ** pure (x == 42)
{
  try
    returns x:int
    ensures R.pts_to r 3 ** pure (x == 42)
    raises (fun (e:exn) ->
      R.pts_to r 2 ** pure (e == ConnectionLost "database"))
  {
    try
      returns x:int
      ensures R.pts_to r 3 ** pure (x == 42)
      raises (fun (e:exn) ->
        R.pts_to r 1 ** pure (e == ConnectionLost "database"))
    { exn_raise r (ConnectionLost "database") }
    catch {
      ConnectionLost endpoint -> {
        r := 2;
        raise (ConnectionLost endpoint)
      }
    }
  }
  catch {
    ConnectionLost endpoint -> {
      assert pure (endpoint == "database");
      r := 3;
      42
    }
  }
}

// Extend exn after defining the selective handler: its forwarding contract
// already covers this new constructor without changing or wrapping its payload.
exception RetryLater of nat

// The earlier BadRequest handler forwards RetryLater 9, even though both carry
// a nat. Constructor identity determines which clause runs, not payload type.
fn exn_later_extension (r:ref int)
  requires R.pts_to r 0
  returns x:int
  ensures R.pts_to r 9 ** pure (x == 9)
{
  try
    returns x:int
    ensures R.pts_to r 9 ** pure (x == 9)
    raises (fun (e:exn) -> R.pts_to r 1 ** pure (e == RetryLater 9))
  { exn_recover_request r (RetryLater 9) }
  catch {
    RetryLater delay -> { r := delay; delay }
  }
}

// A raise must transfer everything it owns to the destination. Here s |-> 1
// is in the context at the raise but not in the try's raises contract, so it
// would be stranded in the abandoned continuation; this is rejected.
[@@expect_failure [228]] //frame capture
//- Leftover resources: R.pts_to s 1
//- Did you forget to free these resources?
fn test_frame_capture (r s:ref int)
requires r |-> 0
requires s |-> 1
ensures r |-> 1
ensures s |-> 2
{
  try
    ensures r |-> 17
    raises (fun (_:unit) -> r |-> 1)
  {
    r := 1;
    raise ()
  }
  catch {
    _ -> {
      r := 1;
      s := 2;
    }
  }
}

// The accepted counterpart: the raises contract carries s |-> 1 to the
// handler, which then owns it. The write after the raise is unreachable.
fn test_frame_capture_ok (r s:ref int)
requires r |-> 0
requires s |-> 1
ensures r |-> 1
ensures s |-> 2
{
  try
    ensures r |-> 1 ** s |-> 2
    raises (fun (_:unit) -> r |-> 1 ** s |-> 1)
  {
    r := 1;
    raise ();
    s := 17;
  }
  catch {
    _ -> {
      r := 1;
      s := 2
    }
  }
}

// The unfolding of stt_raises is an ordinary outcome-valued computation: its
// result is data, not split into two exits.
fn raw_outcome_as_data
  (f: unit -> stt (O.outcome int unit) emp
        (fun v -> O.exit_post (fun (_:unit) -> emp) (fun (_:int) -> emp) v))
  returns b:bool
{
  let v = f ();
  match v {
    O.Normal _ -> { true }
    O.Raised _ -> { false }
  }
}

// A type abbreviation for stt_raises still denotes a raising computation.
let thrower = unit -> O.stt_raises int unit emp (fun _ -> emp) (fun _ -> emp)

// A call through the abbreviation is split into two exits, so the try's
// handler catches f's exception. Rejected.native_via_abbrev is the negative
// counterpart, with no handler.
fn call_thrower (f:thrower)
{
  try
    raises (fun (_:int) -> emp)
  {
    f ()
  }
  catch {
    _ -> { () }
  }
}

// A literal catch clause handles 1; the implicit forwarding branch sends the
// other payload to the function's raises clause, knowing it is not 1. The
// accepted counterpart of Rejected.partial_literal_catch.
fn test_partial_catch_1 (b:bool)
ensures emp
raises (fun (x:int) -> pure (x == 2))
{
  try
    raises (fun (x:int) -> pure (x == 1 \/ x == 2))
  {
    if b { raise 1 } else { raise 2 }
  }
  catch {
    1 -> { () }
  }
}

// The inner handler catches 1; the payload 2 is forwarded implicitly to the
// lexically enclosing try, which catches it, so the function needs no raises
// clause. Cf. exn_nested, where the inner try is in a called function.
fn test_nested_partial_catch_2 (b:bool)
ensures emp
{
  try
   raises (fun (x:int) -> pure (x == 2))
   {
      try
        raises (fun (x:int) -> pure (x == 1 \/ x == 2))
      {
        if b { raise 1 } else { raise 2 }
      }
      catch {
        1 -> { () }
      }
   }
   catch {
    2 -> { () }
   }
}