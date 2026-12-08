module Example.NativeExceptions.Extraction
#lang-pulse

open Pulse.Lib.Pervasives
module O = Pulse.Lib.Outcome

// The callee is assumed, not a Pulse body discoverable by extraction. Raising
// functions return outcome data at the boundary, so a caller with no scope or
// raise of its own is ordinary code: it matches the result, and its Raised
// branch is unreachable. Unlike the entries below, it extracts to standalone C.
assume val native_normal : unit -> O.stt_raises bool bool emp
  (fun x -> pure x) (fun _ -> pure False)

fn implicit_call ()
  returns x:bool
  ensures pure x
{
  native_normal ()
}

// A scope without a raise needs no host exception: it returns Normal data and
// also extracts to standalone C.
fn normal_scope ()
  returns x:bool
  ensures pure x
  raises (fun (_:bool) -> pure False)
{
  true
}

// No native result marker remains in this function's public signature. Its
// checked handler still requires an exception-capable extraction backend.
fn handled_bool (b:bool)
  returns x:bool
  ensures pure (x == b)
{
  try
    returns x:bool
    ensures pure (x == b)
    raises (fun (e:bool) -> pure (e == b))
  { if (b) { raise b } else { b } }
  catch { value -> { value } }
}

// Raw outcomes and ordinary early returns are still supported. Keep this in
// the same module as rejected entries to check demand-driven extraction.
fn raw_outcome (b:bool)
  returns x:O.outcome bool bool
  ensures pure (x == (if b then O.Raised true else O.Normal true))
{
  if (b) { return O.Raised true }
  else { O.Normal true }
}