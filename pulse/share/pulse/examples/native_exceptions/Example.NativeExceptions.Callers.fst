module Example.NativeExceptions.Callers
#lang-pulse

(* Code that has no raise, try or exception scope of its own, but calls or
   mentions a raising function. When the callee's exceptional postcondition is
   is_unreachable the checker discharges the exceptional branch as unreachable, so
   the caller's body contains no native exception node; extraction must still
   refuse it, since a raising function is not implemented by any backend yet.
   See check-extraction-refused in the Makefile. *)

open Pulse.Lib.Pervasives
module O = Pulse.Lib.Outcome

assume val ext_raiser
  : unit -> O.stt_raises bool bool emp (fun x -> pure x) (fun _ -> is_unreachable)

// A direct call; the exceptional branch is unreachable, so this function has
// no exception node of its own.
fn calls_ext ()
  returns x:bool
  ensures pure x
{
  ext_raiser ()
}

// The result is unused: the call must not silently disappear.
fn ignores_ext ()
{
  let _ = ext_raiser ();
  ()
}

// A raising callback parameter, called without a handler.
fn takes_raiser
  (f: unit -> O.stt_raises bool bool emp (fun x -> pure x) (fun _ -> is_unreachable))
  returns x:bool
  ensures pure x
{
  f ()
}

// A raising function (itself marked extraction_error), used as data below.
fn raiser ()
  returns x:bool
  ensures pure x
  raises (fun (_:bool) -> emp)
{
  raise false
}

// An ordinary higher-order function, not specific to exceptions.
fn apply (#t:Type0) (#post:t -> slprop) (f: fn (_:unit) returns x:t ensures post x)
  returns x:t
  ensures post x
{
  f ()
}

// A raising function passed as data to an ordinary higher-order function.
fn raiser_as_data ()
  returns o:O.outcome bool bool
  ensures O.exit_post (fun (x:bool) -> pure x) (fun (_:bool) -> emp) o
{
  apply #(O.outcome bool bool) raiser
}

// Ordinary code in the same module still extracts, to OCaml and C.
fn plain (b:bool)
  returns c:bool
{
  not b
}
