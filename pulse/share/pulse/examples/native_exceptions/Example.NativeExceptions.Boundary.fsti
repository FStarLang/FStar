module Example.NativeExceptions.Boundary
#lang-pulse

open Pulse.Lib.Pervasives
module R = Pulse.Lib.Reference

(* A raising interface checked separately from its clients (Stress, and
   Rejected.ignored_interface_exception): callers see only these
   declarations, so the two-exit contracts must survive in the interface. *)

// A record payload with managed fields.
noeq type payload = { message:string; values:list int }

// A polymorphic raising function: the payload type is the type parameter.
fn choose (#a:Type0) (value:a) (fail:bool)
  returns result:a
  ensures pure (not fail /\ result == value)
  raises (fun (e:a) -> pure (fail /\ e == value))

// A monomorphic instance of choose at the record payload type.
fn deliver (value:payload) (fail:bool)
  returns result:payload
  ensures pure (not fail /\ result == value)
  raises (fun (e:payload) -> pure (fail /\ e == value))

// A raising callback parameter; ownership of r moves through the callback's
// raises contract to the caller's.
fn invoke (r:ref int) (value:payload)
  (action:fn () requires R.pts_to r 0
    returns result:int ensures is_unreachable
    raises (fun (e:payload) -> R.pts_to r 1 ** pure (e == value)))
  requires R.pts_to r 0
  returns result:int
  ensures is_unreachable
  raises (fun (e:payload) -> R.pts_to r 1 ** pure (e == value))
