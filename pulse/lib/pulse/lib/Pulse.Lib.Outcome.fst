module Pulse.Lib.Outcome

(* The checker ABI for native Pulse exceptions. A function with a raises clause
   has type stt[_div] (native_outcome exn a) pre (fun v -> exit_post q r v) and
   returns Normal/Raised as ordinary data; see doc/ref/pulse_exceptions.md.
   The verified effect libraries (Pulse.Lib.Effects.Rules) reuse these
   definitions, so their two-exit contracts are compatible with native code. *)

open Pulse.Lib.Core

type outcome (exn a:Type0) =
  | Normal : value:a -> outcome exn a
  | Raised : payload:exn -> outcome exn a

// Reserved: native raises contracts retain this transparent alias in their
// result type. Values of type outcome (or of a user alias) are ordinary data.
type native_outcome (exn a:Type0) = outcome exn a

// The two exits transfer different resources. In particular, an impossible
// exceptional exit is pure False, not emp.
[@@pulse_unfold]
let exit_post (#exn #a:Type0) (q:a -> slprop) (r:exn -> slprop)
  (v:outcome exn a) : slprop =
  match v with
  | Normal x -> q x
  | Raised e -> r e
