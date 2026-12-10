module Pulse.Lib.Outcome

(* Two-exit results for Pulse computations: a computation either completes
   normally with a value or exits with an exception payload, and each exit
   transfers its own resources. The verified effect libraries
   (Pulse.Lib.Effects.Rules) state their two-exit contracts with these
   definitions. *)

open Pulse.Lib.Core

type outcome (exn a:Type0) =
  | Normal : value:a -> outcome exn a
  | Raised : payload:exn -> outcome exn a

// The two exits transfer different resources. In particular, an impossible
// exceptional exit is is_unreachable, not emp.
[@@pulse_unfold]
let exit_post (#exn #a:Type0) (q:a -> slprop) (r:exn -> slprop)
  (v:outcome exn a) : slprop =
  match v with
  | Normal x -> q x
  | Raised e -> r e
