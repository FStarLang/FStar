module Pulse.Lib.Outcome

(* The checker ABI for native Pulse exceptions. A function with a raises clause
   has type stt_raises exn a pre q r (or stt_div_raises), which the checker
   reads back as the computation type C_ST_Exn (or C_STDiv_Exn). These
   definitions unfold to stt[_div] (outcome exn a) pre (exit_post q r): at
   runtime the function returns Normal/Raised as ordinary data; see
   doc/ref/pulse_exceptions.md. The verified effect libraries
   (Pulse.Lib.Effects.Rules) reuse outcome and exit_post, so their two-exit
   contracts are compatible with native code. *)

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

// Marks the heads below. The checker's head normalization (hnf_lax) does not
// unfold definitions with this attribute, so that it preserves them for
// readback as exception computation types.
let exn_comp_head : unit = ()

// Two-exit computation types. The checker recognizes these heads, so they are
// deliberately not unfold: a type spelled as their unfolding is an ordinary
// outcome-valued stt, whose callers receive the outcome as data.
[@@exn_comp_head]
let stt_raises (exn a:Type0) (pre:slprop) (q:a -> slprop) (r:exn -> slprop) =
  stt (outcome exn a) pre (fun v -> exit_post q r v)

[@@exn_comp_head]
let stt_div_raises (exn a:Type0) (pre:slprop) (q:a -> slprop) (r:exn -> slprop) =
  stt_div (outcome exn a) pre (fun v -> exit_post q r v)
