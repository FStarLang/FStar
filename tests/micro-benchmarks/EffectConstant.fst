module EffectConstant

(* `Effect` used to be encoded as `Type0`, which gave `Type0 : Type0`. *)
[@@expect_failure [19]]
let effect_is_not_type0 (x:Type0) : Lemma (requires x == Effect) (ensures False) = ()

let effect_eq (x:Type0) : Lemma (requires x == Effect) (ensures x == Effect) = ()
let effect_typing () : Lemma (has_type Effect Type0) = ()
