module ShadowedBinding

open FStar.Seq

// The expected bound mentions the inner ns, but i is bounded by the outer ns.
[@@expect_failure [19]]
let shadowed (ns:seq nat) (i:nat{i < length ns}) : nat =
  let f (ns:seq nat) : nat = index ns i in
  f ns

let unshadowed (ns:seq nat) (i:nat{i < length ns}) : nat =
  let f (other:seq nat) : nat = index ns i in
  f ns
