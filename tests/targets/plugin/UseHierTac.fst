module UseHierTac

open FStar.Tactics.V2

let _ = assert (1 + 1 == 2) by (Hier.NestedTac.prove_it ())
