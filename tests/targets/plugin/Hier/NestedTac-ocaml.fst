module Hier.NestedTac

open FStar.Tactics.V2

[@@plugin]
let prove_it () : Tac unit = trivial ()
