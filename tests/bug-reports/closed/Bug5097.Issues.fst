module Bug5097.Issues

(* Definitions that contain embedded values, see Bug5097.Client. *)

open FStar.Issue
open FStar.Tactics.V2

let reduce () : Tac unit = norm [delta; zeta; iota; primops]; trefl ()

[@@postprocess_with reduce]
let i1 = mk_issue_doc "Error" [] None (Some 1) []

[@@postprocess_with reduce]
let i2 = mk_issue_doc "Error" [] None (Some 2) []
