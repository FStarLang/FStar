module Bug5097.Client

(* The embedded values in Bug5097.Issues must stay distinct when they are read
   back from its checked file. *)

open Bug5097.Issues

let same () : Lemma (i1 == i1) = ()

[@@expect_failure [19]]
let distinct () : Lemma (i1 == i2) = ()
