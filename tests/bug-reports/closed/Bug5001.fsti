module Bug5001

(* An interface naming itself is not a cycle through its implementation. *)
val x : int
val y : squash (Bug5001.x == Bug5001.x)
