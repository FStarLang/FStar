module TacExternArm
open FStar.Tactics.V2

(* [Tac] externals, as in the compiler's tactic primitives.  A [Tac] external
   is declared at its representation, taking the proofstate, so a call
   applied to it is the whole call (and a [unit] one is not [ignore]d as an
   over-application returning a closure); and in a [match] whose one arm is
   such a call at any type, the arms still join. *)

assume val dump_it : string -> Tac unit

assume val boom : #a:Type -> string -> Tac a

let go (n:int) : Tac int =
  dump_it "a";
  dump_it "b";
  n + 1

let pick (c:bool) (n:int) : Tac int =
  let r = (match c with
  | true -> boom "x"
  | false -> n + 1) in
  r + 1
