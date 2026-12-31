module ReifyPrimitiveExtraction

let repr (a:Type) : Type = a
let return (a:Type) (x:a) : repr a = x
let bind (a b:Type) (m:repr a) (k:a -> repr b) : repr b = k m
let lift (a:Type) (f:unit -> Tot a) : repr a = f ()

[@@primitive_extraction]
reifiable effect { M with { repr; return; bind } }
sub_effect Tot ~> M = lift

let rec loop (u:unit) : M False = loop u

(* `reify` would be GTot here, but `loop` does not terminate. *)
[@@expect_failure [49]]
let bad () : Lemma False = let x : False = reify (loop ()) in x

[@@primitive_extraction]
total reifiable effect { N with { repr; return; bind } }
sub_effect Tot ~> N = lift

let one () : N int = 1
let ok () : GTot int = reify (one ())

(* A lift cannot mix the two representations either: extraction would pass the
   native result of an [N] computation to a lift that expects its [repr], or use
   the [repr] of a [P] computation as a native result. *)
total reifiable effect { P with { repr; return; bind } }
let lift_repr (a:Type) (m:repr a) : repr a = m

[@@expect_failure [187]]
sub_effect N ~> P = lift_repr

[@@expect_failure [187]]
sub_effect P ~> N = lift_repr

[@@primitive_extraction]
total reifiable effect { N' with { repr; return; bind } }
sub_effect N ~> N' = lift_repr
