module ReifyEncoding

(* When `reify e` has no precise SMT encoding, its symbol must still depend on
   the variables of `e`, including universe variables. *)

let repr (a:Type) : Type = a
let return (a:Type) (x:a) : repr a = x
let bind (a b:Type) (f:repr a) (g:a -> repr b) : repr b = g f
total reifiable effect { M with { repr; return; bind } }
let lift (a:Type) (f:unit -> Tot a) : repr a = f ()
sub_effect Tot ~> M = lift

let g (x:int) : M int = x
let p (x:int) : int = reify (g x)

[@@expect_failure [19]]
let p_const () = assert (p 1 == p 2)

let p_eq (x y:int) = assert (x == y ==> p x == p y)
