module TopLevelIndexedEffects

/// See the definition of top_level_effect in FStar.Pervasives.fsti

//
// Defining an identity effect
//

type repr (a:Type) = a
let return (a:Type) (x:a) : repr a = x
let bind (a b:Type) (f:repr a) (g:a -> repr b) : repr b = g f

effect { M with {repr; return; bind} }

let lift_PURE_M (a:Type) (f:unit -> a) : repr a = f ()

sub_effect Tot ~> M = lift_PURE_M

assume val f (_:unit) : M int


//
// If we try to use this effect at the top-level, F* complains
//

#push-options "--warn_error -272" //Warning_TopLevelEffect
[@@ expect_failure]
let n : int = f ()
#pop-options

//
// We define an identical effect N,
//   but with a top-level effect attribute
//

[@@ top_level_effect]
effect { N with {repr; return; bind} }

sub_effect Tot ~> N = lift_PURE_M

//
// And now F* lets the effect go through at the top-level
//

assume val g (_:unit) : N int

let n : int = g ()

//
// But the computation may diverge, so its type must be inhabited
//

let unit_repr (a:Type) : Type = unit
let unit_return (a:Type) (x:a) : unit_repr a = ()
let unit_bind (a b:Type) (f:unit_repr a) (g:a -> unit_repr b) : unit_repr b = ()

[@@ top_level_effect]
effect { L with {repr=unit_repr; return=unit_return; bind=unit_bind} }

let lift_DIV_L (a:Type) (f:unit -> Dv a) : unit_repr a = ()
sub_effect Div ~> L = lift_DIV_L

let rec loop () : Dv (squash False) = loop ()
let mk () : L (squash False) = loop ()

[@@ expect_failure [19]]
let pf : squash False = mk ()

//
// But an erasable effect cannot be used at the top-level, even with the
// attribute: extraction erases the computation, so x would not be 5
//

let erepr (a:Type) : Type = unit
let ereturn (a:Type) (x:a) : erepr a = ()
let ebind (a b:Type) (f:erepr a) (g:a -> erepr b) : erepr b = ()

[@@ erasable; top_level_effect]
total effect { E with {repr = erepr; return = ereturn; bind = ebind} }

let lift_PURE_E (a:Type) (f:unit -> a) : erepr a = ()

sub_effect Tot ~> E = lift_PURE_E

let five (_:unit) : E (y:int{y == 5}) = 5

[@@ expect_failure [187]]
let x = five ()

// Inside an E computation, it is fine
let six (_:unit) : E (y:int{y == 6}) = five () + 1
