module NBEReify
open FStar.Tactics.V2

(* NBE must reify a computation through its effect's lift and bind, as the
   normalizer does, rather than computing its direct-style value. *)

let wr (a:Type) : Type = a & bool
let wr_return (a:Type) (x:a) : wr a = (x, false)
let wr_bind (a:Type) (b:Type) (m:wr a) (f: a -> wr b) : wr b =
  let (x, p) = m in let (y, q) = f x in (y, p || q)

total reifiable reflectable
effect { M with { repr = wr; return = wr_return; bind = wr_bind } }
let lift_tot_m (a:Type) (f: unit -> Tot a) : wr a = (f (), false)
sub_effect Tot ~> M = lift_tot_m

let h (u:unit) : M (int & bool) = (1, true)
let tell () : M unit = M?.reflect ((), true)
let g (u:unit) : M int = let x = h () in tell (); if snd x then fst x + 1 else 0
let k (b:bool) : M int = match b with | true -> tell (); 3 | false -> 4

(* reify (h ()) is ((1, true), false), not the value (1, true) of h (). *)
[@@expect_failure [228]]
let wrong () =
  assert (snd (reify (h ())) == true)
    by (norm [nbe; reify_; delta; zeta; iota; primops]; trefl ())

let lift () =
  assert (reify (h ()) == ((1, true), false))
    by (norm [nbe; reify_; delta; zeta; iota; primops]; trefl ())

let bind () =
  assert (reify (g ()) == (2, true))
    by (norm [nbe; reify_; delta; zeta; iota; primops]; trefl ())

let matches () =
  assert (reify (k true) == (3, true) /\ reify (k false) == (4, false))
    by (norm [nbe; reify_; delta; zeta; iota; primops]; split (); trefl (); trefl ())
