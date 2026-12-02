(*
   Copyright 2023 Microsoft Research

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
*)

module Pulse.Lib.Core
open FStar.Ghost
open PulseCore.FractionalPermission
open PulseCore.Observability
open FStar.PCM
module T = FStar.Tactics.V2
open Pulse.Lib.Dv {}
open FStar.ExtractAs
include Pulse.Lib.Loc

(* Arguments of slprops can be marked as a matching key to
   1- Make sure we do no try to use the SMT to match resources with
      different matching keys (in other words, we only use the unifier to
      match the matching keys).
   2- Indicate that we only expect a single instance of the resource for
      a given set of matching keys, so we allow the use of SMT for the rest
      of the arguments.

     val pts_to ([@@@mkey] x : ref a) (v : a) : slprop

   Then `pts_to x (a + b)` and `pts_to x (b + a)` will be matched by the
   prover by emitting an SMT query `pts_to x (a + b) == pts_to x (b +
   a)`. (Note we ask for this possibly weaker fact instead of `(a + b)
   == (b + a)`; this can be useful when the definition of the resource
   is not injective.)

   Of course, `pts_to x a` and `pts_to x a` will be matched purely by
   unification without even emitting a trivial SMT query (a == a).
*)
val mkey : unit
val no_mkeys : unit

val pulse_eager_elim : unit
val pulse_eager_intro : unit
val pulse_intro : unit

(**
Tags stateful functions where we don't need to run the prover to resolve the
output in impure specs.

This happens when all the variables in the rhs of the rewrites_to are only in
mkeys, e.g. in unobservable functions like Array.sub that are only stateful to
ensure the requirement that we only extract `x + n` for live pointers, but where
ther result of the function does not depend on the slprop context.
*)
val pulse_impure_spec_no_proof_required : unit

(** This attribute allows to do ambiguous proving when calling a function. *)
val allow_ambiguous : unit

(***** begin slprop_equiv *****)

(* A full slprop. In universe 4 (currently!) *)
[@@erasable]
val slprop : Type u#4

val timeless (p: slprop) : prop

let timeless_slprop = v:slprop { timeless v }

val emp : slprop

val timeless_emp : squash (timeless emp)

val pure (p:prop) : slprop

val timeless_pure  (p:prop)
: Lemma (timeless (pure p))
        [SMTPat (timeless (pure p))]

val ( ** ) (p q:slprop) : slprop

val timeless_star (p q : slprop)
: Lemma
    (requires timeless p /\ timeless q)
    (ensures timeless (p ** q))
    [SMTPat (timeless (p ** q))]

val ( exists* ) (#a:Type) (p:a -> slprop) : slprop

val timeless_exists (#a:Type u#a) (p: a -> slprop)
: Lemma
    (requires forall x. timeless (p x))
    (ensures timeless (op_exists_Star p))
    [SMTPat (timeless (op_exists_Star p))]

val slprop_equiv (p q:slprop) : prop
val elim_slprop_equiv (#p #q:_) (_:slprop_equiv p q) : squash (p == q)
val slprop_post_equiv (#t:Type u#a) (p q: t -> slprop) : prop

val intro_slprop_post_equiv
       (#t:Type u#a)
       (p q: t -> slprop)
       (pf: (x:t -> slprop_equiv (p x) (q x)))
  : slprop_post_equiv p q

val elim_slprop_post_equiv (#t:Type u#a)
                          (p q: t -> slprop)
                          (pf:slprop_post_equiv p q)
                          (x:t)
    : slprop_equiv (p x) (q x)

val slprop_equiv_refl (v0:slprop) : slprop_equiv v0 v0

val slprop_equiv_sym (v0 v1:slprop) (_:slprop_equiv v0 v1)
  : slprop_equiv v1 v0

val slprop_equiv_trans (v0 v1 v2:slprop) (_:slprop_equiv v0 v1) (_:slprop_equiv v1 v2)
  : slprop_equiv v0 v2

val slprop_equiv_unit (x:slprop) : slprop_equiv (emp ** x) x

val slprop_equiv_comm (p1 p2:slprop)
  : slprop_equiv (p1 ** p2) (p2 ** p1)

val slprop_equiv_assoc (p1 p2 p3:slprop)
  : slprop_equiv ((p1 ** p2) ** p3) (p1 ** (p2 ** p3))

val slprop_equiv_exists (#a:Type) (p q : a -> slprop)
  (_ : squash (forall x. slprop_equiv (p x) (q x)))
  : slprop_equiv (op_exists_Star p) (op_exists_Star q)

val slprop_equiv_cong (p1 p2 p3 p4:slprop)
                     (_: slprop_equiv p1 p3)
                     (_: slprop_equiv p2 p4)
  : slprop_equiv (p1 ** p2) (p3 ** p4)

val slprop_equiv_ext (p1 p2:slprop) (_:p1 == p2)
  : slprop_equiv p1 p2


let star_assoc (p q r:slprop)
: Lemma (p ** (q ** r) == (p ** q) ** r)
= elim_slprop_equiv (slprop_equiv_assoc p q r)
let star_comm (p q:slprop)
: Lemma (p ** q == q ** p)
= elim_slprop_equiv (slprop_equiv_comm p q)
let emp_unit (p:slprop)
: Lemma (emp ** p == p)
= elim_slprop_equiv (slprop_equiv_unit p)
let slprop_equivs ()
: Lemma (
      (forall p q r. p ** (q ** r) == (p ** q) ** r) /\
      (forall p q. p ** q == q ** p) /\
      (forall p. emp ** p == p)
  )
= FStar.Classical.(
    forall_intro_3 star_assoc;
    forall_intro_2 star_comm;
    forall_intro emp_unit
  )

(***** end slprop_equiv *****)

////////////////////////////////////////////////////////////////////
// Invariants names and tokens
////////////////////////////////////////////////////////////////////
[@@ erasable]
val iname : Type0
// val storable_iname (i:iname) : GTot bool
instance val non_informative_iname
  : NonInformative.non_informative iname

let inames = FStar.GhostSet.set iname
let fin_inames = is: inames { Pulse.Lib.GhostSet.is_finite is }
let emp_inames : inames = GhostSet.empty

let join_inames (is1 is2 : inames) : inames =
  GhostSet.union is1 is2

let inames_subset (is1 is2 : inames) : prop =
  GhostSet.subset is1 is2

let (/!) (is1 is2 : inames) : prop =
  GhostSet.disjoint is1 is2

let mem_iname (e:inames) (i:iname) : erased bool = elift2 (fun e i -> GhostSet.mem i e) e i
let mem_inv (e:inames) (i:iname) : GTot bool = mem_iname e i

let single (i:iname) : inames = GhostSet.singleton i
let add_inv (e:inames) (i:iname) : inames = GhostSet.union (single i) e
let remove_inv (e:inames) (i:iname) : inames = FStar.GhostSet.(intersect (complement (single i)) e)
let all_inames : inames = GhostSet.complement GhostSet.empty
let inv_disjointness_remove_i_i (e:inames) (i:iname)
  : Lemma (not (mem_inv (remove_inv e i) i)) = ()

(* Useful for reasoning about inames equalities. TODO: We need a decent
set of patterns. *)
val add_already_there (i:iname) (is:inames)
  : Lemma (requires GhostSet.mem i is)
          (ensures add_inv is i == is)
          [SMTPat (add_inv is i)]

(***** begin computation types and combinators *****)

////////////////////////////////////////////////////////////////////
// stt a pre post: The main type of a pulse computation
//  that when run in a state satisfying `pre`
//  always terminates, returning `x:a`
//  such that the final state satisfies `post x`.
//
//  Termination is semantic: `stt` is a well-founded tree of
//  budget-preserving actions, so it cannot buy later credits;
//  computations that need credits must take them in their precondition.
//  Since it is not a thunked Dv computation, `stt` is not in Type0.
////////////////////////////////////////////////////////////////////
[@@extract_as_impure_effect]
val stt ([@@@strictly_positive] a:Type u#a) (pre:slprop) ([@@@strictly_positive] post:a -> slprop) : Type u#(max 4 a)

val return_stt_noeq
    (#a:Type u#a)
    (x:a)
    (p:a -> slprop)
: stt a (p x) p

val bind_stt
  (#a:Type u#a) (#b:Type u#b)
  (#pre1:slprop) (#post1:a -> slprop) (#post2:b -> slprop)
  (e1:stt a pre1 post1)
  (e2:(x:a -> stt b (post1 x) post2))
: stt b pre1 post2

val frame_stt
  (#a:Type u#a)
  (#pre:slprop) (#post:a -> slprop)
  (frame:slprop)
  (e:stt a pre post)
: stt a (pre ** frame) (fun x -> post x ** frame)

val sub_stt (#a:Type u#a)
            (#pre1:slprop)
            (pre2:slprop)
            (#post1:a -> slprop)
            (post2:a -> slprop)
            (pf1 : slprop_equiv pre1 pre2)
            (pf2 : slprop_post_equiv post1 post2)
            (e:stt a pre1 post1)
: stt a pre2 post2

val conv_stt (#a:Type u#a)
            (#pre1:slprop)
            (#pre2:slprop)
            (#post1:a -> slprop)
            (#post2:a -> slprop)
            (pf1 : slprop_equiv pre1 pre2)
            (pf2 : slprop_post_equiv post1 post2)
: Lemma (stt a pre1 post1 == stt a pre2 post2)

////////////////////////////////////////////////////////////////////
// stt_div a pre post: The type of a possibly-divergent pulse
//  computation that when run in a state satisfying `pre`
//  may loop forever
//  but if it returns, it returns `x:a`
//  such that the final state satisfies `post x`.
//  Unlike `stt`, `stt_div` is not checked for termination; the
//  surface syntax `divergent fn` produces `stt_div`.
////////////////////////////////////////////////////////////////////
[@@extract_as_impure_effect]
val stt_div ([@@@strictly_positive] a:Type u#a) (pre:slprop) ([@@@strictly_positive] post:a -> slprop) : Type0

val return_stt_div_noeq
    (#a:Type u#a)
    (x:a)
    (p:a -> slprop)
: stt_div a (p x) p

val bind_stt_div
  (#a:Type u#a) (#b:Type u#b)
  (#pre1:slprop) (#post1:a -> slprop) (#post2:b -> slprop)
  (e1:stt_div a pre1 post1)
  (e2:(x:a -> stt_div b (post1 x) post2))
: stt_div b pre1 post2

val frame_stt_div
  (#a:Type u#a)
  (#pre:slprop) (#post:a -> slprop)
  (frame:slprop)
  (e:stt_div a pre post)
: stt_div a (pre ** frame) (fun x -> post x ** frame)

val sub_stt_div (#a:Type u#a)
            (#pre1:slprop)
            (pre2:slprop)
            (#post1:a -> slprop)
            (post2:a -> slprop)
            (pf1 : slprop_equiv pre1 pre2)
            (pf2 : slprop_post_equiv post1 post2)
            (e:stt_div a pre1 post1)
: stt_div a pre2 post2

val conv_stt_div (#a:Type u#a)
            (#pre1:slprop)
            (#pre2:slprop)
            (#post1:a -> slprop)
            (#post2:a -> slprop)
            (pf1 : slprop_equiv pre1 pre2)
            (pf2 : slprop_post_equiv post1 post2)
: Lemma (stt_div a pre1 post1 == stt_div a pre2 post2)

(* A terminating computation may always be used where a possibly
   divergent one is expected. *)
val lift_stt_div
  (#a:Type u#a)
  (#pre:slprop) (#post:a -> slprop)
  (e:stt a pre post)
: stt_div a pre post

inline_for_extraction
[@@extract_as (`(fun (#a:Type0) (#pre #post: unit) (f: unit -> Dv a) -> f ()))]
val hide_div #a #pre #post (f:unit -> Dv (stt_div a pre post))
: stt_div a pre post

//////////////////////////////////////////////////////////////////////////
// Atomic computations, in three flavors
//////////////////////////////////////////////////////////////////////////

(* stt_atomic a #obs opens pre post: The type of a pulse computation
   that when run in a state satisfying `pre`
   takes a single concrete atomic step
   potentially opening invariants in `opens`
   and returns `x:a`
   such that the final state satisfies `post x`.

   The #obs index is used to indicate whether or not this computation has
   observable effects:

   - Observable:
     The computation has observable atomic effects on the physical state

   - Neutral:

     Has no observable effects and does not allocate or open invariants

   The indexes are ordered as follows, including in relation to the
   ghost effect:

   observable >...
                 |
                 v
       ghost > neutral > ghost non_info
*)
[@@extract_as_impure_effect]
val stt_atomic
    (a:Type u#a)
    (#[T.exact (`Observable)] obs:observability)
    (opens:inames)
    (pre:slprop)
    (post:a -> slprop)
: Type u#(max 5 a)

val lift_observability
    (#a:Type u#a)
    (#obs #obs':_)
    (#opens:inames)
    (#pre:slprop)
    (#post:a -> slprop)
    (e:stt_atomic a #obs opens pre post)
: stt_atomic a #(join_obs obs obs') opens pre post

val return_neutral
    (#a:Type u#a)
    (x:a)
    (p:a -> slprop)
: stt_atomic a #Neutral emp_inames (p x) (fun r -> p r ** pure (r == x))

val return_neutral_noeq
    (#a:Type u#a)
    (x:a)
    (p:a -> slprop)
: stt_atomic a #Neutral emp_inames (p x) p

val bind_atomic
    (#a:Type u#a)
    (#b:Type u#b)
    (#obs1:_)
    (#obs2:observability { at_most_one_observable obs1 obs2 })
    (#opens:inames)
    (#pre1:slprop)
    (#post1:a -> slprop)
    (#post2:b -> slprop)
    (e1:stt_atomic a #obs1 opens pre1 post1)
    (e2:(x:a -> stt_atomic b #obs2 opens (post1 x) post2))
: stt_atomic b #(join_obs obs1 obs2) opens pre1 post2

val frame_atomic
    (#a:Type u#a)
    (#obs:_)
    (#opens:inames)
    (#pre:slprop) (#post:a -> slprop)
    (frame:slprop)
    (e:stt_atomic a #obs opens pre post)
: stt_atomic a #obs opens (pre ** frame) (fun x -> post x ** frame)

val sub_atomic
    (#a:Type u#a)
    (#obs:_)
    (#opens:inames)
    (#pre1:slprop)
    (pre2:slprop)
    (#post1:a -> slprop)
    (post2:a -> slprop)
    (pf1 : slprop_equiv pre1 pre2)
    (pf2 : slprop_post_equiv post1 post2)
    (e:stt_atomic a #obs opens pre1 post1)
: stt_atomic a #obs opens pre2 post2

val sub_invs_atomic
    (#a:Type u#a)
    (#obs:_)
    (#opens1 #opens2:inames)
    (#pre:slprop)
    (#post:a -> slprop)
    (e:stt_atomic a #obs opens1 pre post)
    (_ : squash (inames_subset opens1 opens2))
: stt_atomic a #obs opens2 pre post

val lift_atomic
  (#a:Type u#a)
  (#obs:_)
  (#opens:inames)
  (#pre:slprop)
  (#post:a -> slprop)
  (e:stt_atomic a #obs opens pre post)
: stt a pre post

val lift_atomic_div
  (#a:Type u#a)
  (#obs:_)
  (#opens:inames)
  (#pre:slprop)
  (#post:a -> slprop)
  (e:stt_atomic a #obs opens pre post)
: stt_div a pre post

//////////////////////////////////////////////////////////////////////////
// Ghost computations
//////////////////////////////////////////////////////////////////////////

(* stt_ghost a opens pre post: The type of a pulse computation
   that when run in a state satisfying `pre`
   takes a single ghost step (i.e. a step that does not
   modify the heap, and does not get extracted)
   and returns `x:a`
   such that the final state satisfies `post x` *)
[@@ erasable]
val stt_ghost
    (a:Type u#a)
    (opens:inames)
    (pre:slprop)
    (post:a -> slprop)
: Type u#(max 5 a)

val bind_ghost
    (#a:Type u#a)
    (#b:Type u#b)
    (#opens:inames)
    (#pre1:slprop)
    (#post1:a -> slprop)
    (#post2:b -> slprop)
    (e1:stt_ghost a opens pre1 post1)
    (e2:(x:a -> stt_ghost b opens (post1 x) post2))
: stt_ghost b opens pre1 post2

val lift_ghost_neutral
    (#a:Type u#a)
    (#opens:inames)
    (#pre:slprop)
    (#post:a -> slprop)
    (e:stt_ghost a opens pre post)
    (ni_a:NonInformative.non_informative a)
: stt_atomic a #Neutral opens pre post

val lift_neutral_ghost
    (#a:Type u#a)
    (#opens:inames)
    (#pre:slprop)
    (#post:a -> slprop)
    (e:stt_atomic a #Neutral opens pre post)
: stt_ghost a opens pre post

val frame_ghost
    (#a:Type u#a)
    (#opens:inames)
    (#pre:slprop) (#post:a -> slprop)
    (frame:slprop)
    (e:stt_ghost a opens pre post)
: stt_ghost a opens (pre ** frame) (fun x -> post x ** frame)

val sub_ghost
    (#a:Type u#a)
    (#opens:inames)
    (#pre1:slprop)
    (pre2:slprop)
    (#post1:a -> slprop)
    (post2:a -> slprop)
    (pf1 : slprop_equiv pre1 pre2)
    (pf2 : slprop_post_equiv post1 post2)
    (e:stt_ghost a opens pre1 post1)
: stt_ghost a opens pre2 post2

val sub_invs_ghost
    (#a:Type u#a)
    (#opens1 #opens2:inames)
    (#pre:slprop)
    (#post:a -> slprop)
    (e:stt_ghost a opens1 pre post)
    (_ : squash (inames_subset opens1 opens2))
: stt_ghost a opens2 pre post

////////////////////////////////////////////////////////////////////
// Locations
////////////////////////////////////////////////////////////////////

val loc : loc_id -> timeless_slprop

val loc_get () : stt_ghost loc_id emp_inames emp (fun l -> loc l)
val loc_dup l : stt_ghost unit emp_inames (loc l) (fun _ -> loc l ** loc l)
val loc_gather l #l' : stt_ghost unit emp_inames (loc l ** loc l') (fun _ -> loc l ** pure (l == l'))

val on (l:loc_id) ([@@@mkey] p:slprop) : slprop
val on_intro #l p : stt_ghost unit emp_inames (loc l ** p) (fun _ -> loc l ** on l p)
val on_elim #l p : stt_ghost unit emp_inames (loc l ** on l p) (fun _ -> loc l ** p)

val timeless_on (l:loc_id) (p : slprop)
: Lemma
    (requires timeless p)
    (ensures timeless (on l p))
    [SMTPat (timeless (on l p))]

val on_star_eq l a b : squash (on l (a ** b) == on l a ** on l b)
val on_on_eq l1 l2 a : squash (on l1 (on l2 a) == on l2 a)
val on_loc_eq l1 l2 : squash (on l1 (loc l2) == pure (l1 == l2))

inline_for_extraction
[@@deprecated "impersonate_core is unsound; only use for model implementations";
  extract_as (`(fun (#a:Type0) () () () (f: unit -> Dv a) -> f ()))]
val impersonate_core #a
  (l: loc_id) (pre: slprop) (post: a -> slprop)
  (f: unit -> stt a pre (fun x -> post x))
  : stt a (on l pre) (fun x -> on l (post x))

inline_for_extraction
[@@deprecated "atomic impersonate_core is unsound; only use for model implementations";
  extract_as (`(fun (#a:Type0) () () () () () (f: unit -> Dv a) -> f ()))]
val atomic_impersonate_core #a
  (#[T.exact (`emp_inames)] is: inames) #obs
  (l: loc_id) (pre: slprop) (post: a -> slprop)
  (f: unit -> stt_atomic a #obs is pre (fun x -> post x))
  : stt_atomic a #obs is (on l pre) (fun x -> on l (post x))

val ghost_impersonate_core
  (#[T.exact (`emp_inames)] is: inames)
  (l: loc_id) (pre post: slprop)
  (f: unit -> stt_ghost unit is pre (fun _ -> post))
  : stt_ghost unit is (on l pre) (fun _ -> on l post)

//////////////////////////////////////////////////////////////////////////
// Later
//////////////////////////////////////////////////////////////////////////

val later_credit (amt: nat) : slprop

val on_later_credit_eq l n : squash (on l (later_credit n) == later_credit n)

val timeless_later_credit (amt: nat)
: Lemma (timeless (later_credit amt))
        [SMTPat (timeless (later_credit amt))]

val later_credit_zero ()
: Lemma (later_credit 0 == emp)

val later_credit_add (a b: nat)
: Lemma (later_credit (a + b) == later_credit a ** later_credit b)

(* Buying later credits consumes the semantic budget, so it is only
   available to possibly divergent computations. Terminating computations
   that need credits must require them in their precondition. *)
inline_for_extraction [@@extract_as (`(fun (amt: nat) -> ()))]
val later_credit_buy (amt: nat)
: stt_div unit emp fun _ -> later_credit amt

val later (p: slprop) : slprop
val later_intro (p: slprop) : stt_ghost unit emp_inames p fun _ -> later p
val later_elim (p: slprop) : stt_ghost unit emp_inames (later p ** later_credit 1) fun _ -> p

val later_elim_timeless (p: slprop { timeless p }) : stt_ghost unit emp_inames (later p) (fun _ -> p)

val later_star p q : squash (later (p ** q) == later p ** later q)
val later_exists (#t: Type) (f:t->slprop) : stt_ghost unit emp_inames (later (exists* x. f x)) (fun _ -> exists* x. later (f x))
val exists_later (#t: Type) (f:t->slprop) : stt_ghost unit emp_inames (exists* x. later (f x)) (fun _ -> later (exists* x. f x))

val on_later_eq l p : squash (on l (later p) == later (on l p))

//////////////////////////////////////////////////////////////////////////
// Equivalence
//////////////////////////////////////////////////////////////////////////

(* Two slprops are equal when approximated to the current heap level. *)
val equiv (a b: slprop) : slprop

val on_equiv_eq l a b : squash (on l (equiv a b) == equiv a b)

val equiv_dup a b : stt_ghost unit emp_inames (equiv a b) fun _ -> equiv a b ** equiv a b
val equiv_refl a : stt_ghost unit emp_inames emp fun _ -> equiv a a
val equiv_comm a b : stt_ghost unit emp_inames (equiv a b) fun _ -> equiv b a
val equiv_trans a b c : stt_ghost unit emp_inames (equiv a b ** equiv b c) fun _ -> equiv a c

val equiv_elim a b : stt_ghost unit emp_inames (a ** equiv a b) fun _ -> b

val equiv_elim_timeless (a:slprop { timeless a }) (b: slprop { timeless b }) : stt_ghost unit emp_inames (equiv a b) fun _ -> pure (eq2 #slprop a b)

val equiv_star_congr (p q r: slprop) : squash (equiv q r == (equiv q r ** equiv (p ** q) (p ** r)))

val later_equiv (p q: slprop) : squash (later (equiv p q) == equiv (later p) (later q))

//////////////////////////////////////////////////////////////////////////
// Higher-order ghost state: references that can store predicates
//////////////////////////////////////////////////////////////////////////

[@@erasable]
val slprop_ref : Type0

val null_slprop_ref : slprop_ref

val slprop_ref_pts_to ([@@@mkey]x: slprop_ref) (y: slprop) : slprop

val on_slprop_ref_pts_to_eq l x y : squash (on l (slprop_ref_pts_to x y) == slprop_ref_pts_to x y)

val slprop_ref_alloc (y: slprop)
: stt_ghost slprop_ref emp_inames emp fun x -> slprop_ref_pts_to x y

val slprop_ref_share (x: slprop_ref) (#y: slprop)
: stt_ghost unit emp_inames (slprop_ref_pts_to x y) fun _ -> slprop_ref_pts_to x y ** slprop_ref_pts_to x y

[@@allow_ambiguous]
val slprop_ref_gather (x: slprop_ref) (#y1 #y2: slprop)
: stt_ghost unit emp_inames (slprop_ref_pts_to x y1 ** slprop_ref_pts_to x y2) fun _ -> slprop_ref_pts_to x y1 ** later (equiv y1 y2)

(***** end computation types and combinators *****)

////////////////////////////////////////////////////////////////////
// Mask-changing actions (explicit library combinators, not a Pulse effect)
////////////////////////////////////////////////////////////////////

(** `before` and `after` name OPEN invariants: opening adds a name, unlike
Iris's enabled-invariant masks. These masks are distinct from the `opens`
footprint of ordinary Pulse computations. Lifted computations must have a
footprint disjoint from the current mask.

Compose ghost steps around at most one observable step, then restore the
initial mask before returning to Pulse with run_action or run_closed_action.
Extraction erases masks and ghost actions, retaining sequencing and the
lifted primitive; this is not a transaction implementation. *)
[@@extract_as_impure_effect]
val action (a:Type u#a) (obs:observability)
  (before after:inames) (pre:slprop) (post:a -> slprop) : Type u#(max 4 a)

(** The erased, ghost-only counterpart of action. Its result cannot be used
to compute runtime data. Distinct masks still track unclosed invariants. *)
[@@erasable]
val gaction (a:Type u#a) (before after:inames)
  (pre:slprop) (post:a -> slprop) : Type u#(max 4 a)

inline_for_extraction
[@@extract_as (`(fun (#a:Type0) (_:unit) (x:a) (_:unit) -> x))]
val return_action (#a:Type u#a) (mask:inames) (x:a) (post:a -> slprop)
  : action a Neutral mask mask (post x) post

(** Matching intermediate masks and assertions, with at most one observable
component. In particular, two physical operations cannot be made atomic. *)
inline_for_extraction
[@@extract_as (`(fun (#a #b:Type0) (#o1 #o2 #m1 #m2 #m3 #p #q #r:unit)
  (f:a) (g:a -> Dv b) -> g f))]
val bind_action (#a:Type u#a) (#b:Type u#b)
  (#o1:observability) (#o2:observability { at_most_one_observable o1 o2 })
  (#m1 #m2 #m3:inames) (#p:slprop) (#q:a -> slprop) (#r:b -> slprop)
  (f:action a o1 m1 m2 p q)
  (g:(x:a -> action b o2 m2 m3 (q x) r))
  : action b (join_obs o1 o2) m1 m3 p r

inline_for_extraction
[@@extract_as (`(fun (#a:Type0) (#o #m1 #m2 #p #q:unit) (_:unit) (f:a) -> f))]
val frame_action (#a:Type u#a) (#o:observability)
  (#m1 #m2:inames) (#p:slprop) (#q:a -> slprop)
  (r:slprop) (f:action a o m1 m2 p q)
  : action a o m1 m2 (p ** r) (fun x -> q x ** r)

(** Disjointness prevents the lifted computation from reopening an invariant
whose body is already held outside it. The open mask is unchanged. *)
inline_for_extraction
[@@extract_as (`(fun (#a:Type0) (#o #opens #p #q:unit) (_:unit) (f:a) -> f))]
val lift_atomic_action (#a:Type u#a) (#o:observability)
  (#opens:inames) (#p:slprop) (#q:a -> slprop)
  (mask:inames { mask /! opens })
  (f:stt_atomic a #o opens p q)
  : action a o mask mask p q

val lift_ghost_action (#a:Type u#a) (#opens:inames) (#p:slprop) (#q:a -> slprop)
  (mask:inames { mask /! opens })
  (f:stt_ghost a opens p q)
  : gaction a mask mask p q

(** Erase the result as well as the ghost computation on entering action code. *)
inline_for_extraction
[@@extract_as (`(fun (#a:Type0) (#m1 #m2 #p #q:unit) (_:unit) -> ()))]
val ghost_to_action (#a:Type u#a)
  (#m1 #m2:inames) (#p:slprop) (#q:a -> slprop)
  (f:gaction a m1 m2 p q)
  : action (erased a) Neutral m1 m2 p (fun x -> q x)

val bind_gaction (#a:Type u#a) (#b:Type u#b)
  (#m1 #m2 #m3:inames) (#p:slprop) (#q:a -> slprop) (#r:b -> slprop)
  (f:gaction a m1 m2 p q)
  (g:(x:a -> gaction b m2 m3 (q x) r))
  : gaction b m1 m3 p r

val frame_gaction (#a:Type u#a)
  (#m1 #m2:inames) (#p:slprop) (#q:a -> slprop)
  (r:slprop) (f:gaction a m1 m2 p q)
  : gaction a m1 m2 (p ** r) (fun x -> q x ** r)

(** Only neutral actions may be erased; observable heap effects may not. *)
val action_to_ghost (#a:Type u#a)
  (#m1 #m2:inames) (#p:slprop) (#q:a -> slprop)
  (f:action a Neutral m1 m2 p q)
  : gaction a m1 m2 p q

(** Transport along equal assertions, not an arbitrary consequence rule. *)
val sub_gaction (#a:Type u#a) (#m1 #m2:inames)
  (#p:slprop) (#q:a -> slprop)
  (p':slprop { p == p' })
  (q':(a -> slprop) { forall x. q x == q' x })
  (f:gaction a m1 m2 p q)
  : gaction a m1 m2 p' q'

(** Equal-mask transport permits non-LIFO closing, not discarding open names. *)
val reindex_gaction (#a:Type u#a) (#m1 #m2:inames)
  (#p:slprop) (#q:a -> slprop)
  (before:inames { before == m1 }) (after:inames { after == m2 })
  (f:gaction a m1 m2 p q)
  : gaction a before after p q

(** Execute ghost code at a fixed locality, keeping ownership and its result
anchored there. No sendability is needed, but this cannot execute another
thread's observable operations. *)
val localize_gaction (#a:Type u#a) (#before #after:inames)
  (#pre:slprop) (#post:a -> slprop) (l:loc_id)
  (f:gaction a before after pre post)
  : gaction a before after (on l pre) (fun x -> on l (post x))

(** Run ghost cleanup before returning an independently available runtime value. *)
inline_for_extraction
[@@extract_as (`(fun (#a:Type0) (#m1 #m2 #p:unit) (x:a) (_ _:unit) -> x))]
val finish_gaction (#a:Type u#a) (#m1 #m2:inames) (#p:slprop)
  (x:a) (post:a -> slprop) (f:gaction unit m1 m2 p (fun _ -> post x))
  : action a Neutral m1 m2 p post

(** The action must work for EVERY ambient mask disjoint from opens, restoring
that same mask. This derives ordinary atomic computations with a selective
footprint; an open invariant cannot escape through this runner. *)
inline_for_extraction
[@@extract_as (`(fun (#a:Type0) (#o #p #q:unit) (_:unit) (f:unit -> Dv a) -> f ()))]
val run_action (#a:Type0) (#o:observability) (#p:slprop) (#q:a -> slprop)
  (opens:inames)
  (f:(mask:inames { mask /! opens } -> action a o mask mask p q))
  : stt_atomic a #o opens p q

(** A closed-to-closed action has the maximal footprint. It cannot be nested
inside an already-open lexical invariant. This does not grant ownership of
all invariant bodies. *)
inline_for_extraction
[@@extract_as (`(fun (#a:Type0) (#o #p #q:unit) (f:a) -> f))]
val run_closed_action (#a:Type0) (#o:observability) (#p:slprop) (#q:a -> slprop)
  (f:action a o emp_inames emp_inames p q)
  : stt_atomic a #o all_inames p q

(* This tactic is called to find non_informative witnesses.
It must run fast in the simple cases like unit and squash, but
also default to tcresolve before failing. *)
let non_info_tac () : T.Tac unit =
  Pulse.Lib.Tactics.non_info_tac ()

//////////////////////////////////////////////////////////////////////////
// Some basic actions and ghost operations
//////////////////////////////////////////////////////////////////////////

val fork_core
  (pre:slprop) #l
  (f: (l':loc_id { process_of l' == process_of l } -> stt_div unit (loc l' ** on l pre) (fun _ -> emp)))
: stt_div unit (loc l ** pre) (fun _ -> emp)

val rewrite (p:slprop) (q:slprop) (_:slprop_equiv p q)
: stt_ghost unit emp_inames p (fun _ -> q)

let rewrite_tactic_t = unit -> T.Tac unit

(* Useful for rewrites that are easier to prove by normalization/unification
than SMT. This tactic is also used by the checker when elaborating fold/unfold. *)
let slprop_equiv_norm (_:unit) : T.Tac unit =
    T.mapply (`slprop_equiv_refl)

(* TODO: Can these be made plugins? They would have to go into another module
   probably. *)

let slprop_equiv_unfold (head_sym:string) (_:unit) : T.Tac unit =
    T.mapply (`slprop_equiv_trans);
    T.norm [hnf; zeta; delta_only [head_sym]];
    T.norm [hnf; iota; primops];
    T.mapply (`slprop_equiv_refl);
    T.mapply (`slprop_equiv_refl)

let slprop_equiv_fold (head_sym:string) (_:unit) : T.Tac unit =
    T.mapply (`slprop_equiv_trans);
    T.flip();
    T.norm [hnf; zeta; delta_only [head_sym]];
    T.norm [hnf; iota; primops];
    T.mapply (`slprop_equiv_refl);
    T.mapply (`slprop_equiv_refl)
    
let slprop_equiv_ext' (p1 p2:slprop) (_: squash (p1 == p2))
  : slprop_equiv p1 p2 = slprop_equiv_refl p1

let match_rewrite_tac (_:unit) : T.Tac unit =
    let b = T.nth_var (-1) in
    T.norm []; // Needed, or otherwise the `tcut` in grewrite_eq can fail, unsure why.
    T.grewrite_eq b;
    T.mapply (`slprop_equiv_ext');
    T.trefl ()

(* NB: [nth_var (-1)] means "the last variable in scope", which is
   expected to be the scrutinee/pattern equality for the branch being
   checked. Pulse.Checker.Match.check_branch is responsible for pushing
   that equality last -- in particular after the hypotheses recording
   that the scrutinee did not match any of the preceding patterns. *)
let match_rename_tac (_:unit) : T.Tac unit =
    let open T in
    let b = T.nth_var (-1) in
    try T.exact b
    with _ ->
      T.norm []; // Needed, or otherwise the `tcut` in grewrite_eq can fail, unsure why.
      try (
        T.grewrite_eq b;
        T.trefl ()
      )
      with _ -> T.smt()

[@@deprecated "Use (rewrite .. as .. by ..) syntax instead!"]
val rewrite_by (p:slprop) (q:slprop)
               (t:unit -> T.Tac unit)
               (_:unit { T.with_tactic t (slprop_equiv p q) })
: stt_ghost unit emp_inames p (fun _ -> q)

val elim_pure_explicit (p:prop)
: stt_ghost (squash p) emp_inames (pure p) (fun _ -> emp)

val elim_pure () (#p:prop)
: stt_ghost (squash p) emp_inames (pure p) (fun _ -> emp)

val intro_pure (p:prop) (_:squash p)
: stt_ghost unit emp_inames emp (fun _ -> pure p)

val elim_exists (#a:Type) (p:a -> slprop)
: stt_ghost (erased a) emp_inames (exists* x. p x) (fun x -> p (reveal x))

val intro_exists (#a:Type) (p:a -> slprop) (e:a)
: stt_ghost unit emp_inames (p e) (fun _ -> exists* x. p x)

val intro_exists_erased (#a:Type) (p:a -> slprop) (e:erased a)
: stt_ghost unit emp_inames (p (reveal e)) (fun _ -> exists* x. p x)

val stt_ghost_reveal (a:Type) (x:erased a)
: stt_ghost a emp_inames emp (fun y -> pure (reveal x == y))

val stt_admit (a:Type) (p:slprop) (q:a -> slprop)
: stt_atomic a #Neutral emp_inames p q

val assert_ (p:slprop)
: stt_ghost unit emp_inames p (fun _ -> p)

val assume_ (p:slprop)
: stt_ghost unit emp_inames emp (fun _ -> p)

val drop_ (p:slprop)
: stt_ghost unit emp_inames p (fun _ -> emp)

let is_unreachable = pure False

val unreachable (_:squash False)
: stt_ghost unit emp_inames emp (fun _ -> is_unreachable)

// Finally, a big escape hatch for introducing architecture/backend-specific
// atomic operations from proven stt specifications
[@@warn_on_use "as_atomic is a an assumption";
  extract_as (`(fun (#a: Type0) (pre post: unit) (f: a) -> f))]
val as_atomic (#a:Type u#0) (pre:slprop) (post:a -> slprop)
              (pf:stt a pre post)
: stt_atomic a emp_inames pre post

(* Some syntactic sugar for iname sets. *)

(* An attribute to mark definitions to be unfolded
during checking `opens` annotations. We use to try
to make iname_list and @@ reduce away. *)
val unfold_check_opens : unit

[@@unfold_check_opens]
let (@@) : inames -> inames -> inames = join_inames

(* Attribute to eagerly unfold slprops in the context and goal. *)
val pulse_unfold : unit

val pulse_eager_unfold : unit

(*
`literally p` disables purification/extrusion preprocessing on `p`.

For example, `requires literally (exists* y. x |-> y)`
will compile to `stt .. (exists* y. x |-> y) ..`
instead of `#y: erased nat -> stt .. (x |-> y) ..`.

You can also use the `norewrite` keyword to disable preprocessing
for the whole function signature.
*)
unfold let literally (p: slprop) : slprop = p

(*
In a specification (i.e., after requires/ensures),
`old t` refers to the return value of `t`
where `t` is evaluated in the context of the precondition.
*)
let old () = ()

let rewrites_to_p #t (x y: t) = (x == y)

(*
`rewrites_to x t` instructs the Pulse matcher to globally replace `x` by `t` before matching.
(The first argument needs to be a variable.)

This is used in read functions to rewrite the return value
to the erased value, which makes nested dereferencing (!(!x)) work.

fn ( ! ) #t (x: ref t) (y: erased t)
  preserves x |-> y
  returns result: t
  ensures rewrites_to result y
*)
[@@pulse_unfold] let rewrites_to #t (x y: t) = pure (rewrites_to_p x y)

(* Used internally by the while checker. *)
let loop_requires_marker (p: prop) = p

[@@coercion; pulse_unfold; strict_on_arguments [0]; unfold_check_opens]
let rec iname_list (xs : list iname) : inames =
  match xs with
  | [] -> emp_inames
  | i::is -> add_inv (iname_list is) i
