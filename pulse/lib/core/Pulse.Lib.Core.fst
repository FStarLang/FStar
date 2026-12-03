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
friend PulseCore.InstantiatedSemantics
open FStar.Ghost
open FStar.PCM
open Pulse.Lib.Dv {}
open FStar.ExtractAs
include Pulse.Lib.Loc
module I = PulseCore.InstantiatedSemantics
module A = PulseCore.Atomic
module M = PulseCore.Masks
module T = FStar.Tactics.V2
open PulseCore.InstantiatedSemantics
open PulseCore.FractionalPermission
open PulseCore.Observability
module Sep = PulseCore.IndirectionTheorySep

let mkey = ()
let no_mkeys = ()

let pulse_eager_elim = ()
let pulse_eager_intro = ()
let pulse_intro = ()

let pulse_impure_spec_no_proof_required = ()

let allow_ambiguous = ()

let slprop = slprop
let timeless p = Sep.timeless p

let emp = emp
let timeless_emp = Sep.timeless_emp ()
let pure = pure
let timeless_pure p = Sep.timeless_pure p
let ( ** ) = op_Star_Star
let timeless_star p q = Sep.timeless_star p q
let op_exists_Star = op_exists_Star
let exists_extensional (#a:Type u#a) (p q: a -> slprop)
  (_:squash (forall x. p x == q x))
  : Lemma (op_exists_Star p == op_exists_Star q)
  = introduce forall x. slprop_equiv (p x) (q x)
    with (
        slprop_equiv_refl (p x)
    );
    I.slprop_equiv_exists p q ()
(* [Pulse.Lib.Core] re-exports several [PulseCore.IndirectionTheorySep] symbols
   point-free ([let later = later]); such definitions are opaque to the SMT
   encoding, so a fact stated with one spelling cannot be transported to the
   other by the solver.  [conv_squash] does the transport, with the type
   equality discharged by conversion ([trefl]) rather than by SMT. *)
private
let conv_squash (#a #b:prop) (_h:squash a) (_eq:squash (a == b)) : squash b = ()

let bridge_exists (#a:Type u#a) (p:a -> slprop)
  : squash (op_exists_Star p == Sep.op_exists_Star p)
  = assert (op_exists_Star p == Sep.op_exists_Star p) by (T.trefl ())
let timeless_exists #a p =
  let _he : squash (op_exists_Star p == op_exists_Star (fun x -> p x)) =
    exists_extensional p (fun x -> p x) () in
  let _hb : squash (op_exists_Star (fun x -> p x) == Sep.op_exists_Star (fun x -> p x)) =
    bridge_exists (fun x -> p x) in
  let _ht : squash (Sep.timeless (Sep.op_exists_Star (fun x -> p x))) =
    Sep.timeless_exists p in
  ()
let slprop_equiv = slprop_equiv
let elim_slprop_equiv #p #q pf = slprop_equiv_elim p q
let slprop_post_equiv = slprop_post_equiv

let intro_slprop_post_equiv
       (#t:Type u#a) 
       (p q: t -> slprop)
       (pf: (x:t -> slprop_equiv (p x) (q x)))
  : slprop_post_equiv p q
  = 
    introduce forall x. slprop_equiv (p x) (q x) with pf x

let elim_slprop_post_equiv (#t:Type u#a)
                          (p q: t -> slprop) 
                          (pf:squash (slprop_post_equiv p q))
                          (x:t) 
: slprop_equiv (p x) (q x)
= eliminate forall x. slprop_equiv (p x) (q x) with x

let slprop_equiv_refl (v0:slprop) 
  : slprop_equiv v0 v0
  = slprop_equiv_refl v0

let slprop_equiv_sym (v0 v1:slprop) (p:squash (slprop_equiv v0 v1))
  : slprop_equiv v1 v0
  = slprop_equiv_elim v0 v1; p

let slprop_equiv_trans
      (v0 v1 v2:slprop)
      (p:squash (slprop_equiv v0 v1))
      (q:squash (slprop_equiv v1 v2))
  : slprop_equiv v0 v2
  = slprop_equiv_elim v0 v1;
    slprop_equiv_elim v1 v2;
    p

let slprop_equiv_unit (x:slprop)
  : slprop_equiv (emp ** x) x
  = slprop_equiv_unit x

let slprop_equiv_comm (p1 p2:slprop)
  : slprop_equiv (p1 ** p2) (p2 ** p1)
  = slprop_equiv_comm p1 p2

let slprop_equiv_assoc (p1 p2 p3:slprop)
  : slprop_equiv ((p1 ** p2) ** p3) (p1 ** (p2 ** p3))
  = slprop_equiv_assoc p1 p2 p3

let slprop_equiv_exists (#a:Type) (p q : a -> slprop)
  (_ : squash (forall x. slprop_equiv (p x) (q x)))
  : slprop_equiv (op_exists_Star p) (op_exists_Star q)
  = slprop_equiv_exists p q ()

let slprop_equiv_cong (p1 p2 p3 p4:slprop)
                     (f: squash (slprop_equiv p1 p3))
                     (g: squash (slprop_equiv p2 p4))
  : slprop_equiv (p1 ** p2) (p3 ** p4)
  = slprop_equiv_elim p1 p3;
    slprop_equiv_elim p2 p4;
    slprop_equiv_refl (p1 ** p2)

let slprop_equiv_ext p1 p2 _ = slprop_equiv_refl p1

(* Invariants, just reexport *)
module Act = PulseCore.Action

let iname = Act.iref
instance non_informative_iname = {
  reveal = (fun r -> Ghost.reveal r) <: NonInformative.revealer iname;
}

let join_sub _ _ = ()
let join_emp is =
  GhostSet.lemma_equal_intro (join_inames is emp_inames) is;
  GhostSet.lemma_equal_intro (join_inames emp_inames is) is

let add_already_there i is = GhostSet.lemma_equal_intro (add_inv is i) is

////////////////////////////////////////////////////////////////////
// stt a pre post: The main type of a pulse computation
////////////////////////////////////////////////////////////////////
let stt = I.stt
let return_stt_noeq = I.return
let bind_stt = I.bind
let frame_stt = I.frame
let sub_stt = I.sub
let conv_stt pf1 pf2 = I.conv #_ _ _ _ _ pf1 pf2
let stt_div = I.stt_div
let return_stt_div_noeq = I.return_div
let bind_stt_div = I.bind_div
let frame_stt_div = I.frame_div
let sub_stt_div = I.sub_div
let conv_stt_div pf1 pf2 = I.conv_div #_ _ _ _ _ pf1 pf2
let lift_stt_div e = I.lift_div e
let hide_div = I.hide_div

////////////////////////////////////////////////////////////////////
// Atomic computations
////////////////////////////////////////////////////////////////////
let stt_atomic a #obs inames pre post = A.stt_atomic a #obs inames pre post
let lift_observability = A.lift_observability
let return_neutral = A.return_atomic
let return_neutral_noeq = A.return_atomic_noeq
let bind_atomic = A.bind_atomic
let frame_atomic = A.frame_atomic
let sub_atomic = A.sub_atomic
let sub_invs_atomic = A.sub_invs_stt_atomic
let lift_atomic = A.lift_atomic
let lift_atomic_div e = lift_stt_div (A.lift_atomic e)

////////////////////////////////////////////////////////////////////
// Ghost computations
////////////////////////////////////////////////////////////////////
let stt_ghost = A.stt_ghost
let bind_ghost = A.bind_ghost
(* lift_ghost_neutral takes a dictionary argument in Core, but just a revealer
function internally in the model, hence we project it away. *)
let lift_ghost_neutral #a #pre #post e ni_a = A.lift_ghost_neutral #a #pre #post e ni_a.reveal
let lift_neutral_ghost = A.lift_neutral_ghost
let frame_ghost = A.frame_ghost
let sub_ghost = A.sub_ghost
let sub_invs_ghost = A.sub_invs_stt_ghost

let rewrite_eq p q (pf:squash (p == q))
  : stt_ghost unit emp_inames p (fun _ -> q)
  = slprop_equiv_elim p q;
    A.noop q

////////////////////////////////////////////////////////////////////
// Locations
////////////////////////////////////////////////////////////////////

let loc = Sep.loc
let loc_get () = A.loc_get ()
let loc_dup l = rewrite_eq (loc l) (loc l ** loc l) (Sep.loc_dup_eq l)
let loc_gather l1 #l2 = rewrite_eq (loc l1 ** loc l2) (loc l1 ** pure (l1 == l2)) (Sep.loc_gather_eq l1 l2)

let on = Sep.on
let on_intro #l p = rewrite_eq (loc l ** p) (loc l ** on l p) (Sep.loc_on_eq l p)
let on_elim #l p = rewrite_eq (loc l ** on l p) (loc l ** p) (Sep.loc_on_eq l p)

let timeless_on l p = Sep.timeless_on l p

let on_star_eq = Sep.on_star_eq
let on_on_eq = Sep.on_on_eq
let on_loc_eq = Sep.on_loc_eq

let impersonate_core l pre post f = PulseCore.Action.impersonate_stt l (f ())
let atomic_impersonate_core l pre post f = A.impersonate_atomic l (f ())
let ghost_impersonate_core l pre post f = A.impersonate_ghost l (f ())

//////////////////////////////////////////////////////////////////////////
// Later
//////////////////////////////////////////////////////////////////////////

let later_credit = later_credit
let on_later_credit_eq = Sep.on_later_credit_eq
let timeless_later_credit amt = Sep.timeless_later_credit amt
let later_credit_zero _ = PulseCore.InstantiatedSemantics.later_credit_zero ()
let later_credit_add a b = PulseCore.InstantiatedSemantics.later_credit_add a b

let rec later_credit_buy n =
  if n = 0 then
    (later_credit_zero (); coerce_eq () <| return_stt_div_noeq () fun _ -> later_credit n)
  else
    bind_stt_div (A.buy1 ()) fun _ ->
      slprop_equiv_unit (later_credit 1); slprop_equiv_elim (emp ** later_credit 1) (later_credit 1);
      coerce_eq () <| bind_stt_div #unit #unit #_ #_ #(fun _ -> later_credit n) (frame_stt_div (later_credit 1) (later_credit_buy (n-1))) fun _ ->
        later_credit_add (n-1) 1;
        coerce_eq () <| return_stt_div_noeq () fun _ -> later_credit n

let later = later
let later_intro p = A.later_intro p
let later_elim p = A.later_elim p

let later_elim_timeless p = A.implies_elim (later p) p

let later_star = Sep.later_star
let later_exists #t f =
  let h: squash Sep.(later (exists* x. f x) `implies` exists* x. later (f x)) = Sep.later_exists #t f in
  let h: squash (later (exists* x. f x) `implies` exists* x. later (f x)) =
    conv_squash h (_ by (T.trefl ())) in
  A.implies_elim _ _
let exists_later #t f =
  let h: squash Sep.((exists* x. later (f x)) `implies` later (exists* x. f x)) = Sep.later_exists #t f in
  let h: squash ((exists* x. later (f x)) `implies` later (exists* x. f x)) =
    conv_squash h (_ by (T.trefl ())) in
  A.implies_elim _ _

let on_later_eq = Sep.on_later_eq

//////////////////////////////////////////////////////////////////////////
// Equivalence
//////////////////////////////////////////////////////////////////////////
let equiv = I.equiv
let on_equiv_eq = Sep.on_equiv_eq
let equiv_dup a b = A.equiv_dup a b
let equiv_refl a = A.equiv_refl a
let equiv_comm a b = rewrite_eq (equiv a b) (equiv b a) (Sep.equiv_comm a b)
let equiv_trans a b c = A.equiv_trans a b c
let equiv_elim a b = A.equiv_elim a b
let equiv_elim_timeless a b = 
  rewrite_eq (equiv a b) (pure (eq2 #slprop a b)) (Sep.equiv_timeless a b)
let equiv_star_congr p q r = Sep.equiv_star_congr p q r
let later_equiv = Sep.later_equiv
//////////////////////////////////////////////////////////////////////////
// Higher-order ghost state
//////////////////////////////////////////////////////////////////////////

// TODO: these are write-once for now, though it's possible to construct fractional permission variables out of this
let slprop_ref = PulseCore.Action.slprop_ref
let null_slprop_ref = PulseCore.Action.null_slprop_ref
let slprop_ref_pts_to x y = PulseCore.Action.slprop_ref_pts_to x y
let on_slprop_ref_pts_to_eq l x y = Sep.on_slprop_ref_pts_to_eq l x y
let slprop_ref_alloc x = A.slprop_ref_alloc x
let slprop_ref_share x #y = A.slprop_ref_share x y
let slprop_ref_gather x #y1 #y2 = A.slprop_ref_gather x y1 y2

//////////////////////////////////////////////////////////////////////
// Mask-changing actions
//////////////////////////////////////////////////////////////////////
let action = M.action
let gaction = M.gaction
let return_action = M.return_action
let bind_action = M.bind_action
let frame_action = M.frame_action
let lift_atomic_action = M.lift_atomic_action
let lift_ghost_action = M.lift_ghost_action
let ghost_to_action = M.ghost_to_action
let bind_gaction = M.bind_gaction
let frame_gaction = M.frame_gaction
let action_to_ghost = M.action_to_ghost
let sub_gaction = M.sub_gaction
let reindex_gaction = M.reindex_gaction
let localize_gaction = M.localize_gaction
let finish_gaction = M.finish_gaction
let run_action = M.run_action
let run_closed_action = M.run_closed_action

//////////////////////////////////////////////////////////////////////////
// Some basic actions and ghost operations
//////////////////////////////////////////////////////////////////////////

let fork_core pre #l f =
  let l' = l in // TODO
  PulseCore.Action.fork_div l l' (f l')

let rewrite p q (pf:squash (slprop_equiv p q))
  : stt_ghost unit emp_inames p (fun _ -> q)
  = slprop_equiv_elim p q;
    A.noop q

#push-options "--no_tactics"
let rewrite_by (p:slprop) (q:slprop) 
               (t:unit -> T.Tac unit)
               (_:unit { T.with_tactic t (slprop_equiv p q) })
  : stt_ghost unit emp_inames p (fun _ -> q)
  = let pf : squash (slprop_equiv p q) = T.by_tactic_seman t (slprop_equiv p q) in
    rewrite p q (coerce_eq () pf)
#pop-options

let elim_pure_explicit p = A.elim_pure p
let elim_pure _ #p = A.elim_pure p
let intro_pure p _ = A.intro_pure p ()
let elim_exists #a p = A.elim_exists p
let intro_exists #a p e = A.intro_exists p e
let intro_exists_erased #a p e = A.intro_exists p e

let stt_ghost_reveal a x = A.ghost_reveal a x
let stt_admit _ _ _ = admit () //intentional
let stt_atomic_admit _ _ _ = admit () //intentional
let stt_ghost_admit _ _ _ = admit () //intentional

    
let assert_ (p:slprop) = A.noop p
let assume_ (p:slprop) = admit() //intentional
let drop_ (p:slprop) = A.drop p

let unreachable (_:squash False)
  = FStar.Pervasives.false_elim ()

let as_atomic #a pre post e = admit () // intentional since it is an assumption

let unfold_check_opens = ()

let pulse_unfold = ()
let pulse_eager_unfold = ()
