module PulseCore.IndirectionTheoryActions

(**
Framed semantic actions over the indirection model's invariant resource.

Ordinary actions preserve the ambient `except` mask. The logical-atomicity
library separately defines paired-mask actions and reuses intro_read_inv'
and elim_read_inv to redistribute one invariant body. These are existing
proved interpretation lemmas, exposed here without bypassing the later
guard, locality, or positive-step-index conditions of the invariant model.
*)

module PM = PulseCore.MemoryAlt
module HST = PulseCore.HoareStateMonad
open PulseCore.IndirectionTheorySep
open Pulse.Lib.Loc

(* GHOST actions do not change the concrete state or the budget;
   ATOMIC actions may change the concrete state, but preserve the budget;
   BUY actions may additionally consume one unit of budget (used only to buy later credits) *)
type action_kind =
| GHOST
| ATOMIC
| BUY

let _ACTION 
  (a:Type u#a)
  (ak:action_kind)
  (except:inames)
  (expects:slprop)
  (provides: a -> GTot slprop)
  (frame:slprop)
= HST.st #full_mem a
    (requires fun m0 ->
        budget m0 >= 0 /\ (~(GHOST? ak) ==> budget m0 > 0) /\
        inames_ok except m0 /\
        interp (expects `star` frame `star` mem_invariant except m0) m0)
    (ensures fun m0 x m1 ->
        budget m0 - budget m1 <= 1 /\
        (~(BUY? ak) ==> budget m0 == budget m1) /\
        (GHOST? ak ==> is_ghost_action m0 m1 /\ budget m0 == budget m1) /\
        inames_ok except m1 /\
        interp (provides x `star` frame `star` mem_invariant except m1) m1 )

let _act_except 
    (a:Type u#a)
    (ak:action_kind)
    (except:inames)
    (expects:slprop)
    (provides: a -> GTot slprop)
 : Type u#(max a 4) 
 = frame:slprop -> _ACTION a ak except expects provides frame
let ghost_act a = _act_except a GHOST
let act a = _act_except a ATOMIC

val lift_mem_action #a #mg #ex #pre #post
                   (_:PM._pst_action_except a mg pre post)
: _act_except a (if mg then GHOST else ATOMIC) ex (lift pre) (fun x -> lift (post x))


val later_intro (e:inames) (p:slprop) 
: ghost_act unit e p (fun _ -> later p)

val later_elim (e:inames) (p:slprop) 
: ghost_act unit e (later p `star` later_credit 1) (fun _ -> p)

val implies_elim (e:inames) (p: slprop) (q:slprop { implies p q })
: ghost_act unit e p (fun _ -> q)

val buy (e:inames)
: _act_except unit BUY e emp (fun _ -> later_credit 1)

val dup_inv (e:inames) (i:iref) (p:slprop)
: ghost_act unit e 
    (inv i p) 
    (fun _ -> inv i p `star` inv i p)

(** Closing direction: turn a localized, later-guarded body into read_inv i
at the same memory, retaining the handle and arbitrary frame. The paired-
mask model then puts this resource back into its ambient mem_invariant. *)
val intro_read_inv' (i:iref) (p frame:slprop) (m:mem)
  : Lemma
      (requires iname_ok i m /\ level m > 0 /\
        interp (inv i p `star` somewhere (later p) `star` frame) m)
      (ensures interp (inv i p `star` read_inv i m `star` frame) m)

(** Opening direction: expose somewhere (later p) from read_inv i, preserving
the handle and frame. This does not yield plain p or eliminate a later;
the ordinary-invariant adapter must supply locality transport and a credit. *)
val elim_read_inv (i:iref) (p frame:slprop) (m:mem)
  : Lemma
      (requires iname_ok i m /\ level m > 0 /\
        interp (inv i p `star` read_inv i m `star` frame) m)
      (ensures interp (inv i p `star` somewhere (later p) `star` frame) m)

val fresh_invariant (e:inames) (p:slprop) (ctx:inames { Pulse.Lib.GhostSet.is_finite ctx })
: ghost_act
   (i:iref{~(GhostSet.mem i ctx)})
   e
   p
   (fun i -> inv i p)

val new_invariant (e:inames) (p:slprop)
: ghost_act iref e p (fun i -> inv i p)

val inames_live_inv (e:inames) (i:iref) (p:slprop)
: ghost_act unit e (inv i p) (fun _ -> inv i p `star` inames_live (single i))

val with_invariant (#a:Type)
                   (#fp:slprop)
                   (#fp':a -> slprop)
                   (#opened_invariants:inames)
                   (#p:slprop)
                   (#ak:action_kind)
                   (i:iref{not (mem_inv opened_invariants i)})
                   (f:_act_except a ak
                        (add_inv opened_invariants i) 
                        (somewhere (later p) `star` fp)
                        (fun x -> somewhere (later p) `star` fp' x))
: _act_except a ak opened_invariants 
      (inv i p `star` fp)
      (fun x -> inv i p `star` fp' x)

val invariant_name_identifies_invariant  (e:inames) (i: iref) (p q: slprop)
: ghost_act unit e 
     (inv i p `star` inv i q)
     (fun _ -> inv i p `star` inv i q `star` later (equiv p q))

val frame (#a:Type)
          (#ak:action_kind)
          (#opened_invariants:inames)
          (#pre:slprop)
          (#post:a -> slprop)
          (frame:slprop)
          ($f:_act_except a ak opened_invariants pre post)
: _act_except a ak opened_invariants (pre `star` frame) (fun x -> post x `star` frame)

open FStar.Ghost
val witness_exists (#opened_invariants:_) (#a:_) (p:a -> slprop)
: ghost_act (erased a) opened_invariants
           (op_exists_Star p)
           (fun x -> p x)

val intro_exists (#opened_invariants:_) (#a:_) (p:a -> slprop) (x:erased a)
: ghost_act unit opened_invariants
  (p x)
  (fun _ -> op_exists_Star p)

val elim_pure (#opened_invariants:_) (p:prop)
: ghost_act (u:unit{p}) opened_invariants (pure p) (fun _ -> emp)

val intro_pure (#opened_invariants:_) (p:prop) (_:squash p)
: ghost_act unit opened_invariants emp (fun _ -> pure p)

val drop (#opened_invariants:_) (p:slprop)
: ghost_act unit opened_invariants p (fun _ -> emp)

val lift_ghost
      (#a:Type)
      #opened_invariants #p #q
      (ni_a:PM.non_info a)
      (f:erased (ghost_act a opened_invariants p q))
: ghost_act a opened_invariants p q

val equiv_refl #opened_invariants (a:slprop)
: ghost_act unit opened_invariants emp (fun _ -> equiv a a)

val equiv_dup #opened_invariants (a b:slprop)
: ghost_act unit opened_invariants (equiv a b) (fun _ -> equiv a b `star` equiv a b)

val equiv_trans #opened_invariants (a b c:slprop)
: ghost_act unit opened_invariants (equiv a b `star` equiv b c) (fun _ -> equiv a c)

val equiv_elim #opened_invariants (a b:slprop)
: ghost_act unit opened_invariants (a `star` equiv a b) (fun _ -> b)

val slprop_ref_alloc #o (y: slprop)
: ghost_act slprop_ref o emp fun x -> slprop_ref_pts_to x y

val slprop_ref_share #o (x:slprop_ref) (y:slprop)
: ghost_act unit o (slprop_ref_pts_to x y) fun _ -> slprop_ref_pts_to x y `star` slprop_ref_pts_to x y

val slprop_ref_gather #o (x:slprop_ref) (y1 y2: slprop)
: ghost_act unit o (slprop_ref_pts_to x y1 `star` slprop_ref_pts_to x y2) fun _ -> slprop_ref_pts_to x y1 `star` later (equiv y1 y2)
