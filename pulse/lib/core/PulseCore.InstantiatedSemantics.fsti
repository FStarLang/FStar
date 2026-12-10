(*
   Copyright 2024 Microsoft Research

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
module PulseCore.InstantiatedSemantics
open PulseCore.IndirectionTheorySep
open Pulse.Lib.Loc
include PulseCore.IndirectionTheorySep { on, loc, somewhere }
[@@erasable]
let slprop : Type u#4 = slprop
val timeless (p:slprop) : prop
val emp : slprop
val pure (p:prop) : slprop
val ( ** ) (p q : slprop) : slprop
val ( exists* ) (#a:Type u#a) (p: a -> slprop) : slprop
val implies (p q : slprop) : prop
val later_credit (n:nat) : slprop
val later (p:slprop) : slprop
val equiv (p q:slprop) : slprop

val later_credit_add (a b: nat)
: Lemma (later_credit (a + b) == later_credit a ** later_credit b)

val later_credit_zero () : Lemma (later_credit 0 == emp)

// val timeless (p:slprop) : prop
// val timeless_slprops ()
// : squash (
//     (timeless emp) /\
//     (forall p. timeless p) /\
//     (forall p q. timeless p /\ timeless q ==> timeless (p ** q)) /\
//     (forall (a:Type u#a) (p: a -> slprop). 
//             (forall x. timeless (p x)) ==> timeless (op_exists_Star p))
//   )

[@@ erasable]
val iref : Type0
val inv (i:iref) (p:slprop) : slprop

val slprop_equiv (p q:slprop) : prop

val slprop_equiv_refl (p:slprop)
: slprop_equiv p p

val slprop_equiv_elim (p q:slprop)
: Lemma (p `slprop_equiv` q <==> p==q)

val slprop_equiv_unit (x:slprop)
: slprop_equiv (emp ** x) x

val slprop_equiv_comm (p1 p2:slprop)
: slprop_equiv (p1 ** p2) (p2 ** p1)

val slprop_equiv_assoc (p1 p2 p3:slprop)
: slprop_equiv (p1 ** p2 ** p3) (p1 ** (p2 ** p3))

val slprop_equiv_exists 
    (#a:Type)
    (p q: a -> slprop)
    (_:squash (forall x. slprop_equiv (p x) (q x)))
: slprop_equiv (op_exists_Star p) (op_exists_Star q)

(* Total computations: when run in a state satisfying [pre] (and with
   enough budget), they always terminate, returning [x:a] in a state
   satisfying [post x]. *)
val stt ([@@@strictly_positive] a:Type u#a) 
        (pre:slprop)
        ([@@@strictly_positive] post:a -> slprop)
: Type u#(max 4 a)

val return (#a:Type u#a) (x:a) (p:a -> slprop)
: stt a (p x) p

val bind
    (#a:Type u#a) (#b:Type u#b)
    (#pre1:slprop) (#post1:a -> slprop) (#post2:b -> slprop)
    (e1:stt a pre1 post1)
    (e2:(x:a -> stt b (post1 x) post2))
: stt b pre1 post2

val frame
  (#a:Type u#a)
  (#pre:slprop) (#post:a -> slprop)
  (frame:slprop)
  (e:stt a pre post)
: stt a (pre ** frame) (fun x -> post x ** frame)

let slprop_post_equiv #a (p q:a -> slprop)
: prop
= forall x. slprop_equiv (p x) (q x)

val conv (#a:Type u#a)
         (pre1:slprop)
         (pre2:slprop)
         (post1:a -> slprop)
         (post2:a -> slprop)
         (pf1:slprop_equiv pre1 pre2)
         (pf2:slprop_post_equiv post1 post2)
: Lemma (stt a pre1 post1 == stt a pre2 post2)

val sub (#a:Type u#a)
        (#pre1:slprop)
        (pre2:slprop)
        (#post1:a -> slprop)
        (post2:a -> slprop)
        (pf1:slprop_equiv pre1 pre2)
        (pf2:slprop_post_equiv post1 post2)
        (e:stt a pre1 post1)
: stt a pre2 post2

(* Possibly divergent computations: when run in a state satisfying [pre],
   they may loop forever, but if they return [x:a], the final state
   satisfies [post x]. *)
val stt_div ([@@@strictly_positive] a:Type u#a) 
        (pre:slprop)
        ([@@@strictly_positive] post:a -> slprop)
: Type0

val return_div (#a:Type u#a) (x:a) (p:a -> slprop)
: stt_div a (p x) p

val bind_div
    (#a:Type u#a) (#b:Type u#b)
    (#pre1:slprop) (#post1:a -> slprop) (#post2:b -> slprop)
    (e1:stt_div a pre1 post1)
    (e2:(x:a -> stt_div b (post1 x) post2))
: stt_div b pre1 post2

val frame_div
  (#a:Type u#a)
  (#pre:slprop) (#post:a -> slprop)
  (frame:slprop)
  (e:stt_div a pre post)
: stt_div a (pre ** frame) (fun x -> post x ** frame)

val conv_div (#a:Type u#a)
         (pre1:slprop)
         (pre2:slprop)
         (post1:a -> slprop)
         (post2:a -> slprop)
         (pf1:slprop_equiv pre1 pre2)
         (pf2:slprop_post_equiv post1 post2)
: Lemma (stt_div a pre1 post1 == stt_div a pre2 post2)

val sub_div (#a:Type u#a)
        (#pre1:slprop)
        (pre2:slprop)
        (#post1:a -> slprop)
        (post2:a -> slprop)
        (pf1:slprop_equiv pre1 pre2)
        (pf2:slprop_post_equiv post1 post2)
        (e:stt_div a pre1 post1)
: stt_div a pre2 post2

val lift_div (#a:Type u#a) (#pre:slprop) (#post:a -> slprop)
             (e:stt a pre post)
: stt_div a pre post

val fork #p0 (f0:stt unit p0 (fun _ -> emp))
: stt unit p0 (fun _ -> emp)

val fork_div #p0 (f0:stt_div unit p0 (fun _ -> emp))
: stt_div unit p0 (fun _ -> emp)

val hide_div #a #pre #post (f:unit -> Dv (stt_div a pre post))
: stt_div a pre post
