(*
   Copyright 2025 Microsoft Research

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

module Pulse.Lib.Array.Core
open Pulse.Class.PtsTo
open Pulse.Lib.SmallType
open Pulse.Lib.Send
#lang-pulse
open Pulse.Main
open Pulse.Lib.Core
open PulseCore.FractionalPermission
open FStar.Ghost
module SZ = FStar.SizeT
module Seq = FStar.Seq
open FStar.PCM
module Frac = Pulse.Lib.PCM.Fraction
module PM = Pulse.Lib.PCM.Map
open Pulse.Lib.PCM.Array
module PA = Pulse.Lib.PCM.Array
open Pulse.Lib.PCMReference
open Pulse.Class.Duplicable


/// An abstract type to represent a base array (whole allocation
/// unit), exposed for proof purposes only
[@@erasable]
noeq type base_t : Type0 = {
  base_len: base_len:nat { SZ.fits base_len };
  base_ref: base_ref:core_pcm_ref {
    base_ref == null_core_pcm_ref ==> base_len == 0
  };
}

let univ_vis : visibility = fun _ -> dummy_loc

noeq
type array' : Type0 = {
  base_len: base_len:Ghost.erased nat { SZ.fits base_len };
  base_ref: base_ref:core_pcm_ref {
    base_ref == null_core_pcm_ref ==> base_len == hide 0
  };
  offset: offset: nat { offset <= base_len };
  length: length:Ghost.erased nat {offset + length <= base_len };
  alloc_loc: alloc_loc:loc_id { base_ref == null_core_pcm_ref ==> alloc_loc == dummy_loc };
  vis: vis:visibility { base_ref == null_core_pcm_ref ==> vis == univ_vis };
}
let array elt = array'

let null_array' : array' = {
  base_len = 0;
  base_ref = null_core_pcm_ref;
  offset = 0;
  length = 0;
  alloc_loc = dummy_loc;
  vis = univ_vis;
}

let length (#elt: Type) (a: array elt) = a.length
let base_of #t (a: array t) : base_t = { base_len = a.base_len; base_ref = a.base_ref }
let offset_of #t (a: array t) : GTot nat = a.offset

let is_full_array (#elt: Type) (a: array elt) : Tot prop =
  length a == reveal a.base_len

let null #a : array a = null_array'
let is_null a = is_null_core_pcm_ref a.base_ref

let pcm (elt: Type) (len: erased nat) =
  PA.pcm (option elt & loc_id) len

let lptr_of #elt (a: array elt) : pcm_ref (pcm elt a.base_len) =
  a.base_ref

[@@noextract_to "krml"]
let mk_carrier_f #elt (off: nat) (len: nat) (f: perm) (v: Seq.seq (option elt)) (mask: nat -> bool) (l: loc_id) :
    index_t len -> Pulse.Lib.PCM.Fraction.fractional (option elt & loc_id) = fun i ->
  if off <= i && i < off + Seq.length v && mask (i - off) then
    Some ((Seq.index v (i - off), l), f)
  else
    None

let carrier elt len = carrier (option elt & loc_id) len

[@@noextract_to "krml"]
let mk_carrier #elt (off: nat) (len: nat) (f: perm) (v: Seq.seq (option elt)) (mask: nat -> bool) (l: loc_id) : carrier elt len =
  Map.map_literal (mk_carrier_f off len f v mask l)

irreducible let pull_mask (f: nat -> prop) (len: nat) : Ghost (nat -> bool) (requires True)
    (ensures fun res -> forall i. res i <==> i >= len \/ f i) =
  let s = Seq.init_ghost len fun i -> (f i <: bool) in
  fun i -> if i < len then Seq.index s i else true

let mk_carrier' #t (a: array t) (f: perm) (v: Seq.seq (option t)) (mask: nat -> prop) (l: loc_id) : GTot (carrier t a.base_len) =
  mk_carrier a.offset a.base_len f v (pull_mask mask a.length) l

let mask_nonempty (mask: nat -> prop) (len: nat) : prop =
  exists i. mask i /\ i < len

let pts_to_mask (#t: Type u#a) ([@@@mkey] a: array t) (#[full_default()] f: perm) (v: Seq.seq (option t)) (mask: nat -> prop) : slprop =
  exists* l. loc l **
  pcm_pts_to (lptr_of a) (mk_carrier' a f v mask (a.vis l)) **
  pure (Seq.length v == reveal a.length /\ (mask_nonempty mask a.length ==> f <=. 1.0R))

let loc_id_of_array #a (x:array a) = x.alloc_loc

let visibility_of_array #a (x:array a) : visibility = x.vis

ghost fn is_send_across_pts_to_mask' u#a (#t: Type u#a) a f v mask : is_send_across (visibility_of_array a) (pts_to_mask #t a #f v mask) = l1 l2 {
  ghost_impersonate l1 (on l1 (pts_to_mask a #f v mask)) (on l2 (pts_to_mask a #f v mask)) fn _ {
    on_elim _;
    unfold pts_to_mask; with l'. _;
    loc_gather l1 #l';
    ghost_impersonate l2
      (pcm_pts_to (lptr_of a) (mk_carrier' a f v mask (a.vis l1)) **
        pure (Seq.length v == reveal a.length /\ (mask_nonempty mask a.length ==> f <=. 1.0R)))
      (on l2 (pts_to_mask a #f v mask))
      fn _ {
        fold pts_to_mask a #f v mask;
        on_intro (pts_to_mask a #f v mask)
      }
  }
}
let is_send_across_pts_to_mask = is_send_across_pts_to_mask'

ghost fn is_send_pts_to_mask' u#a (#t: Type u#a) a #f v mask : is_send (pts_to_mask #t a #f v mask) = l1 l2 {
  is_send_across_pts_to_mask #t a f v mask l1 l2;
}
let is_send_pts_to_mask = is_send_pts_to_mask'

ghost fn placeless_empty_pts_to_mask' u#a (#t: Type u#a)
    (arr: array t) (f: perm) (v: Seq.seq (option t))
    : placeless (pts_to_mask arr #f v (fun _ -> False)) = l1 l2 {
  ghost_impersonate l1
    (on l1 (pts_to_mask arr #f v (fun _ -> False)))
    (on l2 (pts_to_mask arr #f v (fun _ -> False)))
    fn _ {
      on_elim (pts_to_mask arr #f v (fun _ -> False));
      unfold pts_to_mask;
      with l'. _;
      loc_gather l1 #l';
      assert pure (
        mk_carrier' arr f v (fun _ -> False) (arr.vis l1) `Map.equal`
        mk_carrier' arr f v (fun _ -> False) (arr.vis l2));
      ghost_impersonate l2
        (pcm_pts_to (lptr_of arr)
          (mk_carrier' arr f v (fun _ -> False) (arr.vis l2)) **
          pure (Seq.length v == reveal arr.length))
        (on l2 (pts_to_mask arr #f v (fun _ -> False)))
        fn _ {
          fold pts_to_mask arr #f v (fun _ -> False);
          on_intro (pts_to_mask arr #f v (fun _ -> False));
        };
    };
}
let placeless_empty_pts_to_mask = placeless_empty_pts_to_mask'

let aux #t (a: array t) f (v: Seq.seq (option t)) mask =
  (Seq.length v == reveal a.length /\ (mask_nonempty mask a.length ==> f <=. 1.0R))
let pts_to_mask_timeless #t a f v mask =
  assert_norm (pts_to_mask #t a #f v mask ==
    exists* l. loc l **
    pcm_pts_to (lptr_of a) (mk_carrier' a f v mask (a.vis l)) **
    pure (aux a f v mask));
  assert (timeless (pts_to_mask #t a #f v mask))

ghost
fn pts_to_mask_props u#a (#t: Type u#a) (a:array t) (#p:perm) #x #mask
  preserves pts_to_mask a #p x mask
  ensures pure (length a == Seq.length x)
  ensures pure (mask_nonempty mask (length a) ==> p <=. 1.0R)
  ensures pure (~(is_null a))
{
  unfold pts_to_mask a #p x mask;
  pts_to_not_null (lptr_of a) _;
  fold pts_to_mask a #p x mask;
}

ghost
fn pts_to_mask_len u#a (#t: Type u#a) (a:array t) (#p:perm) #x #mask
  preserves pts_to_mask a #p x mask
  ensures pure (length a == Seq.length x)
{
  pts_to_mask_props a;
}

ghost
fn pts_to_mask_perm_bound u#a (#t: Type u#a) (arr: array t) #p #s #mask
  preserves pts_to_mask arr #p s mask
  requires pure (exists (i: nat). i < Seq.length s /\ mask i)
  ensures pure (p <=. 1.0R)
{
  pts_to_mask_props arr;
}

ghost
fn pts_to_mask_not_null u#a (#a: Type u#a) #p (r:array a) #v #mask
  preserves pts_to_mask r #p v mask
  ensures pure (not (is_null r))
{
  pts_to_mask_props r;
}

ghost fn mask_vext u#a (#t: Type u#a) (arr: array t) #f #v v' #mask
  requires pts_to_mask arr #f v mask
  requires pure (Seq.length v' == Seq.length v /\
    (forall (i: nat). mask i /\ i < Seq.length v ==> Seq.index v i == Seq.index v' i))
  ensures pts_to_mask arr #f v' mask
{
  unfold pts_to_mask arr #f v mask;
  with l. assert loc l;
  assert pure (mk_carrier' arr f v mask (arr.vis l) `Map.equal` mk_carrier' arr f v' mask (arr.vis l));
  fold pts_to_mask arr #f v' mask;
}

ghost fn mask_mext u#a (#t: Type u#a) (arr: array t) #f #v #mask (mask': nat -> prop)
  requires pts_to_mask arr #f v mask
  requires pure (forall (i: nat). i < Seq.length v ==> (mask i <==> mask' i))
  ensures pts_to_mask arr #f v mask'
{
  unfold pts_to_mask arr #f v mask;
  with l. assert loc l;
  assert pure (mk_carrier' arr f v mask (arr.vis l) `Map.equal` mk_carrier' arr f v mask' (arr.vis l));
  fold pts_to_mask arr #f v mask';
}

ghost fn mask_empty_perm u#a (#t: Type u#a) (arr: array t) #f #v #mask (f': perm)
  requires pts_to_mask arr #f v mask
  requires pure (forall (i: nat). i < Seq.length v ==> ~(mask i))
  ensures pts_to_mask arr #f' v mask
{
  unfold pts_to_mask arr #f v mask;
  with l. assert loc l;
  assert pure (mk_carrier' arr f v mask (arr.vis l) `Map.equal` mk_carrier' arr f' v mask (arr.vis l));
  fold pts_to_mask arr #f' v mask;
}

ghost fn mask_ext u#a (#t: Type u#a) (arr: array t) #f #v #mask v' (mask': nat -> prop)
  requires pts_to_mask arr #f v mask
  requires pure (forall (i: nat). i < Seq.length v ==> (mask i <==> mask' i))
  requires pure (Seq.length v' == Seq.length v /\
    (forall (i: nat). mask i /\ i < Seq.length v ==> Seq.index v i == Seq.index v' i))
  ensures pts_to_mask arr #f v' mask'
{
  mask_vext arr v';
  mask_mext arr mask';
}

[@@noextract_to "krml"]
fn mask_alloc_with_vis u#a (elt: Type u#a) {| small_type u#a |} 
      (n: SZ.t) (#l:loc_id)
      (vis:visibility)
  requires loc l
  returns a: array elt
  ensures exists* (s : Seq.seq (option elt)).
    pure (Seq.length s == SZ.v n) **
    pts_to_mask a s (fun _ -> True)
  ensures pure (
    length a == SZ.v n /\
    is_full_array a /\
    visibility_of_array a == vis /\
    loc_id_of_array a == l)
{
  let v = mk_carrier #elt 0 (SZ.v n) 1.0R (Seq.create (SZ.v n) None) (fun _ -> true) (vis l);
  FStar.PCM.compatible_refl (pcm elt (SZ.v n)) v;
  let b = alloc #_ #(pcm elt (SZ.v n)) v;
  pts_to_not_null b _;
  let arr: array elt = { base_ref = b; base_len = SZ.v n; length = SZ.v n; offset = 0; alloc_loc = l; vis };
  rewrite each b as lptr_of arr;
  assert pure (v `Map.equal` mk_carrier' arr 1.0R (Seq.create (SZ.v n) None) (fun _ -> l_True) (vis l));
  rewrite each (hide (SZ.v n) <: (x:Ghost.erased nat { SZ.fits x })) as arr.base_len;
  fold pts_to_mask arr (Seq.create (SZ.v n) None) (fun _ -> l_True);
  arr
}

noextract inline_for_extraction
fn mask_alloc u#a (elt: Type u#a) {| small_type u#a |} (n: SZ.t)
  returns a: array elt
  ensures exists* (s : Seq.seq (option elt)).
    pure (Seq.length s == SZ.v n) **
    pts_to_mask a s (fun _ -> True)
  ensures pure (length a == SZ.v n /\ is_full_array a /\ visibility_of_array a == process_of)
{
  let l = loc_get ();
  let arr = mask_alloc_with_vis elt n process_of;
  arr
}

[@@noextract_to "krml"]
fn mask_free u#a (#elt: Type u#a) (a: array elt) (#s: erased _) #mask
  requires pts_to_mask a s mask
  requires pure (forall i. mask i)
  requires pure (is_full_array a)
{
  drop_ (pts_to_mask a s mask);
}

irreducible
let get_mask_idx (m: nat->prop) (l: nat) : GTot (i: nat { mask_nonempty m l ==> i < l /\ m i }) =
  indefinite_description fun i -> mask_nonempty m l ==> i < l /\ m i

ghost fn pcm_rw u#a (#t: Type u#a)
    (a1: array t) p1 s1 m1
    (a2: array t) p2 s2 m2
  requires pts_to_mask #t a1 #p1 s1 m1
  requires pure (
    a1.base_len == a2.base_len /\
    a1.base_ref == a2.base_ref /\
    a1.alloc_loc == a2.alloc_loc /\ a1.vis == a2.vis /\
    reveal a2.length == Seq.length s2 /\
    (forall l. mk_carrier' a1 p1 s1 m1 l `Map.equal` mk_carrier' a2 p2 s2 m2 l)
  )
  ensures pts_to_mask #t a2 #p2 s2 m2
{
  unfold pts_to_mask a1 #p1 s1 m1;
  with l. assert loc l;
  rewrite each lptr_of a1 as lptr_of a2;
  let i = get_mask_idx m2 (length a2);
  assert pure (mask_nonempty m2 (length a2) ==>
    Map.sel (mk_carrier' a2 p2 s2 m2 (process_of l)) (i + a2.offset) == Some ((Seq.index s2 i, process_of l), p2));
  rewrite each a1.base_len as a2.base_len;
  fold pts_to_mask a2 #p2 s2 m2;
}

ghost fn pcm_share u#a (#t: Type u#a) #l
    (a: array t) p s m
    (a1: array t) p1 s1 m1
    (a2: array t) p2 s2 m2
  requires loc l
  requires pts_to_mask a #p s m
  requires pure (Seq.length s1 == a1.length)
  requires pure (Seq.length s2 == a2.length)
  requires pure (
    a1.base_len == a.base_len /\ a2.base_len == a.base_len /\
    a1.base_ref == a.base_ref /\ a2.base_ref == a.base_ref /\
    a1.alloc_loc == a.alloc_loc /\ a1.vis == a.vis /\
    a2.alloc_loc == a.alloc_loc /\ a2.vis == a.vis /\
    composable (mk_carrier' a1 p1 s1 m1 (a1.vis l)) (mk_carrier' a2 p2 s2 m2 (a2.vis l)) /\
    compose (mk_carrier' a1 p1 s1 m1 (a1.vis l)) (mk_carrier' a2 p2 s2 m2 (a2.vis l))
      `Map.equal` mk_carrier' a p s m (a.vis l)
  )
  ensures pts_to_mask a1 #p1 s1 m1
  ensures pts_to_mask a2 #p2 s2 m2
{
  unfold pts_to_mask a #p s m; with l'. _;
  loc_gather l #l';
  share (lptr_of a) (mk_carrier' a1 p1 s1 m1 (a1.vis l)) (mk_carrier' a2 p2 s2 m2 (a2.vis l));
  rewrite
    pcm_pts_to (lptr_of a) (mk_carrier' a1 p1 s1 m1 (a1.vis l)) as
    pcm_pts_to (lptr_of a1) (mk_carrier' a1 p1 s1 m1 (a1.vis l));
  rewrite
    pcm_pts_to (lptr_of a) (mk_carrier' a2 p2 s2 m2 (a2.vis l)) as
    pcm_pts_to (lptr_of a2) (mk_carrier' a2 p2 s2 m2 (a2.vis l));
  let i1 = get_mask_idx m1 (length a1);
  let i2 = get_mask_idx m2 (length a2);
  assert pure (mask_nonempty m1 (length a1) ==>
    Some? (Map.sel (mk_carrier' a p s m (a.vis l)) (i1 + a1.offset)));
  assert pure (mask_nonempty m2 (length a2) ==>
    Some? (Map.sel (mk_carrier' a p s m (a.vis l)) (i2 + a2.offset)));
  // Both `fold`s below need the permission bound; leaving the `m1` side to Z3
  // was unstable (it flipped to `canceled` under renamings of the gensym'd
  // universe variables in the encoding), so state it explicitly, symmetrically
  // with the `m2` side.
  assert pure (mask_nonempty m1 (length a1) ==> p1 <=. 1.0R);
  assert pure (mask_nonempty m2 (length a2) ==> p2 <=. 1.0R);
  fold pts_to_mask a1 #p1 s1 m1;
  fold pts_to_mask a2 #p2 s2 m2;
}

ghost fn pcm_gather u#a (#t: Type u#a) #l
    (a: array t) p s m
    p1 s1 m1
    p2 s2 m2
  requires loc l
  requires pure (Seq.length s == a.length)
  requires pure (
    composable (mk_carrier' a p1 s1 m1 (a.vis l)) (mk_carrier' a p2 s2 m2 (a.vis l)) ==>
    compose (mk_carrier' a p1 s1 m1 (a.vis l)) (mk_carrier' a p2 s2 m2 (a.vis l))
      `Map.equal` mk_carrier' a p s m (a.vis l)
  )
  requires pts_to_mask a #p1 s1 m1
  requires pts_to_mask a #p2 s2 m2
  ensures pts_to_mask a #p s m
  ensures pure (
    composable (mk_carrier' a p1 s1 m1 (a.vis l)) (mk_carrier' a p2 s2 m2 (a.vis l)) /\
    compose (mk_carrier' a p1 s1 m1 (a.vis l)) (mk_carrier' a p2 s2 m2 (a.vis l))
      `Map.equal` mk_carrier' a p s m (a.vis l)
  )
{
  unfold pts_to_mask a #p1 s1 m1; with l'. _;
  loc_gather l #l'; rewrite each l' as l;
  unfold pts_to_mask a #p2 s2 m2; with l'. _;
  loc_gather l #l'; rewrite each l' as l;
  gather (lptr_of a) (mk_carrier' a p1 s1 m1 (a.vis l)) (mk_carrier' a p2 s2 m2 (a.vis l));
  let i = get_mask_idx m (length a);
  assert pure (mask_nonempty m a.length ==>
    Map.sel (mk_carrier' a p s m (a.vis l)) (i + a.offset) == Some ((Seq.index s i, a.vis l), p));
  fold pts_to_mask a #p s m;
}

ghost
fn mask_share_gen u#a (#a: Type u#a) (arr:array a) #s #p (p1: perm) (p2: perm) #mask
  requires pts_to_mask arr #p s mask
  requires pure ((p <: real) == p1 +. p2)
  ensures pts_to_mask arr #p1 s mask
  ensures pts_to_mask arr #p2 s mask
{
  loc_get ();
  pts_to_mask_props arr;
  pcm_share
    arr p s mask
    arr p1 s mask
    arr p2 s mask;
}

ghost
fn mask_share u#a (#a: Type u#a) (arr:array a) #s #p #mask
  requires pts_to_mask arr #p s mask
  ensures pts_to_mask arr #(p /. 2.0R) s mask
  ensures pts_to_mask arr #(p /. 2.0R) s mask
{
  mask_share_gen arr #s #p (p /. 2.0R) (p /. 2.0R) #mask
}

[@@allow_ambiguous]
ghost fn mask_gather u#a (#t: Type u#a) (arr: array t) #p1 #p2 #s1 #s2 #mask1 #mask2
  requires pts_to_mask arr #p1 s1 mask1
  requires pts_to_mask arr #p2 s2 mask2
  requires pure (forall i. mask1 i <==> mask2 i)
  ensures exists* (v: Seq.seq (option t)). pts_to_mask arr #(p1 +. p2) v mask1 **
    pure ((Seq.length v == Seq.length s1 /\ Seq.length v == Seq.length s2) /\
      (forall (i: nat). i < Seq.length v /\ mask1 i ==> Seq.index v i == Seq.index s1 i /\ Seq.index v i == Seq.index s2 i))
{
  let l = loc_get ();
  mask_mext arr #p2 #s2 mask1;
  pts_to_mask_props arr #p1 #s1 #mask1;
  pts_to_mask_props arr #p2 #s2 #mask1;
  pcm_gather
    arr (p1 +. p2) s1 mask1
    p1 s1 mask1
    p2 s2 mask1;
  assert pure (forall (i: nat). (i < Seq.length s1 /\ mask1 i) ==>
    Map.sel (mk_carrier' arr p1 s1 mask1 (arr.vis l)) (i + arr.offset) ==
      Some ((Seq.index s1 i, arr.vis l), p1));
  assert pure (forall (i: nat). (i < Seq.length s2 /\ mask1 i) ==>
    Map.sel (mk_carrier' arr p2 s2 mask1 (arr.vis l)) (i + arr.offset) ==
      Some ((Seq.index s2 i, arr.vis l), p2));
}

ghost fn split_mask u#a (#t: Type u#a) (arr: array t) #f #v #mask (pred: nat -> prop)
  requires pts_to_mask arr #f v mask
  ensures pts_to_mask arr #f v (mask_isect mask pred)
  ensures pts_to_mask arr #f v (mask_diff mask pred)
{
  loc_get ();
  pts_to_mask_props arr;
  pcm_share
    arr f v mask
    arr f v (mask_isect mask pred)
    arr f v (mask_diff mask pred);
}

let mix #t (v1: Seq.seq t) (v2: Seq.seq t { Seq.length v1 == Seq.length v2 }) (mask: nat -> prop) :
    GTot (res: Seq.seq t { Seq.length res == Seq.length v1 /\
      (forall (i: nat). i < Seq.length res ==>
        (mask i ==> Seq.index res i == Seq.index v1 i) /\
        (~(mask i) ==> Seq.index res i == Seq.index v2 i)) }) =
  Seq.init_ghost (Seq.length v1) fun i ->
    if mask i then Seq.index v1 i else Seq.index v2 i

[@@allow_ambiguous]
ghost fn join_mask u#a (#t: Type u#a) (arr: array t) #f #v1 #v2 #mask1 #mask2
  requires pts_to_mask arr #f v1 mask1
  requires pts_to_mask arr #f v2 mask2
  requires pure (forall i. ~(mask1 i /\ mask2 i))
  ensures exists* (v: Seq.seq (option t)).
    pts_to_mask arr #f v (fun i -> mask1 i \/ mask2 i) **
    pure (Seq.length v == Seq.length v1 /\ Seq.length v == Seq.length v2 /\
      (forall (i: nat). i < Seq.length v ==>
        (mask1 i ==> Seq.index v i == Seq.index v1 i) /\
        (mask2 i ==> Seq.index v i == Seq.index v2 i)))
{
  loc_get ();
  pts_to_mask_props arr #f #v1 #mask1;
  pts_to_mask_props arr #f #v2 #mask2;
  let v = mix v1 v2 mask1;
  with mask. assert pure (mask == (fun i -> mask1 i \/ mask2 i));
  pcm_gather
    arr f v mask
    f v1 mask1
    f v2 mask2;
}

[@@allow_ambiguous]
ghost fn join_mask' u#a (#t: Type u#a) (arr: array t) #f #v #mask1 #mask2
  requires pts_to_mask arr #f v mask1
  requires pts_to_mask arr #f v mask2
  requires pure (forall i. ~(mask1 i /\ mask2 i))
  ensures pts_to_mask arr #f v (fun i -> mask1 i \/ mask2 i)
{
  join_mask arr #f #v #v #mask1 #mask2;
  mask_vext arr v;
}

[@@allow_ambiguous]
ghost
fn pts_to_mask_injective_eq u#a (#a: Type u#a) #p0 #p1 #s0 #s1 #mask0 #mask1 (arr:array a)
  preserves pts_to_mask arr #p0 s0 mask0
  preserves pts_to_mask arr #p1 s1 mask1
  ensures pure (Seq.length s0 == Seq.length s1 /\
    (forall (i: nat). i < Seq.length s0 /\ mask0 i /\ mask1 i ==>
      Seq.index s0 i == Seq.index s1 i))
{
  unfold pts_to_mask arr #p0 s0 mask0; with l. _;
  unfold pts_to_mask arr #p1 s1 mask1; with l'. _;
  loc_gather l #l';
  gather (lptr_of arr) (mk_carrier' arr p0 s0 mask0 (arr.vis l)) (mk_carrier' arr p1 s1 mask1 (arr.vis l));
  share (lptr_of arr) (mk_carrier' arr p0 s0 mask0 (arr.vis l)) (mk_carrier' arr p1 s1 mask1 (arr.vis l));
  assert pure (forall (i: nat). i < Seq.length s0 /\ mask0 i ==>
    Map.sel (mk_carrier' arr p0 s0 mask0 (arr.vis l)) (i + arr.offset) == Some ((Seq.index s0 i, arr.vis l), p0));
  fold pts_to_mask arr #p0 s0 mask0;
  fold pts_to_mask arr #p1 s1 mask1;
}

[@@noextract_to "krml"]
fn mask_read u#a (#t: Type u#a) (a: array t) (i: SZ.t) #p (#s: erased (Seq.seq (option t)) { SZ.v i < Seq.length s }) #mask
  preserves pts_to_mask a #p s mask
  requires pure (mask (SZ.v i))
  requires pure (Some? (Seq.index s (SZ.v i)))
  returns res: t
  ensures pure (Some res == Seq.index s (SZ.v i))
{
  unfold pts_to_mask a #p s mask;
  with w. assert pcm_pts_to (lptr_of a) w;
  let v = read (lptr_of a) w (fun _ -> w);
  fold pts_to_mask a #p s mask;
  Some?.v (fst (fst (Some?.v (FStar.Map.sel v (a.offset + SZ.v i)))));
}

[@@noextract_to "krml"]
fn mask_write u#a (#t: Type u#a) (a: array t) (i: SZ.t) (v: t) (#s: erased (Seq.seq (option t)) { SZ.v i < Seq.length s }) #mask
  requires pts_to_mask a s mask
  requires pure (mask (SZ.v i))
  ensures pts_to_mask a (Seq.upd s (SZ.v i) (Some v)) mask
{
  unfold pts_to_mask a s mask;
  with l. assert loc l;
  with w. assert (pcm_pts_to (lptr_of a) w);
  write (lptr_of a) w _
      (PM.lift_frame_preserving_upd
        _ _
        (Frac.mk_frame_preserving_upd
          (Seq.index s (SZ.v i), a.vis l)
          (Some v, a.vis l)
        )
        _ (a.offset + SZ.v i));
  assert pure (
    Map.upd (mk_carrier' a 1.0R s mask (a.vis l)) (a.offset + SZ.v i) (Some ((Some v, a.vis l), 1.0R))
    `Map.equal`
    mk_carrier' a 1.0R (Seq.upd s (SZ.v i) (Some v)) mask (a.vis l)
  );
  fold pts_to_mask a (Seq.upd s (SZ.v i) (Some v)) mask;
}

[@@noextract_to "krml"]
let sub_impl #t (arr: array t) (i: nat) (j: erased nat { i <= j /\ j <= length arr }) : array t =
  { arr with offset = arr.offset + i; length = j - i }

let gsub #t (arr: array t) (i: nat) (j: nat { i <= j /\ j <= length arr }) : GTot (array t) =
  sub_impl arr i j

let gsub_null arr i j = ()

let length_gsub #t arr i j = ()
let offset_of_gsub #t arr i j = ()
let base_of_gsub #t arr i j = ()

let loc_id_of_array_gsub #t arr i j = ()
let visibility_of_array_gsub #t arr i j = ()

let same_base_null #t x y = ()

ghost fn gsub_intro u#a (#t: Type u#a) (arr: array t) #f #mask (i j: nat) (#v: erased (Seq.seq (option t)) { i <= j /\ j <= Seq.length v })
  requires pts_to_mask arr #f v mask
  requires pure (forall (k: nat). mask k /\ k < Seq.length v ==> i <= k /\ k < j)
  returns _: squash (length arr == Seq.length v)
  ensures pts_to_mask (gsub arr i j) #f (Seq.slice v i j) (fun k -> mask (k + i))
{
  pts_to_mask_props arr;
  pcm_rw
    arr f v mask
    (gsub arr i j) f (Seq.slice v i j) (fun k -> mask (k + i));
  ()
}

ghost fn gsub_elim u#a (#t: Type u#a) (arr: array t) #f (#mask: nat->prop) (i j: nat)
    (#v: erased (Seq.seq (option t)) { i <= j /\ j <= length arr })
  requires pts_to_mask (gsub arr i j) #f v mask
  returns _: squash (j - i == Seq.length v)
  ensures exists* (v': Seq.seq (option t)).
    pts_to_mask arr #f v' (fun k -> i <= k /\ k < j /\ mask (k - i)) **
    pure (Seq.length v' == length arr /\ (forall (k:nat). k < j - i ==> Seq.index v k == Seq.index v' (k + i)))
{
  pts_to_mask_props (gsub arr i j);
  let v' = Seq.init_ghost (length arr) (fun k ->
    if i <= k && k < j then Seq.index v (k - i) else None);
  pcm_rw
    (gsub arr i j) f v mask
    arr f v' (fun k -> i <= k /\ k < j /\ mask (k - i));
  ()
}

[@@noextract_to "krml"]
unobservable
fn sub u#a (#t: Type u#a) (arr: array t) #f #mask (i: SZ.t) (j: erased nat)
    (#v: erased (Seq.seq (option t)) { SZ.v i <= j /\ j <= Seq.length (reveal v) })
  requires pts_to_mask arr #f v mask
  returns sub: (sub: array t { length arr == Seq.length (reveal v) })
  ensures rewrites_to sub (gsub arr (SZ.v i) j)
  ensures pts_to_mask sub #f (Seq.slice v (SZ.v i) j) (fun k -> mask (k + SZ.v i))
  ensures pts_to_mask arr #f v (fun k -> mask k /\ ~(SZ.v i <= k /\ k < j))
{
  let pred = (fun k -> SZ.v i <= k /\ k < j);
  pts_to_mask_props arr;
  split_mask arr pred;
  gsub_intro arr #f #(mask_isect mask pred) (SZ.v i) j;
  mask_mext (gsub arr (SZ.v i) j) (fun k -> mask (k + SZ.v i));
  rewrite each gsub arr (SZ.v i) j as sub_impl arr (SZ.v i) j;
  sub_impl arr (SZ.v i) j
}

[@@allow_ambiguous]
ghost fn return_sub u#a (#t: Type u#a) (arr: array t) #f (#v #vsub: erased (Seq.seq (option t))) #mask #masksub (#i: nat) (#j: nat { i <= j /\ j <= length arr })
  requires pts_to_mask arr #f v mask
  requires pts_to_mask (gsub arr i j) #f vsub masksub
  requires pure (forall (k: nat). i <= k /\ k < j ==> ~(mask k))
  ensures exists* v'. pts_to_mask arr #f v' (fun k -> mask k \/ (i <= k /\ k < j /\ masksub (k - i)))
    ** pure (Seq.length v == Seq.length v' /\ i + Seq.length vsub == j /\ j <= Seq.length v /\
      (forall (k: nat). k < Seq.length v' ==>
      Seq.index v' k == (if i <= k && k < j then Seq.index vsub (k - i) else Seq.index v k)))
{
  gsub_elim arr i j;
  join_mask arr;
  let v' = Seq.init_ghost (Seq.length v) (fun k -> 
    if i <= k && k < j then Seq.index vsub (k - i) else Seq.index v k);
  mask_ext arr v' (fun k -> mask k \/ (i <= k /\ k < j /\ masksub (k - i)));
}