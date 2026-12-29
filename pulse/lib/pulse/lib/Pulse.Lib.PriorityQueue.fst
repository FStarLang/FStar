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

module Pulse.Lib.PriorityQueue

#lang-pulse
open Pulse.Lib.Pervasives
open Pulse.Lib.TotalOrder
open Pulse.Lib.ResizableVec
open Pulse.Lib.Indexable { indexable }
open Pulse.Class.PtsTo

module Seq = FStar.Seq
module SZ = FStar.SizeT
module RV = Pulse.Lib.ResizableVec
module BH = Pulse.Lib.BinaryHeap

//
// Concrete representation
//
let pqueue t {| total_order t |} = rvec t

//
// The elements of a resizable vector of capacity cap, as an indexable container
//
let elems (t:Type0) (cap:erased nat) : Type0 = rvec t

let elems_pts_to (#t:Type0) (#cap:erased nat)
  ([@@@mkey] v:elems t cap) (#[full_default()] p:perm) (s:Seq.seq t) : slprop =
  is_rvec #t v s cap ** pure (p == 1.0R)

[@@pulse_unfold]
instance has_pts_to_elems (t:Type0) (cap:erased nat) : has_pts_to (elems t cap) (Seq.seq t) = {
  pts_to = elems_pts_to;
}

inline_for_extraction noextract
fn elems_read (#t:Type0) (#cap:erased nat) (v:elems t cap) (i:SZ.t)
  (#p:perm) (#s:erased (Seq.seq t) { SZ.v i < Seq.length s })
  requires elems_pts_to v #p s
  returns x:t
  ensures elems_pts_to v #p s ** pure (x == Seq.index s (SZ.v i))
{
  unfold (elems_pts_to v #p s);
  let x = RV.get #t v i;
  fold (elems_pts_to v #p s);
  x
}

inline_for_extraction noextract
fn elems_write (#t:Type0) (#cap:erased nat) (v:elems t cap) (i:SZ.t) (x:t)
  (#s:erased (Seq.seq t) { SZ.v i < Seq.length s })
  requires elems_pts_to v s
  ensures elems_pts_to v (Seq.upd s (SZ.v i) x)
{
  unfold (elems_pts_to v s);
  RV.set #t v i x;
  fold (elems_pts_to v (Seq.upd s (SZ.v i) x))
}

[@@pulse_unfold]
instance indexable_elems (t:Type0) (cap:erased nat) : indexable (elems t cap) t = {
  points_to = has_pts_to_elems t cap;
  read = elems_read;
  write = elems_write;
}

let slice_all (#t:Type) (s:Seq.seq t)
  : Lemma (Seq.slice s 0 (Seq.length s) == s)
  = assert (Seq.equal (Seq.slice s 0 (Seq.length s)) s)

//
// The is_pqueue predicate - includes capacity
//
let is_pqueue #t {| total_order t |} (pq:pqueue t) (s:Seq.seq t) (cap:nat) : slprop =
  is_rvec pq s cap ** pure (BH.is_heap s /\ Seq.length s <= cap)

//
// Implementation
//

fn create (#t:Type0) {| total_order t |} (capacity:SZ.t{SZ.v capacity > 0})
  returns pq : pqueue t
  ensures is_pqueue pq Seq.empty (SZ.v capacity)
{
  let pq = RV.create #t capacity;
  fold (is_pqueue pq Seq.empty (SZ.v capacity));
  pq
}

fn is_empty (#t:Type0) {| total_order t |} (pq:pqueue t) (#cap:erased nat)
  preserves is_pqueue pq 's0 cap
  returns b:bool
  ensures pure (b <==> Seq.length 's0 == 0)
{
  unfold (is_pqueue pq 's0 cap);
  let n = RV.len pq;
  let b = (n = 0sz);
  fold (is_pqueue pq 's0 cap);
  b
}

fn size (#t:Type0) {| total_order t |} (pq:pqueue t) (#cap:erased nat)
  preserves is_pqueue pq 's0 cap
  returns n:SZ.t
  ensures pure (SZ.v n == Seq.length 's0)
{
  unfold (is_pqueue pq 's0 cap);
  let n = RV.len pq;
  fold (is_pqueue pq 's0 cap);
  n
}

fn get_capacity (#t:Type0) {| total_order t |} (pq:pqueue t) (#s0:erased (Seq.seq t)) (#cap:erased nat)
  preserves is_pqueue pq s0 cap
  returns n:SZ.t
  ensures pure ((SZ.v n <: nat) == cap)
{
  unfold (is_pqueue pq s0 cap);
  let n = RV.get_capacity pq;
  fold (is_pqueue pq s0 cap);
  n
}

fn insert (#t:eqtype) {| total_order t |} (pq:pqueue t) (x:t) (#s0:erased (Seq.seq t)) (#cap:erased nat { Seq.length s0 < cap })
  requires is_pqueue pq s0 cap
  ensures exists* s1. is_pqueue pq s1 cap ** pure (extends s0 s1 x)
{
  unfold (is_pqueue pq s0 cap);
  RV.push pq x;
  let n = RV.len pq;
  assert pure (Seq.equal (Seq.slice (Seq.snoc s0 x) 0 (SZ.v n - 1)) s0);
  let v : elems t cap = pq;
  rewrite (is_rvec pq (Seq.snoc s0 x) cap) as (is_rvec #t v (Seq.snoc s0 x) cap);
  fold (elems_pts_to v (Seq.snoc s0 x));
  BH.push v n;
  with s1. assert (elems_pts_to v s1);
  unfold (elems_pts_to v s1);
  slice_all s1;
  rewrite (is_rvec #t v s1 cap) as (is_rvec pq s1 cap);
  fold (is_pqueue pq s1 cap);
}

fn peek_min (#t:Type0) {| total_order t |} (pq:pqueue t)
  (#s0:erased (Seq.seq t){Seq.length s0 > 0})
  (#cap:erased nat)
  preserves is_pqueue pq s0 cap
  returns x:t
  ensures pure (x == Seq.index s0 0 /\ is_minimum x s0)
{
  unfold (is_pqueue pq s0 cap);
  let x = RV.get pq 0sz;
  BH.heap_root_is_minimum s0;
  fold (is_pqueue pq s0 cap);
  x
}

fn extract_min (#t:eqtype) {| total_order t |} (pq:pqueue t)
  (#s0:erased (Seq.seq t){Seq.length s0 > 0})
  (#cap:erased nat)
  requires is_pqueue pq s0 cap
  returns x:t
  ensures exists* s1. is_pqueue pq s1 cap ** 
          pure (x == Seq.index s0 0 /\ is_minimum x s0 /\ extends s1 s0 x)
{
  unfold (is_pqueue pq s0 cap);
  let n = RV.len pq;
  slice_all s0;
  let v : elems t cap = pq;
  rewrite (is_rvec pq s0 cap) as (is_rvec #t v s0 cap);
  fold (elems_pts_to v s0);
  let _ = BH.pop v n;
  with s1. assert (elems_pts_to v s1);
  unfold (elems_pts_to v s1);
  rewrite (is_rvec #t v s1 cap) as (is_rvec pq s1 cap);
  let x = RV.pop pq;
  fold (is_pqueue pq (Seq.slice s1 0 (Seq.length s1 - 1)) cap);
  x
}

fn free (#t:Type0) {| total_order t |} (pq:pqueue t) (#cap:erased nat)
  requires is_pqueue pq 's0 cap
{
  unfold (is_pqueue pq 's0 cap);
  RV.free pq;
  ()
}
