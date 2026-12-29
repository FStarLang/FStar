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

module Pulse.Lib.BinaryHeap

/// Binary min-heaps, stored in the first n elements of any [indexable]
/// container: an array, an array pointer, a slice or a vector. Nothing is
/// allocated; the caller keeps track of n. For a queue that owns its storage,
/// see Pulse.Lib.PriorityQueue.

#lang-pulse
open Pulse.Lib.Pervasives
open Pulse.Lib.TotalOrder
open Pulse.Lib.Indexable { indexable }

module Seq = FStar.Seq
module SZ = FStar.SizeT
module SeqP = FStar.Seq.Properties

/// Count occurrences of x in sequence s
let count (#t:eqtype) (x:t) (s:Seq.seq t) : nat = SeqP.count x s

/// Predicate: x is <= all elements in s (x is the minimum)
let is_minimum (#t:Type0) {| total_order t |} (x:t) (s:Seq.seq t) : prop =
  forall (i:nat). i < Seq.length s ==> x <=? Seq.index s i

/// extends s0 s1 x: s1 is s0 extended with one occurrence of x
/// i.e., count of x increases by 1, all other counts stay same
let extends (#t:eqtype) (s0 s1:Seq.seq t) (x:t) : prop =
  count x s1 == count x s0 + 1 /\
  (forall (y:t). y =!= x ==> count y s1 == count y s0)

/// The parent and the children of the element at index i
let parent_idx (i:nat{i > 0}) : nat = (i - 1) / 2
let left_idx (i:nat) : nat = 2 * i + 1
let right_idx (i:nat) : nat = 2 * i + 2

/// Heap property: each element is <= its children
let is_heap #t {| total_order t |} (s:Seq.seq t) : prop =
  forall (i:nat). i < Seq.length s ==>
    (left_idx i < Seq.length s ==> Seq.index s i <=? Seq.index s (left_idx i)) /\
    (right_idx i < Seq.length s ==> Seq.index s i <=? Seq.index s (right_idx i))

/// The first element of a heap is its minimum
val heap_root_is_minimum (#t:Type0) {| total_order t |} (s:Seq.seq t)
  : Lemma (requires is_heap s /\ Seq.length s > 0)
          (ensures is_minimum (Seq.index s 0) s)

/// Add the element at index n-1 to the heap before it
fn push (#t:eqtype) {| total_order t |} (#c:Type0) {| indexable c t |}
  (a:c) (n:SZ.t)
  (#s:erased (Seq.seq t) { 0 < SZ.v n /\ SZ.v n <= Seq.length s })
  requires a |-> s
  requires pure (is_heap (Seq.slice s 0 (SZ.v n - 1)))
  ensures exists* s'. (a |-> s') ** pure (
    Seq.length s' == Seq.length s /\
    is_heap (Seq.slice s' 0 (SZ.v n)) /\
    extends (Seq.slice s 0 (SZ.v n - 1)) (Seq.slice s' 0 (SZ.v n)) (Seq.index s (SZ.v n - 1)) /\
    Seq.slice s' (SZ.v n) (Seq.length s') == Seq.slice s (SZ.v n) (Seq.length s))

/// Remove the minimum from the heap in the first n elements, and move it to
/// index n-1, just after the remaining heap
fn pop (#t:eqtype) {| total_order t |} (#c:Type0) {| indexable c t |}
  (a:c) (n:SZ.t)
  (#s:erased (Seq.seq t) { 0 < SZ.v n /\ SZ.v n <= Seq.length s })
  requires a |-> s
  requires pure (is_heap (Seq.slice s 0 (SZ.v n)))
  returns x:t
  ensures exists* s'. (a |-> s') ** pure (
    Seq.length s' == Seq.length s /\
    x == Seq.index s 0 /\
    is_minimum x (Seq.slice s 0 (SZ.v n)) /\
    is_heap (Seq.slice s' 0 (SZ.v n - 1)) /\
    extends (Seq.slice s' 0 (SZ.v n - 1)) (Seq.slice s 0 (SZ.v n)) x /\
    Seq.index s' (SZ.v n - 1) == x /\
    Seq.slice s' (SZ.v n) (Seq.length s') == Seq.slice s (SZ.v n) (Seq.length s))
