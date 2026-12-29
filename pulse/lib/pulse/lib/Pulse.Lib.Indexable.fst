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

module Pulse.Lib.Indexable
#lang-pulse

open Pulse.Lib.Pervasives
open FStar.Tactics.Typeclasses
module P = Pulse.Class.PtsTo
module A = Pulse.Lib.Array
module AP = Pulse.Lib.ArrayPtr
module S = Pulse.Lib.Slice
module V = Pulse.Lib.Vec
module SZ = FStar.SizeT

(* Mutable containers with random access: arrays, array pointers, slices and
   vectors. An algorithm written against this class (e.g. Pulse.Lib.Swap.swap,
   Pulse.Lib.Sort.Merge.sort) works for all of them, and Custard specializes it
   to the container at each use, so [read] and [write] are direct accesses.

   To run such an algorithm on a part of an array, take a pointer to that part
   with [Pulse.Lib.ArrayPtr.from_array_range].

   [read] and [write] do not check bounds. *)
[@@fundeps [1]; pulse_unfold]
class indexable (c:Type0) (t:Type u#a) = {
  [@@@tcinstance]
  points_to : has_pts_to c (Seq.seq t);

  [@@@FStar.Attributes.custard_inline]
  read :
    a:c ->
    i:SZ.t ->
    #p:perm ->
    #s:erased (Seq.seq t) { SZ.v i < Seq.length s } ->
    stt t
      (P.pts_to a #p (reveal s))
      (fun x -> P.pts_to a #p (reveal s) ** pure (x == Seq.index s (SZ.v i)));

  [@@@FStar.Attributes.custard_inline]
  write :
    a:c ->
    i:SZ.t ->
    x:t ->
    #s:erased (Seq.seq t) { SZ.v i < Seq.length s } ->
    stt unit
      (P.pts_to a (reveal s))
      (fun _ -> P.pts_to a (Seq.upd s (SZ.v i) x));
}

(* Ownership of [a], with a focus on the part [s] of its contents, which starts
   at index [lo]. The parts [p] before and [q] after the focus are owned but not
   accessed. Moving the focus, with [refocus], is a ghost step. *)
let range (#c #t:Type0) {| indexable c t |}
  ([@@@mkey] a:c) (lo:nat) (p q s:Seq.seq t)
: slprop
= P.pts_to a (Seq.append p (Seq.append s q)) ** pure (Seq.length p == lo)

(** Focus on the whole container *)
ghost
fn range_intro (#c #t:Type0) {| indexable c t |} (a:c) (#s:Seq.seq t)
  requires P.pts_to a s
  ensures range a 0 Seq.empty Seq.empty s
{
  Seq.append_empty_r s;
  Seq.append_empty_l s;
  rewrite (P.pts_to a s)
       as (P.pts_to a (Seq.append Seq.empty (Seq.append s Seq.empty)));
  fold (range a 0 Seq.empty Seq.empty s)
}

ghost
fn range_elim (#c #t:Type0) {| indexable c t |} (a:c) (#s:Seq.seq t)
  requires range a 0 Seq.empty Seq.empty s
  ensures P.pts_to a s
{
  unfold (range a 0 Seq.empty Seq.empty s);
  Seq.append_empty_r s;
  Seq.append_empty_l s;
  rewrite (P.pts_to a (Seq.append Seq.empty (Seq.append s Seq.empty)))
       as (P.pts_to a s)
}

(** Move the focus: any other way to cut the same contents in three *)
ghost
fn refocus (#c #t:Type0) {| indexable c t |} (a:c)
  (#lo:nat) (#p #q #s:Seq.seq t)
  (lo':nat) (p' q' s':Seq.seq t)
  requires range a lo p q s
  requires pure (
    lo' - Seq.length p' == lo - Seq.length p /\
    Seq.equal (Seq.append p (Seq.append s q)) (Seq.append p' (Seq.append s' q'))
  )
  ensures range a lo' p' q' s'
{
  unfold (range a lo p q s);
  rewrite (P.pts_to a (Seq.append p (Seq.append s q)))
       as (P.pts_to a (Seq.append p' (Seq.append s' q')));
  fold (range a lo' p' q' s')
}

(** Extend the focus to the left, over [s1] *)
ghost
fn range_join (#c #t:Type0) {| indexable c t |} (a:c)
  (#mi:nat) (#p #q #s1 #s2:Seq.seq t)
  (lo:nat)
  requires range a mi (Seq.append p s1) q s2
  requires pure (mi == lo + Seq.length s1)
  ensures range a lo p q (Seq.append s1 s2)
{
  Seq.append_assoc p s1 (Seq.append s2 q);
  Seq.append_assoc s1 s2 q;
  refocus a lo p q (Seq.append s1 s2)
}

inline_for_extraction noextract
fn range_read (#c #t:Type0) {| indexable c t |} (a:c) (i:SZ.t)
  (#lo:erased nat) (#p #q:erased (Seq.seq t))
  (#s:erased (Seq.seq t) { lo <= SZ.v i /\ SZ.v i < lo + Seq.length s })
  preserves range a lo p q s
  returns x:t
  ensures pure (x == Seq.index s (SZ.v i - lo))
{
  unfold (range a lo p q s);
  let x = read a i;
  fold (range a lo p q s);
  x
}

inline_for_extraction noextract
fn range_write (#c #t:Type0) {| indexable c t |} (a:c) (i:SZ.t) (x:t)
  (#lo:erased nat) (#p #q:erased (Seq.seq t))
  (#s:erased (Seq.seq t) { lo <= SZ.v i /\ SZ.v i < lo + Seq.length s })
  requires range a lo p q s
  ensures range a lo p q (Seq.upd s (SZ.v i - lo) x)
{
  unfold (range a lo p q s);
  write a i x;
  assert pure (Seq.equal
    (Seq.upd (Seq.append p (Seq.append s q)) (SZ.v i) x)
    (Seq.append p (Seq.append (Seq.upd s (SZ.v i - lo) x) q)));
  rewrite (P.pts_to a (Seq.upd (Seq.append p (Seq.append s q)) (SZ.v i) x))
       as (P.pts_to a (Seq.append p (Seq.append (Seq.upd s (SZ.v i - lo) x) q)));
  fold (range a lo p q (Seq.upd s (SZ.v i - lo) x))
}

inline_for_extraction noextract
fn array_read u#a (#t:Type u#a) (a:array t) (i:SZ.t)
  (#p:perm) (#s:erased (Seq.seq t) { SZ.v i < Seq.length s })
  requires A.pts_to a #p s
  returns x:t
  ensures A.pts_to a #p s ** pure (x == Seq.index s (SZ.v i))
{
  A.op_Dot_Lparen_Rparen a i
}

inline_for_extraction noextract
fn array_write u#a (#t:Type u#a) (a:array t) (i:SZ.t) (x:t)
  (#s:erased (Seq.seq t) { SZ.v i < Seq.length s })
  requires A.pts_to a s
  ensures A.pts_to a (Seq.upd s (SZ.v i) x)
{
  A.op_Dot_Lparen_Rparen_Less_Minus a i x
}

[@@pulse_unfold]
instance indexable_array (t:Type u#a) : indexable (array t) t = {
  points_to = A.has_pts_to_array t;
  read = array_read;
  write = array_write;
}

inline_for_extraction noextract
fn array_ptr_read (#t:Type0) (a:AP.ptr t) (i:SZ.t)
  (#p:perm) (#s:erased (Seq.seq t) { SZ.v i < Seq.length s })
  requires AP.pts_to a #p s
  returns x:t
  ensures AP.pts_to a #p s ** pure (x == Seq.index s (SZ.v i))
{
  AP.op_Dot_Lparen_Rparen a i
}

inline_for_extraction noextract
fn array_ptr_write (#t:Type0) (a:AP.ptr t) (i:SZ.t) (x:t)
  (#s:erased (Seq.seq t) { SZ.v i < Seq.length s })
  requires AP.pts_to a s
  ensures AP.pts_to a (Seq.upd s (SZ.v i) x)
{
  AP.op_Dot_Lparen_Rparen_Less_Minus a i x
}

[@@pulse_unfold]
instance indexable_array_ptr (t:Type0) : indexable (AP.ptr t) t = {
  points_to = AP.has_pts_to_array_ptr t;
  read = array_ptr_read;
  write = array_ptr_write;
}

inline_for_extraction noextract
fn slice_read (#t:Type0) (a:S.slice t) (i:SZ.t)
  (#p:perm) (#s:erased (Seq.seq t) { SZ.v i < Seq.length s })
  requires S.pts_to a #p s
  returns x:t
  ensures S.pts_to a #p s ** pure (x == Seq.index s (SZ.v i))
{
  S.op_Dot_Lparen_Rparen a i
}

inline_for_extraction noextract
fn slice_write (#t:Type0) (a:S.slice t) (i:SZ.t) (x:t)
  (#s:erased (Seq.seq t) { SZ.v i < Seq.length s })
  requires S.pts_to a s
  ensures S.pts_to a (Seq.upd s (SZ.v i) x)
{
  S.op_Dot_Lparen_Rparen_Less_Minus a i x
}

[@@pulse_unfold]
instance indexable_slice (t:Type0) : indexable (S.slice t) t = {
  points_to = S.has_pts_to_slice t;
  read = slice_read;
  write = slice_write;
}

inline_for_extraction noextract
fn vec_read (#t:Type0) (a:V.vec t) (i:SZ.t)
  (#p:perm) (#s:erased (Seq.seq t) { SZ.v i < Seq.length s })
  requires V.pts_to a #p s
  returns x:t
  ensures V.pts_to a #p s ** pure (x == Seq.index s (SZ.v i))
{
  V.op_Dot_Lparen_Rparen a i
}

inline_for_extraction noextract
fn vec_write (#t:Type0) (a:V.vec t) (i:SZ.t) (x:t)
  (#s:erased (Seq.seq t) { SZ.v i < Seq.length s })
  requires V.pts_to a s
  ensures V.pts_to a (Seq.upd s (SZ.v i) x)
{
  V.op_Dot_Lparen_Rparen_Less_Minus a i x
}

[@@pulse_unfold]
instance indexable_vec (t:Type0) : indexable (V.vec t) t = {
  points_to = V.has_pts_to_vec t;
  read = vec_read;
  write = vec_write;
}
