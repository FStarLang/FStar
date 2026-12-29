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
module S = Pulse.Lib.Slice
module V = Pulse.Lib.Vec
module SZ = FStar.SizeT

(* Mutable containers with random access: arrays, slices and vectors. An
   algorithm written against this class (e.g. Pulse.Lib.Swap.swap,
   Pulse.Lib.Sort.Merge.sort) works for all of them, and Custard specializes it
   to the container at each use, so [read] and [write] are direct accesses.

   [owns a base s] is ownership of a segment of [a] that starts at index [base]
   and contains [s]. Indices are always those of the whole container. Slices
   and vectors can only be owned whole, so for them [base] is always 0; an
   array can be owned in part.

   [read] and [write] do not check bounds. Algorithms are best written with
   [range] and [range_read]/[range_write] below, which allow restricting
   attention to a part of the segment. *)
[@@fundeps [1]; pulse_unfold]
class indexable (c:Type0) (t:Type0) = {
  [@@@tcinstance]
  points_to : has_pts_to c (Seq.seq t);

  [@@@pulse_unfold]
  owns : c -> nat -> Seq.seq t -> slprop;

  length : c -> GTot nat;

  [@@@FStar.Attributes.custard_inline]
  read :
    a:c ->
    i:SZ.t ->
    #base:erased nat ->
    #s:erased (Seq.seq t) { base <= SZ.v i /\ SZ.v i < base + Seq.length s } ->
    stt t
      (owns a base s)
      (fun x -> owns a base s ** pure (x == Seq.index s (SZ.v i - base)));

  [@@@FStar.Attributes.custard_inline]
  write :
    a:c ->
    i:SZ.t ->
    x:t ->
    #base:erased nat ->
    #s:erased (Seq.seq t) { base <= SZ.v i /\ SZ.v i < base + Seq.length s } ->
    stt unit
      (owns a base s)
      (fun _ -> owns a base (Seq.upd s (SZ.v i - base) x));

  owns_intro :
    a:c ->
    #s:erased (Seq.seq t) ->
    stt_ghost unit emp_inames
      (P.pts_to a (reveal s))
      (fun _ -> owns a 0 s ** pure (Seq.length s == length a));

  owns_elim :
    a:c ->
    #s:erased (Seq.seq t) { Seq.length s == length a } ->
    stt_ghost unit emp_inames
      (owns a 0 s)
      (fun _ -> P.pts_to a (reveal s));
}

(* Ownership of a segment of [a], with a focus on the part [s] of it, which
   starts at index [lo]. The parts [p] before and [q] after the focus are owned
   but not accessed. Moving the focus, with [refocus], is a ghost step. *)
let range (#c #t:Type0) {| indexable c t |}
  ([@@@mkey] a:c) (lo:nat) (p q s:Seq.seq t)
: slprop
= exists* (base:nat).
    owns a base (Seq.append p (Seq.append s q)) **
    pure (base + Seq.length p == lo)

(** Focus on the whole container *)
ghost
fn range_intro (#c #t:Type0) {| indexable c t |} (a:c) (#s:Seq.seq t)
  requires P.pts_to a s
  ensures range a 0 Seq.empty Seq.empty s
  ensures pure (Seq.length s == length a)
{
  owns_intro a #s;
  Seq.append_empty_r s;
  Seq.append_empty_l s;
  rewrite (owns a 0 s)
       as (owns a 0 (Seq.append Seq.empty (Seq.append s Seq.empty)));
  fold (range a 0 Seq.empty Seq.empty s)
}

ghost
fn range_elim (#c #t:Type0) {| indexable c t |} (a:c) (#s:Seq.seq t)
  requires range a 0 Seq.empty Seq.empty s
  requires pure (Seq.length s == length a)
  ensures P.pts_to a s
{
  unfold (range a 0 Seq.empty Seq.empty s);
  with base. assert (owns a base (Seq.append Seq.empty (Seq.append s Seq.empty)));
  Seq.append_empty_r s;
  Seq.append_empty_l s;
  rewrite (owns a base (Seq.append Seq.empty (Seq.append s Seq.empty)))
       as (owns a 0 s);
  owns_elim a #s
}

(** Move the focus: any other way to cut the same segment in three *)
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
  with base. assert (owns a base (Seq.append p (Seq.append s q)));
  rewrite (owns a base (Seq.append p (Seq.append s q)))
       as (owns a base (Seq.append p' (Seq.append s' q')));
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
  with base. assert (owns a base (Seq.append p (Seq.append s q)));
  write a i x;
  assert pure (Seq.equal
    (Seq.upd (Seq.append p (Seq.append s q)) (SZ.v i - base) x)
    (Seq.append p (Seq.append (Seq.upd s (SZ.v i - lo) x) q)));
  rewrite (owns a base (Seq.upd (Seq.append p (Seq.append s q)) (SZ.v i - base) x))
       as (owns a base (Seq.append p (Seq.append (Seq.upd s (SZ.v i - lo) x) q)));
  fold (range a lo p q (Seq.upd s (SZ.v i - lo) x))
}

(* Arrays *)

let array_owns (#t:Type0) ([@@@mkey] a:array t) (base:nat) (s:Seq.seq t) : slprop =
  A.pts_to_range a base (base + Seq.length s) s

inline_for_extraction noextract
fn array_read (#t:Type0) (a:array t) (i:SZ.t)
  (#base:erased nat)
  (#s:erased (Seq.seq t) { base <= SZ.v i /\ SZ.v i < base + Seq.length s })
  requires array_owns a base s
  returns x:t
  ensures array_owns a base s ** pure (x == Seq.index s (SZ.v i - base))
{
  unfold (array_owns a base s);
  let x = A.pts_to_range_index a i;
  fold (array_owns a base s);
  x
}

inline_for_extraction noextract
fn array_write (#t:Type0) (a:array t) (i:SZ.t) (x:t)
  (#base:erased nat)
  (#s:erased (Seq.seq t) { base <= SZ.v i /\ SZ.v i < base + Seq.length s })
  requires array_owns a base s
  ensures array_owns a base (Seq.upd s (SZ.v i - base) x)
{
  unfold (array_owns a base s);
  A.pts_to_range_upd a i x;
  fold (array_owns a base (Seq.upd s (SZ.v i - base) x))
}

ghost
fn array_owns_intro (#t:Type0) (a:array t) (#s:erased (Seq.seq t))
  requires A.pts_to a s
  ensures array_owns a 0 s ** pure (Seq.length s == A.length a)
{
  A.pts_to_len a;
  A.pts_to_range_intro a 1.0R s;
  rewrite (A.pts_to_range a 0 (A.length a) s)
       as (A.pts_to_range a 0 (0 + Seq.length s) s);
  fold (array_owns a 0 s)
}

ghost
fn array_owns_elim (#t:Type0) (a:array t)
  (#s:erased (Seq.seq t) { Seq.length s == A.length a })
  requires array_owns a 0 s
  ensures A.pts_to a s
{
  unfold (array_owns a 0 s);
  rewrite (A.pts_to_range a 0 (0 + Seq.length s) s)
       as (A.pts_to_range a 0 (A.length a) s);
  A.pts_to_range_elim a 1.0R s
}

[@@pulse_unfold]
instance indexable_array (t:Type0) : indexable (array t) t = {
  points_to = A.has_pts_to_array t;
  owns = array_owns;
  length = A.length;
  read = array_read;
  write = array_write;
  owns_intro = array_owns_intro;
  owns_elim = array_owns_elim;
}

(** Unlike slices and vectors, arrays can be owned in part *)
ghost
fn array_range_intro (#t:Type0) (a:array t) (#lo #hi:nat) (#s:Seq.seq t)
  requires A.pts_to_range a lo hi s
  ensures range a lo Seq.empty Seq.empty s
  ensures pure (lo <= hi /\ Seq.length s == hi - lo)
{
  A.pts_to_range_prop a;
  Seq.append_empty_r s;
  Seq.append_empty_l s;
  rewrite (A.pts_to_range a lo hi s)
       as (A.pts_to_range a lo (lo + Seq.length s) s);
  fold (array_owns a lo s);
  rewrite (array_owns a lo s)
       as (owns a lo (Seq.append Seq.empty (Seq.append s Seq.empty)));
  fold (range a lo Seq.empty Seq.empty s)
}

ghost
fn array_range_elim (#t:Type0) (a:array t) (#lo:nat) (hi:nat) (#s:Seq.seq t)
  requires range a lo Seq.empty Seq.empty s
  requires pure (hi == lo + Seq.length s)
  ensures A.pts_to_range a lo hi s
{
  unfold (range a lo Seq.empty Seq.empty s);
  with base. assert (owns a base (Seq.append Seq.empty (Seq.append s Seq.empty)));
  Seq.append_empty_r s;
  Seq.append_empty_l s;
  rewrite (owns a base (Seq.append Seq.empty (Seq.append s Seq.empty)))
       as (array_owns a lo s);
  unfold (array_owns a lo s);
  rewrite (A.pts_to_range a lo (lo + Seq.length s) s)
       as (A.pts_to_range a lo hi s)
}

(* Slices *)

let slice_owns (#t:Type0) ([@@@mkey] a:S.slice t) (base:nat) (s:Seq.seq t) : slprop =
  S.pts_to a s ** pure (base == 0)

inline_for_extraction noextract
fn slice_read (#t:Type0) (a:S.slice t) (i:SZ.t)
  (#base:erased nat)
  (#s:erased (Seq.seq t) { base <= SZ.v i /\ SZ.v i < base + Seq.length s })
  requires slice_owns a base s
  returns x:t
  ensures slice_owns a base s ** pure (x == Seq.index s (SZ.v i - base))
{
  unfold (slice_owns a base s);
  let x = S.op_Dot_Lparen_Rparen a i;
  fold (slice_owns a base s);
  x
}

inline_for_extraction noextract
fn slice_write (#t:Type0) (a:S.slice t) (i:SZ.t) (x:t)
  (#base:erased nat)
  (#s:erased (Seq.seq t) { base <= SZ.v i /\ SZ.v i < base + Seq.length s })
  requires slice_owns a base s
  ensures slice_owns a base (Seq.upd s (SZ.v i - base) x)
{
  unfold (slice_owns a base s);
  S.op_Dot_Lparen_Rparen_Less_Minus a i x;
  fold (slice_owns a base (Seq.upd s (SZ.v i - base) x))
}

let slice_length (#t:Type0) (a:S.slice t) : GTot nat = SZ.v (S.len a)

ghost
fn slice_owns_intro (#t:Type0) (a:S.slice t) (#s:erased (Seq.seq t))
  requires S.pts_to a s
  ensures slice_owns a 0 s ** pure (Seq.length s == slice_length a)
{
  S.pts_to_len a;
  fold (slice_owns a 0 s)
}

ghost
fn slice_owns_elim (#t:Type0) (a:S.slice t)
  (#s:erased (Seq.seq t) { Seq.length s == slice_length a })
  requires slice_owns a 0 s
  ensures S.pts_to a s
{
  unfold (slice_owns a 0 s)
}

[@@pulse_unfold]
instance indexable_slice (t:Type0) : indexable (S.slice t) t = {
  points_to = S.has_pts_to_slice t;
  owns = slice_owns;
  length = slice_length;
  read = slice_read;
  write = slice_write;
  owns_intro = slice_owns_intro;
  owns_elim = slice_owns_elim;
}

(* Vectors *)

let vec_owns (#t:Type0) ([@@@mkey] a:V.vec t) (base:nat) (s:Seq.seq t) : slprop =
  V.pts_to a s ** pure (base == 0)

inline_for_extraction noextract
fn vec_read (#t:Type0) (a:V.vec t) (i:SZ.t)
  (#base:erased nat)
  (#s:erased (Seq.seq t) { base <= SZ.v i /\ SZ.v i < base + Seq.length s })
  requires vec_owns a base s
  returns x:t
  ensures vec_owns a base s ** pure (x == Seq.index s (SZ.v i - base))
{
  unfold (vec_owns a base s);
  let x = V.op_Dot_Lparen_Rparen a i;
  fold (vec_owns a base s);
  x
}

inline_for_extraction noextract
fn vec_write (#t:Type0) (a:V.vec t) (i:SZ.t) (x:t)
  (#base:erased nat)
  (#s:erased (Seq.seq t) { base <= SZ.v i /\ SZ.v i < base + Seq.length s })
  requires vec_owns a base s
  ensures vec_owns a base (Seq.upd s (SZ.v i - base) x)
{
  unfold (vec_owns a base s);
  V.op_Dot_Lparen_Rparen_Less_Minus a i x;
  fold (vec_owns a base (Seq.upd s (SZ.v i - base) x))
}

let vec_length (#t:Type0) (a:V.vec t) : GTot nat = V.length a

ghost
fn vec_owns_intro (#t:Type0) (a:V.vec t) (#s:erased (Seq.seq t))
  requires V.pts_to a s
  ensures vec_owns a 0 s ** pure (Seq.length s == vec_length a)
{
  V.pts_to_len a;
  fold (vec_owns a 0 s)
}

ghost
fn vec_owns_elim (#t:Type0) (a:V.vec t)
  (#s:erased (Seq.seq t) { Seq.length s == vec_length a })
  requires vec_owns a 0 s
  ensures V.pts_to a s
{
  unfold (vec_owns a 0 s)
}

[@@pulse_unfold]
instance indexable_vec (t:Type0) : indexable (V.vec t) t = {
  points_to = V.has_pts_to_vec t;
  owns = vec_owns;
  length = vec_length;
  read = vec_read;
  write = vec_write;
  owns_intro = vec_owns_intro;
  owns_elim = vec_owns_elim;
}
