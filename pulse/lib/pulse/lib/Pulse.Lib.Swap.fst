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

module Pulse.Lib.Swap
#lang-pulse

open Pulse.Lib.Pervasives
open Pulse.Lib.Indexable { indexable, range, range_read, range_write, range_intro, range_elim }
open Pulse.Lib.Swap.Common
module P = Pulse.Class.PtsTo
module Prf = Pulse.Lib.Swap.Spec
module SZ = FStar.SizeT

#set-options "--fuel 2 --ifuel 1"

#push-options "--z3rlimit_factor 12"
fn swap_aux (#c #t:Type0) {| indexable c t |} (a:c)
  (lb rb:SZ.t)
  (mb:SZ.t { SZ.v lb < SZ.v mb /\ SZ.v mb < SZ.v rb })
  (bz:Prf.bezout (SZ.v rb - SZ.v lb) (SZ.v mb - SZ.v lb))
  (d q:SZ.t)
  (#pre #post #s0:erased (Seq.seq t))
  requires range a (SZ.v lb) pre post s0
  requires pure (
    Seq.length s0 == SZ.v rb - SZ.v lb /\
    SZ.v d == bz.d /\
    SZ.v q == bz.q_n
  )
  ensures exists* s.
    range a (SZ.v lb) pre post s **
    pure (Prf.array_swap_post s0 (SZ.v rb - SZ.v lb) (SZ.v mb - SZ.v lb) s)
{
  let mut pi = lb;
  while ((!pi `SZ.sub` lb) `SZ.lt` d)
    invariant exists* s (i:_ { SZ.v i >= SZ.v lb }).
      range a (SZ.v lb) pre post s **
      pts_to pi i **
      pure (
        SZ.v i < SZ.v rb /\
        Prf.array_swap_outer_invariant s0 (SZ.v rb - SZ.v lb) (SZ.v mb - SZ.v lb) bz s (SZ.v i - SZ.v lb)
      )
    decreases (SZ.v d - (SZ.v !pi - SZ.v lb))
  {
    let i = !pi;
    let save = range_read a i;
    let mut pj = 0sz;
    let mut pidx = i;
    while (!pj `SZ.lt` (q `SZ.sub` 1sz))
      invariant exists* s j idx.
        range a (SZ.v lb) pre post s **
        pts_to pi i **
        pts_to pj j **
        pts_to pidx idx **
        pure (
          SZ.v idx >= SZ.v lb /\
          SZ.v idx < SZ.v rb /\
          Prf.array_swap_inner_invariant s0 (SZ.v rb - SZ.v lb) (SZ.v mb - SZ.v lb) bz s (SZ.v i - SZ.v lb) (SZ.v j) (SZ.v idx - SZ.v lb)
        )
      decreases (SZ.v q - 1 - SZ.v !pj)
    {
      let j = !pj;
      let idx = !pidx;
      let idx' = impl_jump lb rb mb idx ();
      let x = range_read a idx';
      range_write a idx x;
      pj := j `SZ.add` 1sz;
      pidx := idx';
    };
    let idx = !pidx;
    range_write a idx save;
    pi := i `SZ.add` 1sz;
  }
}
#pop-options

(** Exchange two adjacent blocks of a container in place *)
fn swap_range (#c #t:Type0) {| indexable c t |} (a:c)
  (lb mb rb:SZ.t)
  (#pre #post #s1 #s2:erased (Seq.seq t))
  requires range a (SZ.v lb) pre post (Seq.append s1 s2)
  requires pure (
    SZ.v lb + Seq.length s1 == SZ.v mb /\
    SZ.v mb + Seq.length s2 == SZ.v rb
  )
  ensures range a (SZ.v lb) pre post (Seq.append s2 s1)
{
  if (lb = mb || mb = rb) {
    assert pure (Seq.equal (Seq.append s1 s2) (Seq.append s2 s1));
    rewrite (range a (SZ.v lb) pre post (Seq.append s1 s2))
         as (range a (SZ.v lb) pre post (Seq.append s2 s1));
  } else {
    let d = gcd (rb `SZ.sub` lb) (mb `SZ.sub` lb);
    let q = (rb `SZ.sub` lb) `SZ.div` d;
    swap_aux a lb rb mb (Prf.mk_bezout _ _) d q;
    with s. assert (range a (SZ.v lb) pre post s);
    assert pure (Seq.equal (Seq.slice (Seq.append s1 s2) 0 (SZ.v mb - SZ.v lb)) s1);
    assert pure (Seq.equal (Seq.slice (Seq.append s1 s2) (SZ.v mb - SZ.v lb) (SZ.v rb - SZ.v lb)) s2);
    assert pure (Seq.equal s (Seq.append s2 s1));
    rewrite (range a (SZ.v lb) pre post s)
         as (range a (SZ.v lb) pre post (Seq.append s2 s1));
  }
}

(** Exchange the first [mb] elements of a container with the rest, i.e. rotate
    it left by [mb]. [len] is the length of the container. *)
fn swap (#c #t:Type0) {| indexable c t |} (a:c)
  (mb len:SZ.t)
  (#s1 #s2:erased (Seq.seq t))
  requires P.pts_to a (Seq.append s1 s2)
  requires pure (
    Seq.length s1 == SZ.v mb /\
    SZ.v mb + Seq.length s2 == SZ.v len
  )
  ensures P.pts_to a (Seq.append s2 s1)
{
  range_intro a;
  rewrite (range a 0 Seq.empty Seq.empty (Seq.append s1 s2))
       as (range a (SZ.v 0sz) Seq.empty Seq.empty (Seq.append s1 s2));
  swap_range a 0sz mb len;
  rewrite (range a (SZ.v 0sz) Seq.empty Seq.empty (Seq.append s2 s1))
       as (range a 0 Seq.empty Seq.empty (Seq.append s2 s1));
  range_elim a
}
