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

module Pulse.Lib.Sort.Merge
#lang-pulse

(* In-place merge sort, for any container with random access (see
   Pulse.Lib.Indexable).

   Elements are compared by [impl_compare], up to the relation [vmatch] between
   the elements stored in the container and the logical ones. Sorting fails,
   returning [false], when it finds two equal elements; the container then
   holds the elements in some order. See [spec_sort] and [spec_sort_correct]
   in Pulse.Lib.Sort.Merge.Spec. *)

open Pulse.Lib.Pervasives
include Pulse.Lib.Sort.Base
include Pulse.Lib.Sort.Merge.Spec
open Pulse.Lib.Sort.Merge.Common
open Pulse.Lib.Indexable { indexable, range, range_read, range_intro, range_elim, refocus, range_join }

module P = Pulse.Class.PtsTo
module SM = Pulse.Lib.SeqMatch.Util
module Swap = Pulse.Lib.Swap
module SZ = FStar.SizeT
module R = Pulse.Lib.Reference
module Trade = Pulse.Lib.Trade.Util
module I16 = FStar.Int16

let merge_invariant_prop
    (#t: Type)
    (compare: t -> t -> int)
    (lo hi: SZ.t)
    (l1_0: Ghost.erased (list t))
    (l2_0: Ghost.erased (list t))
    i1 i2 (res: bool) accu l1 l2
: Tot prop
=
            SZ.v i1 <= SZ.v i2 /\
            SZ.v i2 <= SZ.v hi /\
            SZ.v i1 == SZ.v lo + List.Tot.length accu /\
            SZ.v i2 - SZ.v i1 == List.Tot.length l1 /\
            SZ.v hi - SZ.v i2 == List.Tot.length l2 /\
            spec_merge compare [] l1_0 l2_0 == (
                if res
                then spec_merge compare accu l1 l2
                else (false, accu `List.Tot.append` (l1 `List.Tot.append` l2))
            )

let merge_invariant
    (#c #tl #th: Type0) {| indexable c tl |}
    (vmatch: tl -> th -> slprop)
    (compare: th -> th -> int)
    (a: c) (lo hi: SZ.t) (pre post: Seq.seq tl)
    (c1_0 c2_0: (Seq.seq tl))
    (l1_0: (list th))
    (l2_0: (list th))
    i1 i2 (res: bool) c0 c1 c2 accu l1 l2
: Tot slprop
=
        range a (SZ.v lo) pre post (Seq.append c0 (Seq.append c1 c2)) **
        SM.seq_list_match c0 accu vmatch **
        SM.seq_list_match c1 l1 vmatch **
        SM.seq_list_match c2 l2 vmatch **
        Trade.trade
          (SM.seq_list_match c0 accu vmatch ** (SM.seq_list_match c1 l1 vmatch ** SM.seq_list_match c2 l2 vmatch))
          (SM.seq_list_match c1_0 l1_0 vmatch ** SM.seq_list_match c2_0 l2_0 vmatch) **
        pure (merge_invariant_prop compare lo hi l1_0 l2_0 i1 i2 res accu l1 l2)

let merge_case_1
  (#t: Type)
  (c: Seq.seq t)
  (x1: t)
  (c1' c2': Seq.seq t)
: Lemma
  (requires Seq.length c1' > 0 /\ x1 == Seq.head c1')
  (ensures (
    Seq.append c (Seq.append c1' c2') `Seq.equal` Seq.append (Seq.append c (Seq.cons x1 Seq.empty)) (Seq.append (Seq.tail c1') c2')
  ))
= ()

let merge_case_2_pre
  (#t: Type)
  (c c1': Seq.seq t)
  (x2: t)
  (c2': Seq.seq t)
: Lemma
  (requires Seq.length c2' > 0 /\ x2 == Seq.head c2')
  (ensures (
    Seq.append c (Seq.append c1' c2') `Seq.equal` Seq.append (Seq.append c (Seq.append c1' (Seq.cons x2 Seq.empty))) (Seq.tail c2')
  ))
= ()

let merge_case_2_post
  (#t: Type)
  (c c1': Seq.seq t)
  (x2: t)
  (c2': Seq.seq t)
: Lemma
  (requires Seq.length c2' > 0 /\ x2 == Seq.head c2')
  (ensures (
    Seq.append (Seq.append c (Seq.cons x2 Seq.empty)) (Seq.append c1' (Seq.tail c2')) `Seq.equal` Seq.append (Seq.append c (Seq.append (Seq.cons x2 Seq.empty) c1')) (Seq.tail c2')  
  ))
= ()

fn merge
    (#c #tl #th: Type0) {| indexable c tl |}
    (vmatch: tl -> th -> slprop)
    (compare: Ghost.erased (th -> th -> int))
    ([@@@FStar.Attributes.monomorphize] impl_compare: impl_compare_t vmatch compare)
    (a: c)
    (lo mi hi: SZ.t)
    (#pre #post: Ghost.erased (Seq.seq tl))
    (#c1 #c2: Ghost.erased (Seq.seq tl))
    (#l1_0: Ghost.erased (list th))
    (#l2_0: Ghost.erased (list th))
requires
    range a (SZ.v lo) pre post (Seq.append c1 c2) **
    SM.seq_list_match c1 l1_0 vmatch **
    SM.seq_list_match c2 l2_0 vmatch **
    pure (SZ.v mi == SZ.v lo + Seq.length c1 /\ SZ.v hi == SZ.v mi + Seq.length c2)
  returns res: bool
  ensures exists* c' l .
    range a (SZ.v lo) pre post c' **
    SM.seq_list_match c' l vmatch **
    Trade.trade
      (SM.seq_list_match c' l vmatch)
      (SM.seq_list_match c1 l1_0 vmatch ** SM.seq_list_match c2 l2_0 vmatch) **
    pure (
        spec_merge compare [] l1_0 l2_0 == (res, l) /\
        List.Tot.length l == List.Tot.length l1_0 + List.Tot.length l2_0
    )
{
    let mut pi1 = lo;
    SM.seq_list_match_length vmatch c1 l1_0;
    SM.seq_list_match_length vmatch c2 l2_0;
    Seq.append_empty_l (Seq.append c1 c2);
    rewrite (range a (SZ.v lo) pre post (Seq.append c1 c2))
         as (range a (SZ.v lo) pre post (Seq.append Seq.empty (Seq.append c1 c2)));
    Trade.refl (SM.seq_list_match c1 l1_0 vmatch ** SM.seq_list_match c2 l2_0 vmatch);
    SM.seq_list_match_nil_intro_trade Seq.empty [] vmatch (SM.seq_list_match c1 l1_0 vmatch ** SM.seq_list_match c2 l2_0 vmatch) (SM.seq_list_match c1 l1_0 vmatch ** SM.seq_list_match c2 l2_0 vmatch);
    SM.seq_list_match_nil_intro Seq.empty [] vmatch;
    let mut pi2 = mi;
    let mut pres = true;
    fold (merge_invariant vmatch compare a lo hi pre post c1 c2 l1_0 l2_0
        lo mi true
        Seq.empty c1 c2 [] l1_0 l2_0
    );
    while (
        let i1 = !pi1;
        let i2 = !pi2;
        let res = !pres;
        (res && not (i1 = i2 || i2 = hi))
    )
    invariant exists* i1 i2 res c0 c1' c2' accu l1' l2' .
        R.pts_to pi1 i1 ** R.pts_to pi2 i2 ** R.pts_to pres res **
        merge_invariant vmatch compare a lo hi pre post c1 c2 l1_0 l2_0 i1 i2 res c0 c1' c2' accu l1' l2'
    decreases (SZ.v hi - SZ.v !pi1 + (if !pres then 1 else 0))
    {
        with gi1 gi2 gres c0 c1' c2' accu l1 l2 .
            unfold (merge_invariant vmatch compare a lo hi pre post c1 c2 l1_0 l2_0 gi1 gi2 gres c0 c1' c2' accu l1 l2);
        let prf_res : squash (gres == true) = ();
        SM.seq_list_match_length vmatch c0 accu;
        SM.seq_list_match_length vmatch c1' l1;
        SM.seq_list_match_length vmatch c2' l2;
        let prf1 = SM.seq_list_match_cons_elim_trade c1' l1 vmatch;
        let prf2 = SM.seq_list_match_cons_elim_trade c2' l2 vmatch;
        let i1 = !pi1;
        let x1 = range_read a i1;
        let i2 = !pi2;
        let x2 = range_read a i2;
        Trade.rewrite_with_trade (vmatch (Seq.head c1') (List.Tot.hd l1))
            (vmatch x1 (List.Tot.hd l1));
        Trade.trans_hyp_l (vmatch x1 (List.Tot.hd l1)) _ _ _;
        Trade.rewrite_with_trade (vmatch (Seq.head c2') (List.Tot.hd l2))
            (vmatch x2 (List.Tot.hd l2));
        Trade.trans_hyp_l (vmatch x2 (List.Tot.hd l2)) _ _ _;
        let comp = impl_compare x1 x2;
        let prf_c1': squash (c1' `Seq.equal` Seq.cons x1 (Seq.tail c1')) = ();
        let _p : squash (Seq.head c2' == x2) = ();
        let prf_c2': squash (c2' `Seq.equal` Seq.cons x2 (Seq.tail c2')) =
          seq_helper_2 c2' x2;
        Trade.elim (vmatch x1 (List.Tot.hd l1) ** _) _;
        Trade.elim (vmatch x2 (List.Tot.hd l2) ** _) _;
        if (comp = 0s) {
            pres := false;
            fold (merge_invariant vmatch compare a lo hi pre post c1 c2 l1_0 l2_0 gi1 gi2 false c0
                c1'
                c2'
                accu
                l1
                l2
            )
        }
        else if (comp `I16.lt` 0s) {
            let i1' = SZ.add i1 1sz;
            pi1 := i1';
            let _p : squash (Seq.head c1' == x1) = ();
            let prf_c1' : squash (Seq.slice c1' 0 1 `Seq.equal` Seq.cons x1 Seq.empty) =
              seq_helper_1 c1' x1;
            merge_aux_consume_1 vmatch c0 accu c1' l1 c2' l2 x1 ();
            Trade.trans _ _ (SM.seq_list_match c1 l1_0 vmatch ** SM.seq_list_match c2 l2_0 vmatch);
            List.Tot.append_assoc accu l1 l2;
            List.Tot.append_assoc accu [List.Tot.hd l1] (List.Tot.tl l1);
            List.Tot.append_assoc (List.Tot.append accu [List.Tot.hd l1]) (List.Tot.tl l1) l2;
            merge_case_1 c0 x1 c1' c2';
            rewrite (range a (SZ.v lo) pre post (Seq.append c0 (Seq.append c1' c2')))
                 as (range a (SZ.v lo) pre post (Seq.append (Seq.append c0 (Seq.cons x1 Seq.empty)) (Seq.append (Seq.tail c1') c2')));
            fold (merge_invariant vmatch compare a lo hi pre post c1 c2 l1_0 l2_0 i1' gi2 gres
                (Seq.append c0 (Seq.cons x1 Seq.empty))
                (Seq.tail c1')
                c2'
                (accu `List.Tot.append` [List.Tot.hd l1])
                (List.Tot.tl l1)
                l2
            )
        } else {
            let i2' = SZ.add i2 1sz;
            let prf_c2' : squash (Seq.slice c2' 0 1 `Seq.equal` Seq.cons x2 Seq.empty) = seq_helper_1 c2' x2;
            merge_case_2_pre c0 c1' x2 c2';
            refocus a (SZ.v i1) (Seq.append pre c0) (Seq.append (Seq.tail c2') post)
              (Seq.append c1' (Seq.cons x2 Seq.empty));
            Swap.swap_range a i1 i2 i2';
            refocus a (SZ.v lo) pre post
              (Seq.append (Seq.append c0 (Seq.append (Seq.cons x2 Seq.empty) c1')) (Seq.tail c2'));
            merge_case_2_post c0 c1' x2 c2';
            rewrite (range a (SZ.v lo) pre post
                      (Seq.append (Seq.append c0 (Seq.append (Seq.cons x2 Seq.empty) c1')) (Seq.tail c2')))
                 as (range a (SZ.v lo) pre post
                      (Seq.append (Seq.append c0 (Seq.cons x2 Seq.empty)) (Seq.append c1' (Seq.tail c2'))));
            let i1' = SZ.add i1 1sz;
            pi1 := i1';
            pi2 := i2';
            merge_aux_consume_2 vmatch c0 accu c1' l1 c2' l2 x2 ();
            Trade.trans _ _ (SM.seq_list_match c1 l1_0 vmatch ** SM.seq_list_match c2 l2_0 vmatch);
            List.Tot.append_assoc l1 [List.Tot.hd l2] (List.Tot.tl l2);
            List.Tot.append_assoc accu (List.Tot.append l1 [List.Tot.hd l2]) (List.Tot.tl l2);
            List.Tot.append_assoc accu l1 [List.Tot.hd l2];
            List.Tot.append_assoc accu [List.Tot.hd l2] l1;
            List.Tot.append_assoc (List.Tot.append accu [List.Tot.hd l2]) l1 (List.Tot.tl l2);
            fold (merge_invariant vmatch compare a lo hi pre post c1 c2 l1_0 l2_0 i1' i2' gres
                (Seq.append c0 (Seq.cons x2 Seq.empty))
                c1'
                (Seq.tail c2')
                (accu `List.Tot.append` [List.Tot.hd l2])
                l1
                (List.Tot.tl l2)
            )
        }
    };
    with i1 i2 res c0 c1' c2' accu l1' l2' .
        unfold (merge_invariant vmatch compare a lo hi pre post c1 c2 l1_0 l2_0 i1 i2 res c0 c1' c2' accu l1' l2');
    SM.seq_list_match_append_intro_trade vmatch c1' l1' c2' l2';
    List.Tot.append_length l1' l2';
    Trade.trans_hyp_r (SM.seq_list_match c0 accu vmatch) (SM.seq_list_match (Seq.append c1' c2') (List.Tot.append l1' l2') vmatch) (SM.seq_list_match c1' l1' vmatch ** SM.seq_list_match c2' l2' vmatch) _;
    SM.seq_list_match_append_intro_trade vmatch c0 accu (c1' `Seq.append` c2') (l1' `List.Tot.append` l2');
    List.Tot.append_length accu (List.Tot.append l1' l2');
    Trade.trans _ _ (SM.seq_list_match c1 l1_0 vmatch ** SM.seq_list_match c2 l2_0 vmatch);
    !pres
}

(** Sort the elements of [a] with indices from [lo] up to [hi] *)
fn rec sort_range
  (#c #tl #th: Type0) {| indexable c tl |}
  (vmatch: tl -> th -> slprop)
  (compare: Ghost.erased (th -> th -> int))
  ([@@@FStar.Attributes.monomorphize] impl_compare: impl_compare_t vmatch compare)
  (a: c)
  (lo hi: SZ.t)
  (#pre #post: Ghost.erased (Seq.seq tl))
  (#s: Ghost.erased (Seq.seq tl))
  (#l: Ghost.erased (list th))
  requires
    range a (SZ.v lo) pre post s **
    SM.seq_list_match s l vmatch **
    pure (SZ.v lo + Seq.length s == SZ.v hi)
  returns res: bool
  ensures exists* s' l'.
    range a (SZ.v lo) pre post s' **
    SM.seq_list_match s' l' vmatch **
    Trade.trade
      (SM.seq_list_match s' l' vmatch)
      (SM.seq_list_match s l vmatch) **
    pure (
      spec_sort compare l == (res, l') /\
      Seq.length s' == Seq.length s
    )
  decreases (SZ.v hi - SZ.v lo)
{
  SM.seq_list_match_length vmatch s l;
  let len = hi `SZ.sub` lo;
  if (len `SZ.lt` 2sz) {
    Trade.refl (SM.seq_list_match s l vmatch);
    true
  } else {
    let len_half = len `SZ.div` 2sz;
    let mi = lo `SZ.add` len_half;
    let s1 = Ghost.hide (Seq.slice s 0 (SZ.v len_half));
    let s2 = Ghost.hide (Seq.slice s (SZ.v len_half) (Seq.length s));
    Seq.lemma_split s (SZ.v len_half);
    assert pure (Seq.length s1 == SZ.v len_half);
    assert pure (SZ.v mi == SZ.v lo + Seq.length s1);
    let l1l2 = Ghost.hide (List.Tot.splitAt (SZ.v len_half) l);
    let l1 = Ghost.hide (fst l1l2);
    let l2 = Ghost.hide (snd l1l2);
    SM.seq_list_match_congr vmatch s (s1 `Seq.append` s2) l (l1 `List.Tot.append` l2);
    Trade.rewrite_with_trade (SM.seq_list_match s l vmatch)
      (SM.seq_list_match (s1 `Seq.append` s2) (l1 `List.Tot.append` l2) vmatch);
    SM.seq_list_match_append_elim_trade vmatch s1 l1 s2 l2;
    Trade.trans _ _ (SM.seq_list_match s l vmatch);
    refocus a (SZ.v lo) pre (Seq.append s2 post) s1;
    let res = sort_range vmatch compare impl_compare a lo mi;
    with s1' l1' . assert (range a (SZ.v lo) pre (Seq.append s2 post) s1' ** SM.seq_list_match s1' l1' vmatch);
    SM.seq_list_match_length vmatch s1' l1';
    assert pure (Seq.length s1' == Seq.length s1);
    Seq.lemma_len_append pre s1';
    Trade.trans_hyp_l (SM.seq_list_match s1' l1' vmatch) (SM.seq_list_match s1 l1 vmatch) (SM.seq_list_match s2 l2 vmatch) (SM.seq_list_match s l vmatch);
    if (not res) {
      refocus a (SZ.v lo) pre post (Seq.append s1' s2);
      SM.seq_list_match_append_intro_trade vmatch s1' l1' s2 l2;
      Trade.trans _ _ (SM.seq_list_match s l vmatch);
      false
    } else {
      refocus a (SZ.v mi) (Seq.append pre s1') post s2;
      let res = sort_range vmatch compare impl_compare a mi hi;
      with s2' l2' . assert (range a (SZ.v mi) (Seq.append pre s1') post s2' ** SM.seq_list_match s2' l2' vmatch);
      assert pure (Seq.length s2' == Seq.length s2);
      Seq.lemma_len_append s1' s2';
      assert pure (Seq.length (Seq.append s1' s2') == Seq.length s);
      SM.seq_list_match_length vmatch s2' l2';
      Trade.trans_hyp_r (SM.seq_list_match s1' l1' vmatch) (SM.seq_list_match s2' l2' vmatch) (SM.seq_list_match s2 l2 vmatch) (SM.seq_list_match s l vmatch);
      range_join a #_ #pre #post #s1' #s2' (SZ.v lo);
      if (not res) {
        SM.seq_list_match_append_intro_trade vmatch s1' l1' s2' l2';
        Trade.trans _ _ (SM.seq_list_match s l vmatch);
        false
      } else {
        let res = merge vmatch compare impl_compare a lo mi hi;
        Trade.trans _ _ (SM.seq_list_match s l vmatch);
        SM.seq_list_match_length vmatch _ _;
        res
      }
    }
  }
}

(** Sort a whole container, of length [len] *)
fn sort
  (#c #tl #th: Type0) {| indexable c tl |}
  (vmatch: tl -> th -> slprop)
  (compare: Ghost.erased (th -> th -> int))
  ([@@@FStar.Attributes.monomorphize] impl_compare: impl_compare_t vmatch compare)
  (a: c)
  (len: SZ.t)
  (#s: Ghost.erased (Seq.seq tl))
  (#l: Ghost.erased (list th))
  requires
    P.pts_to a (Ghost.reveal s) **
    SM.seq_list_match s l vmatch **
    pure (Seq.length s == SZ.v len)
  returns res: bool
  ensures exists* s' l'.
    P.pts_to a s' **
    SM.seq_list_match s' l' vmatch **
    Trade.trade
      (SM.seq_list_match s' l' vmatch)
      (SM.seq_list_match s l vmatch) **
    pure (
      spec_sort compare l == (res, l') /\
      Seq.length s' == Seq.length s
    )
{
  range_intro a;
  rewrite (range a 0 Seq.empty Seq.empty s)
       as (range a (SZ.v 0sz) Seq.empty Seq.empty s);
  let res = sort_range vmatch compare impl_compare a 0sz len;
  with s'. assert (range a (SZ.v 0sz) Seq.empty Seq.empty s');
  rewrite (range a (SZ.v 0sz) Seq.empty Seq.empty s')
       as (range a 0 Seq.empty Seq.empty s');
  range_elim a;
  res
}
