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

#lang-pulse
open Pulse.Lib.Pervasives
open Pulse.Lib.TotalOrder
open Pulse.Lib.Indexable
open FStar.Order

module Seq = FStar.Seq
module SZ = FStar.SizeT
module SeqP = FStar.Seq.Properties

//
// Total order helpers - connect negation of <? to <=?
//
let not_lt_implies_ge #t {| o:total_order t |} (x y:t)
  : Lemma (requires not (x <? y))
          (ensures y <=? x)
  = // not (lt (compare x y)) means compare x y is Eq or Gt
    // compare y x = flip_order (compare x y)
    // If compare x y = Eq, then compare y x = Eq, so le (compare y x)
    // If compare x y = Gt, then compare y x = Lt, so le (compare y x)
    ()

let not_le_implies_lt #t {| o:total_order t |} (x y:t)
  : Lemma (requires not (x <=? y))
          (ensures y <? x)
  = // not (le (compare x y)) means compare x y is Gt
    // compare y x = flip_order (Gt) = Lt, so lt (compare y x)
    ()

let le_lt_trans #t {| o:total_order t |} (x y z:t)
  : Lemma (requires x <=? y /\ y <? z)
          (ensures x <? z)
  = // le (compare x y) means Lt or Eq
    // lt (compare y z) means Lt
    // By transitivity: x <= y < z implies x < z
    ()

let lt_implies_le #t {| o:total_order t |} (x y:t)
  : Lemma (requires x <? y)
          (ensures x <=? y)
  = // lt implies le
    ()

let le_le_trans #t {| o:total_order t |} (x y z:t)
  : Lemma (requires x <=? y /\ y <=? z)
          (ensures x <=? z)
  = // le is transitive
    ()

// Index relationship lemmas
let left_idx_parent_of (i:nat{i > 0}) : Lemma (left_idx (parent_idx i) = i \/ right_idx (parent_idx i) = i) = ()

// If left_idx i = j, then parent_idx j = i (assuming j > 0)
let left_idx_inj (i j:nat) : Lemma (requires left_idx i = j /\ j > 0) (ensures parent_idx j = i) = ()

// If right_idx i = j, then parent_idx j = i (assuming j > 0)  
let right_idx_inj (i j:nat) : Lemma (requires right_idx i = j /\ j > 0) (ensures parent_idx j = i) = ()

// left_idx i can never equal right_idx j for any i, j  (2i+1 = 2j+2 impossible)
let left_neq_right (i j:nat) : Lemma (left_idx i <> right_idx j) = ()

// heap_up_at s i = node i satisfies heap relation with parent (i.e., parent <= i)
let heap_up_at #t {| total_order t |} (s:Seq.seq t) (i:nat{i < Seq.length s}) : prop =
  i = 0 \/ Seq.index s (parent_idx i) <=? Seq.index s i

// heap_down_at s i = node i satisfies heap relation with children (i.e., i <= children)
let heap_down_at #t {| total_order t |} (s:Seq.seq t) (i:nat{i < Seq.length s}) : prop =
  (left_idx i < Seq.length s ==> Seq.index s i <=? Seq.index s (left_idx i)) /\
  (right_idx i < Seq.length s ==> Seq.index s i <=? Seq.index s (right_idx i))

// Full heap = heap_down_at holds for all nodes
let is_heap_alt #t {| total_order t |} (s:Seq.seq t) : prop =
  forall (i:nat). i < Seq.length s ==> heap_down_at s i

// Almost heap for sift_up: node at `bad` might be smaller than its parent
// - All heap_up_at hold except at `bad`
// - All heap_down_at hold except possibly at parent(bad) with respect to `bad`
// Equivalently: all ordering relations hold EXCEPT maybe parent(bad) > bad
let almost_heap_sift_up #t {| total_order t |} (s:Seq.seq t) (bad:nat{bad < Seq.length s}) : prop =
  // All heap_up_at hold except at bad
  (forall (i:nat). i < Seq.length s /\ i <> bad ==> heap_up_at s i) /\
  // For all nodes, heap_down_at holds for children other than `bad`
  (forall (i:nat). i < Seq.length s ==>
    (left_idx i < Seq.length s /\ left_idx i <> bad ==> Seq.index s i <=? Seq.index s (left_idx i)) /\
    (right_idx i < Seq.length s /\ right_idx i <> bad ==> Seq.index s i <=? Seq.index s (right_idx i)))

// Lemma: if almost_heap_sift_up and bad satisfies heap_up_at, then full heap
// Helper: bad is left_idx or right_idx of its parent
let bad_is_child_of_parent (bad:nat{bad > 0})
  : Lemma (left_idx (parent_idx bad) = bad \/ right_idx (parent_idx bad) = bad)
  = let p = parent_idx bad in
    // bad = (bad - 1) / 2 * 2 + 1 (if bad is odd => left child)
    // bad = (bad - 1) / 2 * 2 + 2 (if bad is even => right child)
    // left_idx p = 2*p + 1, right_idx p = 2*p + 2
    // p = (bad - 1) / 2
    // 2*p + 1 = 2*((bad-1)/2) + 1
    // 2*p + 2 = 2*((bad-1)/2) + 2
    // If bad is odd: bad = 2k+1 for some k, p = k, left_idx p = 2k+1 = bad
    // If bad is even: bad = 2k+2 for some k, p = k (since (2k+1)/2 = k), right_idx p = 2k+2 = bad
    ()

// Helper: left_idx i = bad implies i = parent_idx bad
let left_idx_parent (bad:nat{bad > 0}) (i:nat)
  : Lemma (requires left_idx i = bad)
          (ensures i = parent_idx bad)
  = // left_idx i = 2*i + 1 = bad
    // i = (bad - 1) / 2 = parent_idx bad
    ()

// Helper: right_idx i = bad implies i = parent_idx bad  
let right_idx_parent (bad:nat{bad > 0}) (i:nat)
  : Lemma (requires right_idx i = bad)
          (ensures i = parent_idx bad)
  = // right_idx i = 2*i + 2 = bad
    // i = (bad - 2) / 2
    // parent_idx bad = (bad - 1) / 2
    // For even bad: bad = 2k+2, (bad-2)/2 = k, (bad-1)/2 = k
    // These are equal
    ()

// Show that for any i, heap_down_at s i holds
let almost_up_implies_heap_down #t {| total_order t |} 
  (s:Seq.seq t) (bad:nat{bad < Seq.length s}) (i:nat{i < Seq.length s})
  : Lemma (requires almost_heap_sift_up s bad /\ heap_up_at s bad)
          (ensures heap_down_at s i)
  = if bad = 0 then (
      // bad = 0 is not anyone's child (left_idx j >= 1, right_idx j >= 2)
      // So the exclusions in almost_heap_sift_up don't apply to any real child
      // For any i: left_idx i <> 0 (since left_idx i = 2i+1 >= 1)
      //            right_idx i <> 0 (since right_idx i = 2i+2 >= 2)
      // So from almost_heap_sift_up, we directly get heap_down_at s i
      assert (forall (j:nat). j < Seq.length s ==> left_idx j <> 0);
      assert (forall (j:nat). j < Seq.length s ==> right_idx j <> 0);
      ()
    )
    else (
      let p = parent_idx bad in
      bad_is_child_of_parent bad;
      
      if i = p then (
        // i = parent of bad. Need: s[i] <= s[left_idx i] /\ s[i] <= s[right_idx i]
        // Case 1: left_idx i = bad. Then s[i] <= s[bad] from heap_up_at bad.
        //         Also s[i] <= s[right_idx i] from almost_heap_sift_up (right_idx i <> bad if left_idx i = bad)
        // Case 2: right_idx i = bad. Then s[i] <= s[bad] from heap_up_at bad.
        //         Also s[i] <= s[left_idx i] from almost_heap_sift_up
        // Wait, we need to check: if left_idx i = bad, can right_idx i = bad too? No, since left <> right.
        if left_idx i = bad then (
          // s[i] <= s[bad] from heap_up_at
          // s[i] <= s[right_idx i] when right_idx i <> bad, which is true
          assert (right_idx i <> bad)  // because left_idx i <> right_idx i
        ) else if right_idx i = bad then (
          // s[i] <= s[bad] from heap_up_at  
          // s[i] <= s[left_idx i] when left_idx i <> bad, which is true by this branch
          ()
        ) else (
          // Neither child is bad, direct from almost_heap_sift_up
          ()
        )
      )
      else (
        // i <> p. Need to show left_idx i <> bad and right_idx i <> bad.
        if left_idx i = bad then (
          left_idx_parent bad i;  // proves i = p, contradiction with i <> p
          assert False
        );
        if right_idx i = bad then (
          right_idx_parent bad i;  // proves i = p, contradiction with i <> p
          assert False
        )
        // Now SMT should see left_idx i <> bad /\ right_idx i <> bad
        // and apply almost_heap_sift_up
      )
    )

// When heap_up_at bad holds, it means parent(bad) <= bad, which fills in the missing
// ordering relation in almost_heap_sift_up  
#push-options "--fuel 1 --ifuel 1"
let almost_to_full_heap #t {| total_order t |} (s:Seq.seq t) (bad:nat{bad < Seq.length s})
  : Lemma (requires almost_heap_sift_up s bad /\ heap_up_at s bad)
          (ensures is_heap s)
  = // `almost_up_implies_heap_down` already establishes `heap_down_at s i` for
    // every index, so no induction on the length is needed here.  The previous
    // formulation recursed and asked Z3 to glue the inductive hypothesis at
    // `n-1` to the new fact at `n-1`; that step was unstable, flipping between
    // `unsat` and `canceled` merely under renamings of the gensym'd universe
    // variables in the SMT encoding.
    let aux (i:nat) : Lemma (i < Seq.length s ==> heap_down_at s i) =
      if i < Seq.length s then almost_up_implies_heap_down s bad i
    in
    FStar.Classical.forall_intro aux
#pop-options

// Lemma: is_heap is equivalent to is_heap_alt
let heap_equiv #t {| total_order t |} (s:Seq.seq t)
  : Lemma (is_heap s <==> is_heap_alt s)
  = ()

// Lemma: parent_idx decreases
let parent_idx_lt (i:nat{i > 0}) : Lemma (parent_idx i < i) = ()

//
// Swap
//
let swap_seq #t (s:Seq.seq t) (i j:nat{i < Seq.length s /\ j < Seq.length s})
  : s':Seq.seq t{Seq.length s' == Seq.length s} =
  Seq.upd (Seq.upd s i (Seq.index s j)) j (Seq.index s i)

let swap_length #t (s:Seq.seq t) (i j:nat{i < Seq.length s /\ j < Seq.length s})
  : Lemma (Seq.length (swap_seq s i j) == Seq.length s)
  = ()

let swap_index #t (s:Seq.seq t) (i j:nat{i < Seq.length s /\ j < Seq.length s})
                   (k:nat{k < Seq.length s})
  : Lemma (Seq.index (swap_seq s i j) k ==
           (if k = j then Seq.index s i
            else if k = i then Seq.index s j
            else Seq.index s k))
          [SMTPat (Seq.index (swap_seq s i j) k)]
  = let s' = Seq.upd s i (Seq.index s j) in
    if k = j then
      Seq.lemma_index_upd1 s' j (Seq.index s i)
    else (
      Seq.lemma_index_upd2 s' j (Seq.index s i) k;
      if k = i then Seq.lemma_index_upd1 s i (Seq.index s j)
      else Seq.lemma_index_upd2 s i (Seq.index s j) k
    )

let swap_index_i #t (s:Seq.seq t) (i j:nat{i < Seq.length s /\ j < Seq.length s})
  : Lemma (Seq.index (swap_seq s i j) i == Seq.index s j)
  = ()

let swap_index_j #t (s:Seq.seq t) (i j:nat{i < Seq.length s /\ j < Seq.length s /\ i <> j})
  : Lemma (Seq.index (swap_seq s i j) j == Seq.index s i)
  = ()

let swap_index_other #t (s:Seq.seq t) (i j k:nat{i < Seq.length s /\ j < Seq.length s /\ k < Seq.length s /\ k <> i /\ k <> j})
  : Lemma (Seq.index (swap_seq s i j) k == Seq.index s k)
  = ()

//
// Root is minimum: the element at index 0 is <= all elements in a heap
//
let rec root_le_element #t {| total_order t |} (s:Seq.seq t) (i:nat)
  : Lemma (requires is_heap s /\ Seq.length s > 0 /\ i < Seq.length s)
          (ensures Seq.index s 0 <=? Seq.index s i)
          (decreases i)
  = if i = 0 then (
      // reflexivity: s[0] <=? s[0]
      ()
    ) else (
      let p = parent_idx i in
      parent_idx_lt i;
      root_le_element s p;  // s[0] <=? s[p]
      // From is_heap: s[p] <=? s[i] (since i is left or right child of p)
      bad_is_child_of_parent i;
      // Transitivity: s[0] <=? s[p] /\ s[p] <=? s[i] ==> s[0] <=? s[i]
      le_le_trans (Seq.index s 0) (Seq.index s p) (Seq.index s i)
    )

// count, is_minimum, and extends are defined in the .fsti

let heap_root_is_minimum #t {| total_order t |} (s:Seq.seq t)
  : Lemma (requires is_heap s /\ Seq.length s > 0)
          (ensures is_minimum (Seq.index s 0) s)
  = let root = Seq.index s 0 in
    let aux (i:nat{i < Seq.length s}) : Lemma (root <=? Seq.index s i) =
      root_le_element s i
    in
    Classical.forall_intro aux

// Lemma: snoc extends
let snoc_extends (#t:eqtype) (s:Seq.seq t) (x:t)
  : Lemma (extends s (Seq.snoc s x) x)
  = let s' = Seq.snoc s x in
    // Use lemma_append_count_aux for snoc (which is append s (create 1 x))
    SeqP.lemma_append_count_aux x s (Seq.create 1 x);
    let aux (y:t) : Lemma (requires y =!= x) (ensures count y s' == count y s) =
      SeqP.lemma_append_count_aux y s (Seq.create 1 x)
    in
    Classical.forall_intro (Classical.move_requires aux)

// Lemma: count after swap is unchanged
let count_swap (#t:eqtype) (s:Seq.seq t) (i j:nat{i < Seq.length s /\ j < Seq.length s}) (x:t)
  : Lemma (ensures count x (swap_seq s i j) == count x s)
  = swap_length s i j;
    if i <= j then (
      // swap_seq uses Seq.upd twice, need to relate to Seq.swap
      // Seq.swap s i j = upd (upd s i s[j]) j s[i]
      // which is exactly swap_seq
      if i = j then assert (Seq.equal (swap_seq s i j) s);
      assert (Seq.equal (swap_seq s i j) (Seq.swap s i j));
      SeqP.lemma_swap_permutes_aux s i j x
    ) else (
      // j < i case
      assert (Seq.equal (swap_seq s i j) (Seq.swap s j i));
      SeqP.lemma_swap_permutes_aux s j i x
    )

// Helper for sift_up_swap_heap_up_at: case i = child
let sift_up_swap_heap_up_at_child #t {| total_order t |}
  (s:Seq.seq t) (child:nat{child > 0 /\ child < Seq.length s})
  (i:nat{i < Seq.length s /\ i = child})
  : Lemma (requires almost_heap_sift_up s child /\
                    Seq.index s child <? Seq.index s (parent_idx child))
          (ensures heap_up_at (swap_seq s child (parent_idx child)) i)
  = let p = parent_idx child in
    swap_length s child p;
    swap_index_i s child p;
    swap_index_j s child p;
    lt_implies_le (Seq.index s child) (Seq.index s p)

// Helper for sift_up_swap_heap_up_at: case parent_idx i = parent_idx child (i is sibling of child)
let sift_up_swap_heap_up_at_sibling #t {| total_order t |}
  (s:Seq.seq t) (child:nat{child > 0 /\ child < Seq.length s})
  (i:nat{i < Seq.length s /\ i <> 0 /\ i <> child /\ parent_idx i = parent_idx child})
  : Lemma (requires almost_heap_sift_up s child /\
                    Seq.index s child <? Seq.index s (parent_idx child))
          (ensures heap_up_at (swap_seq s child (parent_idx child)) i)
  = let p = parent_idx child in
    let v = Seq.index s child in
    let u = Seq.index s p in
    swap_length s child p;
    swap_index_i s child p;
    swap_index_j s child p;
    swap_index_other s child p i;
    lt_implies_le v u;
    // From almost_heap_sift_up part 2: s[p] <=? s[i] when i <> child
    // v <=? u and u <=? s[i], so v <=? s[i]
    le_le_trans v u (Seq.index s i)

// Helper for sift_up_swap_heap_up_at: case parent_idx i = child (i is grandchild)
#push-options "--fuel 1 --ifuel 1"
let sift_up_swap_heap_up_at_gchild #t {| total_order t |}
  (s:Seq.seq t) (child:nat{child > 0 /\ child < Seq.length s})
  (i:nat{i < Seq.length s /\ i <> 0 /\ i <> child /\ parent_idx i = child})
  : Lemma (requires almost_heap_sift_up s child /\
                    Seq.index s child <? Seq.index s (parent_idx child) /\
                    (left_idx child < Seq.length s ==> 
                      Seq.index s (parent_idx child) <=? Seq.index s (left_idx child)) /\
                    (right_idx child < Seq.length s ==> 
                      Seq.index s (parent_idx child) <=? Seq.index s (right_idx child)))
          (ensures heap_up_at (swap_seq s child (parent_idx child)) i)
  = let p = parent_idx child in
    let u = Seq.index s p in
    swap_length s child p;
    swap_index_i s child p;
    parent_idx_lt child;
    parent_idx_lt i;
    swap_index_other s child p i;
    // i is grandchild: parent_idx i = child, so i = left_idx child or i = right_idx child
    bad_is_child_of_parent i;
    // From precondition: u <=? s[left_idx child] and u <=? s[right_idx child]
    // s'[child] = u, s'[i] = s[i]
    assert (left_idx child = i \/ right_idx child = i)
#pop-options

// Helper: instantiate heap_up_at from almost_heap_sift_up
let heap_up_at_from_almost_heap_sift_up #t {| total_order t |} 
  (s:Seq.seq t) (child:nat{child > 0 /\ child < Seq.length s})
  (i:nat{i < Seq.length s /\ i <> child})
  : Lemma (requires almost_heap_sift_up s child)
          (ensures heap_up_at s i)
  = ()

// Helper for sift_up_swap_heap_up_at: case i is elsewhere
// Precondition: i is not 0, child, p = parent child, and parent_idx i is not p or child
#push-options "--fuel 1 --ifuel 1"
let sift_up_swap_heap_up_at_other #t {| total_order t |}
  (s:Seq.seq t) (child:nat{child > 0 /\ child < Seq.length s})
  (i:nat{i < Seq.length s /\ i <> 0 /\ i <> child /\ i <> parent_idx child /\ parent_idx i <> parent_idx child /\ parent_idx i <> child})
  : Lemma (requires almost_heap_sift_up s child)
          (ensures heap_up_at (swap_seq s child (parent_idx child)) i)
  = let p = parent_idx child in
    let pi = parent_idx i in
    swap_length s child p;
    swap_index_other s child p i;
    swap_index_other s child p pi;
    // Explicitly instantiate heap_up_at s i from almost_heap_sift_up
    heap_up_at_from_almost_heap_sift_up s child i
#pop-options

// Helper for sift_up_swap_lemma: heap_up_at after swap
#push-options "--fuel 1 --ifuel 1"
let sift_up_swap_heap_up_at #t {| total_order t |}
  (s:Seq.seq t) (child:nat{child > 0 /\ child < Seq.length s})
  (i:nat{i < Seq.length s})
  : Lemma (requires almost_heap_sift_up s child /\
                    Seq.index s child <? Seq.index s (parent_idx child) /\
                    (left_idx child < Seq.length s ==> 
                      Seq.index s (parent_idx child) <=? Seq.index s (left_idx child)) /\
                    (right_idx child < Seq.length s ==> 
                      Seq.index s (parent_idx child) <=? Seq.index s (right_idx child)) /\
                    i <> parent_idx child)
          (ensures heap_up_at (swap_seq s child (parent_idx child)) i)
  = let p = parent_idx child in
    if i = 0 then ()
    else if i = child then sift_up_swap_heap_up_at_child s child i
    else if parent_idx i = p then sift_up_swap_heap_up_at_sibling s child i
    else if parent_idx i = child then sift_up_swap_heap_up_at_gchild s child i
    else (
      // At this point: i <> 0, i <> child, parent_idx i <> p, parent_idx i <> child
      // From precondition: i <> p
      // All conditions for sift_up_swap_heap_up_at_other are satisfied
      sift_up_swap_heap_up_at_other s child i
    )
#pop-options

// Helper for sift_up_swap_lemma: part 2 (parent->child ordering except at bad)
#push-options "--z3rlimit 80 --fuel 0 --ifuel 1"
let sift_up_swap_part2 #t {| total_order t |}
  (s:Seq.seq t) (child:nat{child > 0 /\ child < Seq.length s})
  (i:nat{i < Seq.length s})
  : Lemma (requires almost_heap_sift_up s child /\
                    Seq.index s child <? Seq.index s (parent_idx child) /\
                    (left_idx child < Seq.length s ==> 
                      Seq.index s (parent_idx child) <=? Seq.index s (left_idx child)) /\
                    (right_idx child < Seq.length s ==> 
                      Seq.index s (parent_idx child) <=? Seq.index s (right_idx child)))
          (ensures (left_idx i < Seq.length s /\ left_idx i <> parent_idx child ==> 
                     Seq.index (swap_seq s child (parent_idx child)) i <=? 
                     Seq.index (swap_seq s child (parent_idx child)) (left_idx i)) /\
                   (right_idx i < Seq.length s /\ right_idx i <> parent_idx child ==> 
                     Seq.index (swap_seq s child (parent_idx child)) i <=? 
                     Seq.index (swap_seq s child (parent_idx child)) (right_idx i)))
  = let p = parent_idx child in
    let v = Seq.index s child in
    let u = Seq.index s p in
    let s' = swap_seq s child p in
    swap_length s child p;
    swap_index_i s child p;
    swap_index_j s child p;
    lt_implies_le v u;
    
    // For left child of i (when it exists and <> p):
    if left_idx i < Seq.length s && left_idx i <> p then (
      let li = left_idx i in
      if i = p then (
        if li = child then ()
        else (
          swap_index_other s child p li;
          lt_implies_le v u;
          le_le_trans v u (Seq.index s li)
        )
      )
      else if i = child then (
        // s'[child] = u, s'[li] = s[li] (since li > child > p).
        // Need u <=? s[li]. From additional precondition. ✓
        swap_index_other s child p li;
        ()
      )
      else (
        // i <> p, i <> child. s'[i] = s[i], s'[li] = s[li] (since li <> p).
        // Need to prove li <> child. If li = child, then i = parent_idx child = p. But i <> p.
        // So li <> child. We can prove this using: left_idx i = li = child implies parent_idx child = i.
        // But parent_idx child = p. So i = p. Contradiction with i <> p.
        if li = child then left_idx_inj i child;
        // But parent_idx child = p and i <> p, so li <> child.
        assert (li <> child);
        swap_index_other s child p i;
        swap_index_other s child p li;
        ()
      )
    );
    // Similarly for right child
    if right_idx i < Seq.length s && right_idx i <> p then (
      let ri = right_idx i in
      if i = p then (
        if ri = child then ()
        else (
          swap_index_other s child p ri;
          lt_implies_le v u;
          le_le_trans v u (Seq.index s ri)
        )
      )
      else if i = child then (
        swap_index_other s child p ri;
        ()
      )
      else (
        // Same reasoning as for left child
        if ri = child then right_idx_inj i child;
        assert (ri <> child);
        swap_index_other s child p i;
        swap_index_other s child p ri;
        ()
      )
    )
#pop-options

//
// Key lemma for sift_up: after swapping child with parent, 
// the almost_heap property shifts to the parent
//
let sift_up_swap_lemma #t {| total_order t |} 
  (s:Seq.seq t) (child:nat{child > 0 /\ child < Seq.length s})
  : Lemma (requires almost_heap_sift_up s child /\
                    Seq.index s child <? Seq.index s (parent_idx child) /\
                    (left_idx child < Seq.length s ==> 
                      Seq.index s (parent_idx child) <=? Seq.index s (left_idx child)) /\
                    (right_idx child < Seq.length s ==> 
                      Seq.index s (parent_idx child) <=? Seq.index s (right_idx child)))
          (ensures almost_heap_sift_up (swap_seq s child (parent_idx child)) (parent_idx child))
  = let p = parent_idx child in
    let s' = swap_seq s child p in
    swap_length s child p;
    
    // Part 1: heap_up_at for all i <> p
    let aux1 (i:nat{i < Seq.length s' /\ i <> p}) : Lemma (heap_up_at s' i)
      = sift_up_swap_heap_up_at s child i
    in
    FStar.Classical.forall_intro aux1;
    
    // Part 2: parent-child ordering except at p
    let aux2 (i:nat{i < Seq.length s'})
      : Lemma ((left_idx i < Seq.length s' /\ left_idx i <> p ==> Seq.index s' i <=? Seq.index s' (left_idx i)) /\
               (right_idx i < Seq.length s' /\ right_idx i <> p ==> Seq.index s' i <=? Seq.index s' (right_idx i)))
      = sift_up_swap_part2 s child i
    in
    FStar.Classical.forall_intro aux2

// Helper: After sift_up swap, the new parent->grandchildren property holds
// New grandchildren (children of new bad = parent of child) = children of child's parent = child and sibling
// New parent = grandparent. We need s'[gp] <=? s'[child] and s'[gp] <=? s'[sibling].
// Helper for sift_up: After swapping idx with parent, establish the grandparent->children property
// for the recursive call. The recursive call has new idx = parent, new sequence = swap_seq.
// The invariant requires: swap_seq[gp] <=? swap_seq[children of parent].
#push-options "--fuel 1 --ifuel 1"
// One child [k] of the parent of [child]: s'[gp] <=? s'[k]
let grandparent_up_after_swap_child #t {| total_order t |}
  (s:Seq.seq t) (child:nat{child > 0 /\ child < Seq.length s}) (k:nat)
  : Lemma (requires almost_heap_sift_up s child /\
                    Seq.index s child <? Seq.index s (parent_idx child) /\
                    parent_idx child > 0 /\ k < Seq.length s /\
                    (k == left_idx (parent_idx child) \/ k == right_idx (parent_idx child)))
          (ensures parent_idx (parent_idx child) < parent_idx child /\
                   Seq.length (swap_seq s child (parent_idx child)) == Seq.length s /\
                   Seq.index (swap_seq s child (parent_idx child)) (parent_idx (parent_idx child)) <=?
                   Seq.index (swap_seq s child (parent_idx child)) k)
  = let p = parent_idx child in
    swap_length s child p;
    let gp = parent_idx p in
    parent_idx_lt child;
    parent_idx_lt p;
    // s'[gp] = s[gp] (gp < p < child, so gp <> child, gp <> p)
    swap_index_other s child p gp;
    // From almost_heap_sift_up part 2 for gp: s[gp] <=? s[p] (since p <> child = bad)
    left_idx_parent_of p;
    assert (Seq.index s gp <=? Seq.index s p);
    if k = child then
      // s'[child] = s[p] (from swap)
      swap_index_i s child p
    else (
      // k <> child, and k <> p (since k > p): s'[k] = s[k]
      swap_index_other s child p k;
      // From almost_heap_sift_up part 2 for p: s[p] <=? s[k] (since k <> child)
      // By transitivity: s[gp] <=? s[p] <=? s[k]
      le_le_trans (Seq.index s gp) (Seq.index s p) (Seq.index s k)
    )

let grandparent_up_after_swap #t {| total_order t |} 
  (s:Seq.seq t) (child:nat{child > 0 /\ child < Seq.length s})
  : Lemma (requires almost_heap_sift_up s child /\
                    Seq.index s child <? Seq.index s (parent_idx child))
          (ensures (parent_idx child > 0 ==>
                     (left_idx (parent_idx child) < Seq.length s ==> 
                       Seq.index (swap_seq s child (parent_idx child)) (parent_idx (parent_idx child)) <=? 
                       Seq.index (swap_seq s child (parent_idx child)) (left_idx (parent_idx child))) /\
                     (right_idx (parent_idx child) < Seq.length s ==> 
                       Seq.index (swap_seq s child (parent_idx child)) (parent_idx (parent_idx child)) <=? 
                       Seq.index (swap_seq s child (parent_idx child)) (right_idx (parent_idx child)))))
  = let p = parent_idx child in
    swap_length s child p;
    if p > 0 then (
      if left_idx p < Seq.length s then
        grandparent_up_after_swap_child s child (left_idx p);
      if right_idx p < Seq.length s then
        grandparent_up_after_swap_child s child (right_idx p)
    )
#pop-options

/// Swap helper
fn swap (#t:Type0) (#c:Type0) {| indexable c t |} (a:c) (i j:SZ.t)
  (#s:erased (Seq.seq t){SZ.v i < Seq.length s /\ SZ.v j < Seq.length s})
  (#q:erased (Seq.seq t))
  requires range a 0 Seq.empty q s
  ensures range a 0 Seq.empty q (swap_seq s (SZ.v i) (SZ.v j))
{
  let vi = range_read a i;
  let vj = range_read a j;
  range_write a i vj;
  range_write a j vi;
  swap_length s (SZ.v i) (SZ.v j);
  ()
}

// Lemma: swap preserves all counts (permutation)
let swap_preserves_counts (#t:eqtype) (s:Seq.seq t) (i j:nat{i < Seq.length s /\ j < Seq.length s})
  : Lemma (forall (y:t). count y (swap_seq s i j) == count y s)
  = let aux (y:t) : Lemma (count y (swap_seq s i j) == count y s) =
      count_swap s i j y
    in
    Classical.forall_intro aux

/// Sift up with proper invariant
/// Postcondition: s' is a permutation of s (same counts for all elements)
fn rec sift_up (#t:eqtype) {| total_order t |} (#c:Type0) {| indexable c t |} (a:c) (idx:SZ.t)
  (#s:erased (Seq.seq t){SZ.v idx < Seq.length s})
  (#q:erased (Seq.seq t))
  requires range a 0 Seq.empty q s
  requires pure (almost_heap_sift_up s (SZ.v idx) /\
                                 (SZ.v idx > 0 ==>
                                   (left_idx (SZ.v idx) < Seq.length s ==> 
                                     Seq.index s (parent_idx (SZ.v idx)) <=? Seq.index s (left_idx (SZ.v idx))) /\
                                   (right_idx (SZ.v idx) < Seq.length s ==> 
                                     Seq.index s (parent_idx (SZ.v idx)) <=? Seq.index s (right_idx (SZ.v idx)))))
  ensures exists* s'. range a 0 Seq.empty q s' ** pure (Seq.length s' == Seq.length s /\ is_heap s' /\
                                              (forall (y:t). count y s' == count y s))
  decreases (SZ.v idx)
{
  if (idx = 0sz) {
    // At root, heap_up_at is trivially satisfied
    heap_equiv s;
    almost_to_full_heap s 0;
    ()
  } else {
    let parent : SZ.t = SZ.div (SZ.sub idx 1sz) 2sz;
    let current_val = range_read a idx;
    let parent_val = range_read a parent;
    
    if (current_val <? parent_val) {
      // Need to swap
      // Note: parent = parent_idx idx
      assert (pure (SZ.v parent == parent_idx (SZ.v idx)));
      swap a idx parent;
      // After swap, the almost_heap property moves to parent
      sift_up_swap_lemma s (SZ.v idx);
      // Establish the grandparent->children property for recursive call
      grandparent_up_after_swap s (SZ.v idx);
      // Swap preserves counts
      swap_preserves_counts s (SZ.v idx) (SZ.v parent);
      swap_length s (SZ.v idx) (SZ.v parent);
      sift_up a parent #(swap_seq s (SZ.v idx) (SZ.v parent)) #q
    } else {
      // Current >= parent, so heap_up_at holds at idx
      // Combined with almost_heap_sift_up, we have full heap
      almost_to_full_heap s (SZ.v idx);
      ()
    }
  }
}

// Lemma: after appending to a heap, we get almost_heap_sift_up at the last position
let snoc_almost_heap #t {| total_order t |} (s:Seq.seq t) (x:t)
  : Lemma (requires is_heap s)
          (ensures almost_heap_sift_up (Seq.snoc s x) (Seq.length s))
  = ()

/// Sift down - the invariant is:
/// - All heap_down_at hold except at `bad`
/// - All heap_up_at hold except for children of `bad`
/// This allows the node at `bad` to be larger than its children
let almost_heap_sift_down #t {| total_order t |} (s:Seq.seq t) (bad:nat{bad < Seq.length s}) : prop =
  // All heap_up_at hold except for direct children of bad
  (forall (i:nat). i < Seq.length s /\ (i = 0 \/ parent_idx i <> bad) ==> heap_up_at s i) /\
  // All heap_down_at hold except at bad
  (forall (i:nat). i < Seq.length s /\ i <> bad ==> heap_down_at s i)

let almost_down_to_full_heap #t {| total_order t |} (s:Seq.seq t) (bad:nat{bad < Seq.length s})
  : Lemma (requires almost_heap_sift_down s bad /\ heap_down_at s bad)
          (ensures is_heap s)
  = // When heap_down_at bad holds, the only possible heap_up_at violations are at children of bad.
    // But heap_down_at bad says s[bad] <= s[children], which combined with heap_up_at definition
    // (parent <= node) gives us heap_up_at for children of bad.
    // So all heap_down_at and heap_up_at hold, meaning is_heap s.
    ()

// Helper for sift_down_swap_heap_up_at: case i = child
let sift_down_swap_heap_up_at_child #t {| total_order t |}
  (s:Seq.seq t) (parent:nat{parent < Seq.length s}) (child:nat{child < Seq.length s /\ parent <> child})
  (i:nat{i < Seq.length s /\ i = child})
  : Lemma (requires almost_heap_sift_down s parent /\
                    (child = left_idx parent \/ child = right_idx parent) /\
                    Seq.index s child <? Seq.index s parent /\
                    (i = 0 \/ parent_idx i <> child))
          (ensures heap_up_at (swap_seq s parent child) i)
  = // i = child means parent_idx i = parent_idx child = parent
    // heap_up_at s' i means s'[parent] <=? s'[i]
    // s'[parent] = s[child] (from swap), s'[i] = s'[child] = s[parent] (from swap)
    // Need: s[child] <=? s[parent] - true from precondition (child <? parent implies child <=? parent)
    swap_length s parent child;
    swap_index_i s parent child;
    swap_index_j s parent child;
    lt_implies_le (Seq.index s child) (Seq.index s parent)

// Helper for sift_down_swap_heap_up_at: case i = parent
let sift_down_swap_heap_up_at_parent #t {| total_order t |}
  (s:Seq.seq t) (parent:nat{parent < Seq.length s}) (child:nat{child < Seq.length s /\ parent <> child})
  (i:nat{i < Seq.length s /\ i = parent /\ i > 0})
  : Lemma (requires almost_heap_sift_down s parent /\
                    (child = left_idx parent \/ child = right_idx parent) /\
                    Seq.index s child <? Seq.index s parent /\
                    (parent > 0 ==> Seq.index s (parent_idx parent) <=? Seq.index s child))
          (ensures heap_up_at (swap_seq s parent child) i)
  = // i = parent, so parent_idx i = parent_idx parent = grandparent
    // heap_up_at s' i means s'[gp] <=? s'[parent]
    // s'[gp] = s[gp] (gp <> parent and gp <> child since gp < parent < child)
    // s'[parent] = s[child] (from swap)
    // Need: s[gp] <=? s[child] - this is the precondition
    let gp = parent_idx parent in
    swap_length s parent child;
    swap_index_j s parent child; // s'[parent] = s[child]
    swap_index_other s parent child gp // s'[gp] = s[gp]

// Helper for sift_down_swap_heap_up_at: case parent_idx i = parent
// In this case, i is a sibling of child (the other child of parent)
#push-options "--fuel 1 --ifuel 1"
let sift_down_swap_heap_up_at_gchild #t {| total_order t |}
  (s:Seq.seq t) (parent:nat{parent < Seq.length s}) (child:nat{child < Seq.length s /\ parent <> child})
  (i:nat{i < Seq.length s /\ i <> 0 /\ i <> child /\ i <> parent /\ parent_idx i = parent})
  : Lemma (requires almost_heap_sift_down s parent /\
                    (child = left_idx parent \/ child = right_idx parent) /\
                    Seq.index s child <? Seq.index s parent /\
                    (left_idx parent < Seq.length s /\ left_idx parent <> child ==> 
                      Seq.index s child <=? Seq.index s (left_idx parent)) /\
                    (right_idx parent < Seq.length s /\ right_idx parent <> child ==> 
                      Seq.index s child <=? Seq.index s (right_idx parent)) /\
                    (parent_idx i <> child))
          (ensures heap_up_at (swap_seq s parent child) i)
  = // parent_idx i = parent, so i is a child of parent
    // i <> child, so i is the other child of parent (sibling of child)
    // heap_up_at s' i means s'[parent] <=? s'[i]
    // s'[parent] = s[child] (from swap), s'[i] = s[i] (since i <> parent and i <> child)
    // Need: s[child] <=? s[i]
    swap_length s parent child;
    swap_index_j s parent child; // s'[parent] = s[child]
    swap_index_other s parent child i; // s'[i] = s[i]
    // Now we need to show s[child] <=? s[i]
    // Since parent_idx i = parent and i > 0, i is a child of parent
    bad_is_child_of_parent i; // gives: left_idx parent = i \/ right_idx parent = i
    if i = left_idx parent then ()
    else ()  // i = right_idx parent
#pop-options

// Helper for sift_down_swap_heap_up_at: case i is elsewhere (not child, not parent, parent_idx i <> parent)
let sift_down_swap_heap_up_at_other #t {| total_order t |}
  (s:Seq.seq t) (parent:nat{parent < Seq.length s}) (child:nat{child < Seq.length s /\ parent <> child})
  (i:nat{i < Seq.length s /\ i <> 0 /\ i <> child /\ i <> parent /\ parent_idx i <> parent})
  : Lemma (requires almost_heap_sift_down s parent /\
                    (child = left_idx parent \/ child = right_idx parent) /\
                    Seq.index s child <? Seq.index s parent /\
                    (parent_idx i <> child))
          (ensures heap_up_at (swap_seq s parent child) i)
  = // i is not child, not parent, parent_idx i <> parent
    // heap_up_at s' i means s'[parent_idx i] <=? s'[i]
    // s'[i] = s[i] (since i <> parent, i <> child)
    // s'[parent_idx i] = s[parent_idx i] (since parent_idx i <> parent, parent_idx i <> child)
    // Need: s[parent_idx i] <=? s[i]
    // From almost_heap_sift_down: heap_up_at s i holds if parent_idx i <> parent
    // Actually: we need (i = 0 \/ parent_idx i <> parent) for heap_up_at
    // Here i <> 0 and parent_idx i <> parent, so from almost_heap_sift_down, heap_up_at s i holds
    let pi = parent_idx i in
    swap_length s parent child;
    swap_index_other s parent child i;
    swap_index_other s parent child pi

// Helper for sift_down_swap_lemma: heap_up_at after swap
#push-options "--fuel 1 --ifuel 1"
let sift_down_swap_heap_up_at #t {| total_order t |}
  (s:Seq.seq t) (parent:nat{parent < Seq.length s}) (child:nat{child < Seq.length s /\ parent <> child})
  (i:nat{i < Seq.length s})
  : Lemma (requires almost_heap_sift_down s parent /\
                    (child = left_idx parent \/ child = right_idx parent) /\
                    Seq.index s child <? Seq.index s parent /\
                    (left_idx parent < Seq.length s /\ left_idx parent <> child ==> 
                      Seq.index s child <=? Seq.index s (left_idx parent)) /\
                    (right_idx parent < Seq.length s /\ right_idx parent <> child ==> 
                      Seq.index s child <=? Seq.index s (right_idx parent)) /\
                    (parent > 0 ==> Seq.index s (parent_idx parent) <=? Seq.index s child) /\
                    (i = 0 \/ parent_idx i <> child))
          (ensures heap_up_at (swap_seq s parent child) i)
  = if i = 0 then ()
    else if i = child then sift_down_swap_heap_up_at_child s parent child i
    else if i = parent then (
      if parent > 0 then sift_down_swap_heap_up_at_parent s parent child i
    )
    else if parent_idx i = parent then sift_down_swap_heap_up_at_gchild s parent child i
    else sift_down_swap_heap_up_at_other s parent child i
#pop-options

// Helper for sift_down_swap_lemma: heap_down_at after swap
#push-options "--fuel 1 --ifuel 1"
let sift_down_swap_heap_down_at #t {| total_order t |}
  (s:Seq.seq t) (parent:nat{parent < Seq.length s}) (child:nat{child < Seq.length s /\ parent <> child})
  (i:nat{i < Seq.length s})
  : Lemma (requires almost_heap_sift_down s parent /\
                    (child = left_idx parent \/ child = right_idx parent) /\
                    Seq.index s child <? Seq.index s parent /\
                    (left_idx parent < Seq.length s /\ left_idx parent <> child ==> 
                      Seq.index s child <=? Seq.index s (left_idx parent)) /\
                    (right_idx parent < Seq.length s /\ right_idx parent <> child ==> 
                      Seq.index s child <=? Seq.index s (right_idx parent)) /\
                    (parent > 0 ==> Seq.index s (parent_idx parent) <=? Seq.index s child) /\
                    i <> child)
          (ensures heap_down_at (swap_seq s parent child) i)
  = assert (child > 0);
    let s' = swap_seq s parent child in
    let v = Seq.index s child in
    let u = Seq.index s parent in
    swap_length s parent child;
    swap_index_i s parent child;
    swap_index_j s parent child;
    lt_implies_le v u;
    
    if i = parent then ()
    else (
      let li = left_idx i in
      let ri = right_idx i in
      // Prove li <> child
      // child = left_idx parent or child = right_idx parent
      // If li = child = left_idx parent, then i = parent (by injectivity of left_idx)
      // If li = child = right_idx parent, then left_idx i = right_idx parent which is impossible
      // So li <> child
      (if child = left_idx parent then
         (if li = child then (left_idx_inj parent child; left_idx_inj i child))  // forces parent_idx child = parent, so i = parent, contradiction
       else
         (if li = child then left_neq_right i parent));  // li = left, child = right, impossible
      assert (li <> child);
      
      // Similarly ri <> child
      (if child = left_idx parent then
         (if ri = child then left_neq_right parent i)  // ri = right, child = left, impossible
       else
         (if ri = child then (right_idx_inj parent child; right_idx_inj i child)));  // forces parent_idx child = parent, so i = parent, contradiction
      assert (ri <> child);
      
      if li < Seq.length s then (
        if li = parent then (
          // i is grandparent. Need s'[i] <= s'[li] = v
          // s'[i] = s[i], s'[li] = v
          // From precondition: parent > 0 ==> s[gp] <= s[child] = v
          // li = parent means left_idx i = parent, so i = parent_idx parent = gp
          swap_index_other s parent child i;
          left_idx_inj i parent;
          assert (parent_idx parent = i);
          ()
        )
        else (
          // li <> parent, li <> child
          swap_index_other s parent child i;
          swap_index_other s parent child li;
          ()
        )
      );
      if ri < Seq.length s then (
        if ri = parent then (
          swap_index_other s parent child i;
          right_idx_inj i parent;
          assert (parent_idx parent = i);
          ()
        )
        else (
          swap_index_other s parent child i;
          swap_index_other s parent child ri;
          ()
        )
      )
    )
#pop-options

// Main lemma: after swapping parent with smaller child during sift_down, 
// the almost_heap_sift_down invariant shifts to the child
let sift_down_swap_lemma #t {| total_order t |} 
  (s:Seq.seq t) (parent:nat{parent < Seq.length s}) (child:nat{child < Seq.length s})
  : Lemma (requires almost_heap_sift_down s parent /\
                    (child = left_idx parent \/ child = right_idx parent) /\
                    Seq.index s child <? Seq.index s parent /\
                    (left_idx parent < Seq.length s /\ left_idx parent <> child ==> 
                      Seq.index s child <=? Seq.index s (left_idx parent)) /\
                    (right_idx parent < Seq.length s /\ right_idx parent <> child ==> 
                      Seq.index s child <=? Seq.index s (right_idx parent)) /\
                    (parent > 0 ==> Seq.index s (parent_idx parent) <=? Seq.index s child))
          (ensures almost_heap_sift_down (swap_seq s parent child) child)
  = let s' = swap_seq s parent child in
    swap_length s parent child;
    
    // Prove part 1: heap_up_at for all i where (i=0 or parent_idx i <> child)
    let aux1 (i:nat{i < Seq.length s' /\ (i = 0 \/ parent_idx i <> child)})
      : Lemma (heap_up_at s' i)
      = sift_down_swap_heap_up_at s parent child i
    in
    FStar.Classical.forall_intro aux1;
    
    // Prove part 2: heap_down_at for all i where i <> child
    let aux2 (i:nat{i < Seq.length s' /\ i <> child})
      : Lemma (heap_down_at s' i)
      = sift_down_swap_heap_down_at s parent child i
    in
    FStar.Classical.forall_intro aux2

// Helper: grandparent property after swap
// After swapping parent with child, the value at new grandparent (=parent) is s[child].
// This value satisfies heap_down_at in the original sequence.
let grandparent_after_swap #t {| total_order t |} 
  (s:Seq.seq t) (parent:nat{parent < Seq.length s}) (child:nat{child < Seq.length s})
  : Lemma (requires almost_heap_sift_down s parent /\
                    (child = left_idx parent \/ child = right_idx parent) /\
                    parent <> child)
          (ensures (left_idx child < Seq.length s ==> 
                     Seq.index s child <=? Seq.index s (left_idx child)) /\
                   (right_idx child < Seq.length s ==> 
                     Seq.index s child <=? Seq.index s (right_idx child)))
  = // From almost_heap_sift_down s parent: heap_down_at s child (since child <> parent)
    // heap_down_at s child means: s[child] <=? s[left_idx child] and s[child] <=? s[right_idx child]
    ()

#restart-solver
#push-options "--fuel 1 --ifuel 1 --z3rlimit_factor 4"
fn rec sift_down (#t:eqtype) {| total_order t |} (#c:Type0) {| indexable c t |} (a:c) (idx:SZ.t) (len:SZ.t)
  (#s:erased (Seq.seq t){SZ.v idx < Seq.length s /\ SZ.v len == Seq.length s})
  (#q:erased (Seq.seq t))
  requires range a 0 Seq.empty q s
  requires pure (almost_heap_sift_down s (SZ.v idx) /\
                                 (SZ.v idx > 0 ==> 
                                   (left_idx (SZ.v idx) < SZ.v len ==> 
                                     Seq.index s (parent_idx (SZ.v idx)) <=? Seq.index s (left_idx (SZ.v idx))) /\
                                   (right_idx (SZ.v idx) < SZ.v len ==> 
                                     Seq.index s (parent_idx (SZ.v idx)) <=? Seq.index s (right_idx (SZ.v idx)))))
  ensures exists* s'. range a 0 Seq.empty q s' ** pure (Seq.length s' == Seq.length s /\ is_heap s' /\
                                              (forall (y:t). count y s' == count y s))
  decreases (SZ.v len - SZ.v idx)
{
  // idx >= len / 2 iff left_idx idx >= len, but it cannot overflow
  if (SZ.gte idx (SZ.div len 2sz)) {
    // Leaf node - heap_down_at is trivially satisfied
    almost_down_to_full_heap s (SZ.v idx);
    ()
  } else {
    // left < len, so neither index overflows
    SZ.fits_lte (2 * SZ.v idx) (SZ.v len);
    SZ.fits_lte (2 * SZ.v idx + 1) (SZ.v len);
    SZ.fits_lte (2 * SZ.v idx + 2) (SZ.v len);
    let left : SZ.t = SZ.add (SZ.mul 2sz idx) 1sz;
    assert (pure (SZ.v left == left_idx (SZ.v idx)));
    let right : SZ.t = SZ.add left 1sz;
    assert (pure (SZ.v right == right_idx (SZ.v idx)));
    let current_val = range_read a idx;
    let left_val = range_read a left;
    
    if (SZ.lt right len) {
      // Two children
      let right_val = range_read a right;
      if (left_val <=? right_val) {
        if (left_val <? current_val) {
          // left = left_idx idx, left is smallest child and smaller than current
          assert (pure (SZ.v left == left_idx (SZ.v idx)));
          assert (pure (SZ.v right == right_idx (SZ.v idx)));
          // Preconditions of sift_down_swap_lemma:
          assert (pure (Seq.index s (SZ.v left) <? Seq.index s (SZ.v idx)));
          assert (pure (Seq.index s (SZ.v left) <=? Seq.index s (SZ.v right)));
          // Grandparent precondition: from function precondition if idx > 0, vacuous if idx = 0
          sift_down_swap_lemma s (SZ.v idx) (SZ.v left);
          // Establish grandparent precondition for recursive call
          grandparent_after_swap s (SZ.v idx) (SZ.v left);
          swap a idx left;
          // Swap preserves counts
          swap_preserves_counts s (SZ.v idx) (SZ.v left);
          sift_down a left len #(swap_seq s (SZ.v idx) (SZ.v left)) #q
        } else {
          // !(left_val < current) means current <= left_val by total order
          not_lt_implies_ge left_val current_val;
          // Now we know current_val <=? left_val
          // And left_val <=? right_val (from the if condition)
          // By transitivity: current_val <=? right_val
          le_le_trans current_val left_val right_val;
          // heap_down_at holds: current_val <=? left_val and current_val <=? right_val
          almost_down_to_full_heap s (SZ.v idx);
          ()
        }
      } else {
        if (right_val <? current_val) {
          // right = right_idx idx, right is smallest child and smaller than current
          assert (pure (SZ.v left == left_idx (SZ.v idx)));
          assert (pure (SZ.v right == right_idx (SZ.v idx)));
          // right is smaller, so establish: right <=? left
          // !(left <=? right) means right <? left, so right <=? left
          not_le_implies_lt left_val right_val;
          lt_implies_le right_val left_val;
          // Key assertions to help SMT prove preconditions for sift_down_swap_lemma
          assert (pure (Seq.index s (SZ.v right) <? Seq.index s (SZ.v idx)));
          assert (pure (Seq.index s (SZ.v right) <=? Seq.index s (SZ.v left)));
          sift_down_swap_lemma s (SZ.v idx) (SZ.v right);
          grandparent_after_swap s (SZ.v idx) (SZ.v right);
          swap a idx right;
          // Swap preserves counts
          swap_preserves_counts s (SZ.v idx) (SZ.v right);
          sift_down a right len #(swap_seq s (SZ.v idx) (SZ.v right)) #q
        } else {
          // !(right_val < current) means current <= right_val
          not_lt_implies_ge right_val current_val;
          // !(left_val <= right_val) means right_val < left_val
          not_le_implies_lt left_val right_val;
          // Now: current_val <=? right_val and right_val <? left_val
          // By transitivity: current_val <? left_val, hence current_val <=? left_val
          le_lt_trans current_val right_val left_val;
          lt_implies_le current_val left_val;
          almost_down_to_full_heap s (SZ.v idx);
          ()
        }
      }
    } else {
      // Only left child
      if (left_val <? current_val) {
        assert (pure (SZ.v left == left_idx (SZ.v idx)));
        // No right child, so "smallest child" condition is vacuously satisfied
        sift_down_swap_lemma s (SZ.v idx) (SZ.v left);
        grandparent_after_swap s (SZ.v idx) (SZ.v left);
        swap a idx left;
        // Swap preserves counts
        swap_preserves_counts s (SZ.v idx) (SZ.v left);
        sift_down a left len #(swap_seq s (SZ.v idx) (SZ.v left)) #q
      } else {
        // !(left_val < current) means current <= left_val
        not_lt_implies_ge left_val current_val;
        almost_down_to_full_heap s (SZ.v idx);
        ()
      }
    }
  }
}
#pop-options

// After setting root to last element and popping, we get almost_heap_sift_down at 0
#push-options "--z3rlimit 40 --fuel 1 --ifuel 1"
let extract_almost_heap #t {| total_order t |} (s:Seq.seq t) (v:t)
  : Lemma (requires is_heap s /\ Seq.length s > 1)
          (ensures almost_heap_sift_down (Seq.slice (Seq.upd s 0 v) 0 (Seq.length s - 1)) 0)
  = let s1 = Seq.upd s 0 v in
    let s' = Seq.slice s1 0 (Seq.length s - 1) in
    // s' has length = len s - 1 > 0
    // s'[0] = v (the new root value)
    // s'[i] = s[i] for 0 < i < len s - 1
    
    // Need to show almost_heap_sift_down s' 0:
    // 1. forall i. i < len s' /\ (i = 0 \/ parent_idx i <> 0) ==> heap_up_at s' i
    //    - i = 0: heap_up_at trivially holds
    //    - parent_idx i <> 0 means i > 2 (grandchildren+). For these, heap_up_at involves
    //      s'[parent i] and s'[i]. Since parent i > 0 and i < len s', these values are
    //      unchanged from original s, so heap_up_at preserved.
    //
    // 2. forall i. i < len s' /\ i <> 0 ==> heap_down_at s' i
    //    - For i > 0: s'[i] = s[i], and children of i (if they exist in s') are also
    //      unchanged from s. Original heap had heap_down_at s i, so heap_down_at s' i holds.
    //      (We need children to exist in s' which requires 2i+1 < len s - 1)
    
    // The proof should go through by SMT
    ()
#pop-options

// Lemma: count after removing one element (for extract_min)
// After: set s[0] to s[n-1], then slice to 0..(n-1)
// This removes s[0] and keeps s[1..n-1], with s[n-1] moved to position 0
// Net effect: one copy of s[0] is removed, one copy of s[n-1] is removed and added back at position 0
// So count of s[0] decreases by 1, count of s[n-1] stays same, other counts stay same
let extract_count_lemma (#t:eqtype) (s:Seq.seq t{Seq.length s > 1})
  : Lemma (let v = Seq.index s (Seq.length s - 1) in
           let s' = Seq.slice (Seq.upd s 0 v) 0 (Seq.length s - 1) in
           let x = Seq.index s 0 in
           count x s' == count x s - 1 /\
           (forall (y:t). y =!= x ==> count y s' == count y s))
  = let n = Seq.length s in
    let v = Seq.index s (n - 1) in
    let s1 = Seq.upd s 0 v in
    let s' = Seq.slice s1 0 (n - 1) in
    let x = Seq.index s 0 in
    // s' = [v, s[1], s[2], ..., s[n-2]]
    // s  = [x, s[1], s[2], ..., s[n-2], v]
    // count y s' = (y=v?1:0) + sum_{i=1}^{n-2} (y=s[i]?1:0)
    // count y s  = (y=x?1:0) + sum_{i=1}^{n-2} (y=s[i]?1:0) + (y=v?1:0)
    // 
    // If y = x and x <> v:
    //   count x s' = 0 + sum_{i=1}^{n-2} (x=s[i]?1:0) = sum
    //   count x s  = 1 + sum + 0 = 1 + sum
    //   So count x s' = count x s - 1 ✓
    //
    // If y = x and x = v:
    //   count x s' = 1 + sum
    //   count x s  = 1 + sum + 1 = 2 + sum
    //   So count x s' = count x s - 1 ✓
    //
    // If y <> x and y = v:
    //   count v s' = 1 + sum_{i=1}^{n-2} (v=s[i]?1:0)
    //   count v s  = 0 + sum + 1 = 1 + sum
    //   So count v s' = count v s ✓
    //
    // If y <> x and y <> v:
    //   count y s' = 0 + sum
    //   count y s  = 0 + sum + 0 = sum
    //   So count y s' = count y s ✓
    SeqP.lemma_count_slice s 1;
    SeqP.lemma_count_slice s (n - 1);
    ()

// Lemma: if s1 extends s0 with x, and s2 is a permutation of s1 (same counts),
// then s2 also extends s0 with x
let extends_permutation (#t:eqtype) (s0 s1 s2:Seq.seq t) (x:t)
  : Lemma (requires extends s0 s1 x /\ (forall (y:t). count y s2 == count y s1))
          (ensures extends s0 s2 x)
  = ()

/// Focus on the first n elements
ghost
fn focus_prefix (#t:Type0) (#c:Type0) {| indexable c t |} (a:c) (n:nat)
  (#s:Seq.seq t { n <= Seq.length s })
  requires a |-> s
  ensures range a 0 Seq.empty (Seq.slice s n (Seq.length s)) (Seq.slice s 0 n)
{
  range_intro a;
  refocus a 0 Seq.empty (Seq.slice s n (Seq.length s)) (Seq.slice s 0 n)
}

ghost
fn unfocus_prefix (#t:Type0) (#c:Type0) {| indexable c t |} (a:c)
  (#q #s:Seq.seq t)
  requires range a 0 Seq.empty q s
  ensures a |-> Seq.append s q
{
  refocus a 0 Seq.empty Seq.empty (Seq.append s q);
  range_elim a
}

let slice_append (#t:Type) (s q:Seq.seq t)
  : Lemma (Seq.slice (Seq.append s q) 0 (Seq.length s) == s /\
           Seq.slice (Seq.append s q) (Seq.length s) (Seq.length (Seq.append s q)) == q)
  = Seq.append_slices s q;
    assert (Seq.equal (Seq.slice (Seq.append s q) 0 (Seq.length s)) s);
    assert (Seq.equal (Seq.slice (Seq.append s q) (Seq.length s) (Seq.length (Seq.append s q))) q)

// The contents after sift_up has turned the first n elements into s1
let push_contents (#t:eqtype) {| total_order t |} (s:Seq.seq t) (n:pos { n <= Seq.length s }) (s1:Seq.seq t)
  : Lemma
    (requires Seq.length s1 == n /\ is_heap s1 /\
              (forall (y:t). count y s1 == count y (Seq.slice s 0 n)))
    (ensures (
      let s' = Seq.append s1 (Seq.slice s n (Seq.length s)) in
      Seq.length s' == Seq.length s /\
      is_heap (Seq.slice s' 0 n) /\
      extends (Seq.slice s 0 (n - 1)) (Seq.slice s' 0 n) (Seq.index s (n - 1)) /\
      Seq.slice s' n (Seq.length s') == Seq.slice s n (Seq.length s)))
  = let h = Seq.slice s 0 (n - 1) in
    let x = Seq.index s (n - 1) in
    assert (Seq.equal (Seq.slice s 0 n) (Seq.snoc h x));
    snoc_extends h x;
    extends_permutation h (Seq.snoc h x) s1 x;
    slice_append s1 (Seq.slice s n (Seq.length s))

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
{
  let h : erased (Seq.seq t) = Seq.slice s 0 (SZ.v n - 1);
  let x : erased t = Seq.index s (SZ.v n - 1);
  assert pure (Seq.equal (Seq.slice s 0 (SZ.v n)) (Seq.snoc h x));
  snoc_almost_heap h x;
  focus_prefix a (SZ.v n);
  sift_up a (SZ.sub n 1sz);
  with s1. assert (range a 0 Seq.empty (Seq.slice s (SZ.v n) (Seq.length s)) s1);
  push_contents s (SZ.v n) s1;
  unfocus_prefix a
}

// The contents after swapping the first of n elements with the last
let pop_swapped (#t:Type) (s:Seq.seq t) (n:nat { 1 < n /\ n <= Seq.length s }) : Seq.seq t =
  Seq.upd (Seq.upd s 0 (Seq.index s (n - 1))) (n - 1) (Seq.index s 0)

let pop_swapped_rest (#t:Type) (s:Seq.seq t) (n:nat { 1 < n /\ n <= Seq.length s }) (s2:Seq.seq t { Seq.length s2 == n - 1 })
  : Lemma (
      let s1 = pop_swapped s n in
      let s' = Seq.append s2 (Seq.slice s1 (n - 1) (Seq.length s1)) in
      Seq.length s' == Seq.length s /\
      Seq.index s' (n - 1) == Seq.index s 0 /\
      Seq.slice s' n (Seq.length s') == Seq.slice s n (Seq.length s))
  = let s1 = pop_swapped s n in
    let s' = Seq.append s2 (Seq.slice s1 (n - 1) (Seq.length s1)) in
    assert (Seq.equal (Seq.slice s' n (Seq.length s')) (Seq.slice s n (Seq.length s)))

let pop_swapped_heap (#t:eqtype) {| total_order t |} (s:Seq.seq t) (n:nat { 1 < n /\ n <= Seq.length s })
  : Lemma
    (requires is_heap (Seq.slice s 0 n))
    (ensures (
      let h = Seq.slice s 0 n in
      let h1 = Seq.slice (pop_swapped s n) 0 (n - 1) in
      almost_heap_sift_down h1 0 /\
      (forall (y:t). count y h == count y h1 + (if y = Seq.index s 0 then 1 else 0))))
  = let h = Seq.slice s 0 n in
    let last = Seq.index s (n - 1) in
    assert (Seq.equal (Seq.slice (pop_swapped s n) 0 (n - 1))
                      (Seq.slice (Seq.upd h 0 last) 0 (n - 1)));
    extract_almost_heap h last;
    extract_count_lemma h

// If s has one more x than s1, and s2 is a permutation of s1, then s extends s2.
// Separate from pop_contents to keep the heap quantifiers out of this proof.
let extends_of_counts (#t:eqtype) (s2 s1 s:Seq.seq t) (x:t)
  : Lemma (requires (forall (y:t). count y s2 == count y s1) /\
                    (forall (y:t). count y s == count y s1 + (if y = x then 1 else 0)))
          (ensures extends s2 s x)
  = ()

// and after sift_down has turned the first n-1 of these into s2
let pop_contents (#t:eqtype) {| total_order t |} (s:Seq.seq t) (n:nat { 1 < n /\ n <= Seq.length s }) (s2:Seq.seq t)
  : Lemma
    (requires is_heap (Seq.slice s 0 n) /\
              Seq.length s2 == n - 1 /\ is_heap s2 /\
              (forall (y:t). count y s2 == count y (Seq.slice (pop_swapped s n) 0 (n - 1))))
    (ensures (
      let s1 = pop_swapped s n in
      let s' = Seq.append s2 (Seq.slice s1 (n - 1) (Seq.length s1)) in
      Seq.length s' == Seq.length s /\
      is_heap (Seq.slice s' 0 (n - 1)) /\
      extends (Seq.slice s' 0 (n - 1)) (Seq.slice s 0 n) (Seq.index s 0) /\
      Seq.index s' (n - 1) == Seq.index s 0 /\
      Seq.slice s' n (Seq.length s') == Seq.slice s n (Seq.length s)))
  = let s1 = pop_swapped s n in
    let q = Seq.slice s1 (n - 1) (Seq.length s1) in
    slice_append s2 q;
    pop_swapped_heap s n;
    extends_of_counts s2 (Seq.slice s1 0 (n - 1)) (Seq.slice s 0 n) (Seq.index s 0);
    pop_swapped_rest s n s2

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
{
  let h : erased (Seq.seq t) = Seq.slice s 0 (SZ.v n);
  let x = read a 0sz;
  heap_root_is_minimum h;
  if (n = 1sz) {
    x
  } else {
    let last_idx = SZ.sub n 1sz;
    let last = read a last_idx;
    write a 0sz last;
    write a last_idx x;
    pop_swapped_heap s (SZ.v n);
    focus_prefix a (SZ.v n - 1);
    sift_down a 0sz last_idx;
    with q s2. assert (range a 0 Seq.empty q s2);
    pop_contents s (SZ.v n) s2;
    unfocus_prefix a;
    x
  }
}
