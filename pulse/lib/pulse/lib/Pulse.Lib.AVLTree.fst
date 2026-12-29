(*
   Copyright 2021 Microsoft Research

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

   Author: Sheera Shamsu
*)
//Pulse AVL tree implementation. Inspired from Steel. The FStar spec file is adopted from Steel
//----------------------------------------------------------------------------------------------------------
module Pulse.Lib.AVLTree
#lang-pulse
open Pulse.Lib.Pervasives

open Pulse.Lib.TotalOrder
open FStar.Order

module T = Pulse.Lib.Spec.AVLTree

module Box = Pulse.Lib.Box
open Pulse.Lib.Box { box, (:=), (!) }

noeq
type node (t:Type0) = {
    data : t;
    bal : T.balance;
    left : tree_t t;
    right : tree_t t;
}

and node_ptr (t:Type0) = box (node t)

//A nullable pointer to a node
and tree_t (t:Type0) = option (node_ptr t)

let rec tree_repr (#t:Type0) ([@@@mkey] ct:tree_t t) (ft:T.tree t)
  : Tot slprop (decreases ft)
= match ft with
  | T.Leaf -> pure (ct == None)
  | T.Node data left' right' ->
    exists* (p:node_ptr t) (lct:tree_t t) (rct:tree_t t).
      pure (ct == Some p) **
      (p |-> { data; bal = T.balance_of left' right'; left = lct; right = rct }) **
      tree_repr lct left' **
      tree_repr rct right'


ghost
fn elim_is_tree_leaf (#t:Type0) (x:tree_t t)
  requires tree_repr x T.Leaf
  ensures pure (x == None)
{
   unfold (tree_repr x T.Leaf) 
}



ghost
fn intro_is_tree_leaf (#t:Type0) (x:tree_t t) 
  requires pure (x == None)
  ensures tree_repr x T.Leaf
{
  fold (tree_repr x T.Leaf); 
}



ghost
fn elim_is_tree_node (#t:Type0) (ct:tree_t t) (data:t) (ltree:T.tree t) (rtree:T.tree t)
  requires tree_repr ct (T.Node data ltree rtree)
  ensures (
  exists* (p:node_ptr t) (lct:tree_t t) (rct:tree_t t).
    pure (ct == Some p) **
    (p |-> { data; bal = T.balance_of ltree rtree; left = lct; right = rct }) **
    tree_repr lct ltree **
    tree_repr rct rtree
)
{
  unfold tree_repr
}


module G = FStar.Ghost


ghost
fn intro_is_tree_node (#t:Type0) (ct:tree_t t) (v:node_ptr t) (#node:node t) (#ltree:T.tree t) (#rtree:T.tree t)
requires
  (v |-> node) **
  tree_repr node.left ltree **
  tree_repr node.right rtree **
  pure (ct == Some v /\ node.bal == T.balance_of ltree rtree)
ensures
  tree_repr ct (T.Node node.data ltree rtree)
{
  fold (tree_repr ct (T.Node node.data ltree rtree))
}


[@@no_mkeys] // internal only
let is_tree_cases #t (x : option (box (node t))) (ft : T.tree t)
= match x with
  | None -> pure (ft == T.Leaf)
  | Some v -> 
    exists* (n:node t) (ltree:T.tree t) (rtree:T.tree t).
      (v |-> n) **
      pure (ft == T.Node n.data ltree rtree /\ n.bal == T.balance_of ltree rtree) **
      tree_repr n.left ltree **
      tree_repr n.right rtree

ghost
fn cases_of_is_tree #t (x:tree_t t) (ft:T.tree t)
  requires tree_repr x ft
  ensures  is_tree_cases x ft
{
  match ft {
    T.Leaf -> {
      unfold (tree_repr x T.Leaf);
      fold (is_tree_cases None ft);
      rewrite is_tree_cases None ft as is_tree_cases x ft;
    }
    T.Node data ltree rtree -> {
      unfold (tree_repr x (T.Node data ltree rtree));
      with p lct rct. _;
      with n. assert p |-> n;
      with l'. rewrite tree_repr lct l' as tree_repr n.left l';
      with r'. rewrite tree_repr rct r' as tree_repr n.right r';
      fold (is_tree_cases (Some p) ft);
      rewrite (is_tree_cases (Some p) ft) as is_tree_cases x ft;
    }
  }
}



 
ghost
fn is_tree_case_none (#t:Type) (x:tree_t t) (#l:T.tree t)
  preserves tree_repr x l
  requires pure (x == None)
  ensures pure (l == T.Leaf)
{
  rewrite each x as None;
  cases_of_is_tree None l;
  unfold is_tree_cases;
  intro_is_tree_leaf x;
  ()
}



 
ghost
fn is_tree_case_some (#t:Type) (x:tree_t t) (v:node_ptr t) (#ft:T.tree t) 
  requires tree_repr x ft
  requires pure (x == Some v)
ensures
   exists* (node:node t) (ltree:T.tree t) (rtree:T.tree t).
    (v |-> node) **
    tree_repr node.left ltree **
    tree_repr node.right rtree **
    pure (ft == T.Node node.data ltree rtree /\ node.bal == T.balance_of ltree rtree)
  
{
  rewrite each x as Some v;
  cases_of_is_tree (Some v) ft;
  unfold is_tree_cases;
}


///////////////////////////////////////////////////////////////////////////////

 
fn rec height_repr (#t:Type0) (x:tree_t t)
  preserves tree_repr x 'l
  returns n:nat
  ensures pure (n == T.height 'l)
  decreases (T.height 'l)
{
   match x {
    None -> {
       is_tree_case_none None;
       rewrite tree_repr None 'l as tree_repr x 'l;
       0
    }
    Some vl -> {
      is_tree_case_some (Some vl) vl;
      let node = !vl;
      match node.bal {
        T.LeftHigh -> {
          let h = height_repr node.left;
          intro_is_tree_node x vl;
          (h + 1)
        }
        _ -> {
          let h = height_repr node.right;
          intro_is_tree_node x vl;
          (h + 1)
        }
      }
    }
  }
}



fn is_empty_repr (#t:Type) (x:tree_t t) (#ft:G.erased(T.tree t))
  preserves tree_repr x ft
  returns b:bool
  ensures pure (b <==> (T.is_empty ft))
{
  match x {
    None -> {
      is_tree_case_none None;
      rewrite tree_repr None ft as tree_repr x ft;
      true
    }
    Some vl -> {
      is_tree_case_some (Some vl) vl;
      intro_is_tree_node x vl;
      false
    }
  }
}


inline_for_extraction
let null_tree_t (t:Type0) : tree_t t = None



fn create_repr (t:Type0) ()
  returns x:tree_t t
  ensures tree_repr x T.Leaf
{
  let tree = null_tree_t t;
  intro_is_tree_leaf tree;
  tree
}


fn singleton (#t:Type0) (v:t)
  returns y:tree_t t
  ensures tree_repr y (T.Node v T.Leaf T.Leaf)
{
  let left = create_repr t ();
  let right = create_repr t ();
  let y = Box.alloc { data = v; bal = T.Even; left; right };
  intro_is_tree_node (Some y) y;
  Some y
}

fn rec mem_repr (#t:Type0) {| total_order t |} (x:tree_t t) (v: t) (#ft:G.erased (T.tree t))
    preserves tree_repr x ft
    requires pure (T.is_bst ft)
    returns b:bool
    ensures pure (b <==> (T.mem ft v))
    decreases (T.height ft)
{
  match x {
    None -> {
      is_tree_case_none None;
      rewrite tree_repr None ft as tree_repr x ft;
      false
    }
    Some vl -> {
      is_tree_case_some (Some vl) vl;
      let n = !vl;
      T.bst_mem ft v;
      match compare n.data v {
        Eq -> {
          intro_is_tree_node x vl;
          true
        }
        Lt -> {
          let b = mem_repr n.right v;
          intro_is_tree_node x vl;
          b
        }
        Gt -> {
          let b = mem_repr n.left v;
          intro_is_tree_node x vl;
          b
        }
      }
    }
  }
}

ghost
fn is_tree_case_some1 (#t:Type) (x:tree_t t) (v:node_ptr t) (#ft:T.tree t) 
  preserves tree_repr x ft
  requires pure (x == Some v)
  ensures pure (T.Node? ft)
{
  rewrite each x as Some v;
  cases_of_is_tree (Some v) ft;
  unfold is_tree_cases;
  intro_is_tree_node (Some v) v;
  with 't. rewrite tree_repr (Some v) 't as tree_repr x 't;
}

fn get_some_ref (#t:Type) (x:tree_t t)
  requires tree_repr x 'l
  requires pure (T.Node? 'l)
  returns v:node_ptr t
ensures  
  exists* (node:node t) (ltree:T.tree t) (rtree:T.tree t).
    pure (x == Some v) **
    pure ('l == T.Node node.data ltree rtree /\ node.bal == T.balance_of ltree rtree) **
    (v |-> node) **
    tree_repr node.left ltree **
    tree_repr node.right rtree
{
  match x {
    None -> {
      is_tree_case_none None;
      unreachable ()
    }
    Some v -> {
      is_tree_case_some (Some v) v;
      v
    }
  }
}

[@@pulse_unfold] let _left  (t:T.tree 'a{T.Node? t}) = T.Node?.left  t
[@@pulse_unfold] let _right (t:T.tree 'a{T.Node? t}) = T.Node?.right t
[@@pulse_unfold] let _data  (t:T.tree 'a{T.Node? t}) = T.Node?.data  t

fn read_node
  (#a:Type0)
  (tree : tree_t a)
  (#t : erased (T.tree a){T.Node? t})
  requires tree_repr tree t
  (* ^ Some? p should be trivial, but just kick the ball to the caller *)
  returns  res : tree_t a & a & tree_t a & (_:T.balance { Some? tree })
    (* ^ refinement to help with spec well-formedness *)
  ensures (
    let (l, x, r, b) = res in
    (Some?.v tree |-> {left = l; data = x; bal = b; right = r})
    ** tree_repr l (_left t)
    ** tree_repr r (_right t)
    ** pure (x == _data t /\ b == T.balance_of (_left t) (_right t))
  )
{
  let p = get_some_ref tree;
  with node. assert p |-> node;
  let n = !p;
  rewrite p |-> n as Some?.v tree |-> n;
  (n.left, n.data, n.right, n.bal)
}

fn write_node
  (#a:Type0)
  (tree : tree_t a{Some? tree})
  (lp : tree_t a)
  (data : a)
  (rp : tree_t a)
  (bal : T.balance)
  (#lt #rt : erased (T.tree a))
  requires
    (Some?.v tree |-> 'n0) **
    tree_repr lp lt **
    tree_repr rp rt **
    pure (bal == T.balance_of lt rt)
  ensures
    tree_repr tree (T.Node data lt rt)
{
  let n = { data = data; bal; left = lp; right = rp };
  let Some p = tree;
  p := n;
  fold (tree_repr tree (T.Node data lt rt))
}

(* The two halves of a double rotation, from the balance of the node between them *)
let left_half (b:T.balance) : T.balance =
  match b with | T.RightHigh -> T.LeftHigh | _ -> T.Even
let right_half (b:T.balance) : T.balance =
  match b with | T.LeftHigh -> T.RightHigh | _ -> T.Even

(* Rebalances a node whose left subtree is two higher than its right one, and
   returns whether that made the node lower. *)
fn fix_left_high (#t:Type0) (tree:tree_t t)
  (x:t) (zp d:tree_t t { Some? tree })
  (#lt #rt:G.erased (T.tree t))
  requires (Some?.v tree |-> 'n0)
  requires tree_repr zp lt
  requires tree_repr d rt
  requires pure (T.tilted_left T.LeftHigh lt rt)
  returns lower:bool
  ensures tree_repr tree (T.rebalance_avl (T.Node x lt rt))
  ensures pure (T.height (T.rebalance_avl (T.Node x lt rt)) ==
                T.height lt + (if lower then 0 else 1))
{
  T.rebalance_left_high x lt rt;
  let a, z, yp, zbal = read_node zp;
  match zbal {
    T.RightHigh -> {
      let b, y, c, ybal = read_node yp;
      write_node zp a z b (left_half ybal);
      write_node yp c x d (right_half ybal);
      write_node tree zp y yp T.Even;
      true
    }
    T.Even -> {
      write_node zp yp x d T.LeftHigh;
      write_node tree a z zp T.RightHigh;
      false
    }
    T.LeftHigh -> {
      write_node zp yp x d T.Even;
      write_node tree a z zp T.Even;
      true
    }
  }
}

(* The mirror image *)
fn fix_right_high (#t:Type0) (tree:tree_t t)
  (x:t) (a zp:tree_t t { Some? tree })
  (#lt #rt:G.erased (T.tree t))
  requires (Some?.v tree |-> 'n0)
  requires tree_repr a lt
  requires tree_repr zp rt
  requires pure (T.tilted_right T.RightHigh lt rt)
  returns lower:bool
  ensures tree_repr tree (T.rebalance_avl (T.Node x lt rt))
  ensures pure (T.height (T.rebalance_avl (T.Node x lt rt)) ==
                T.height rt + (if lower then 0 else 1))
{
  T.rebalance_right_high x lt rt;
  let yp, z, d, zbal = read_node zp;
  match zbal {
    T.LeftHigh -> {
      let b, y, c, ybal = read_node yp;
      write_node zp c z d (right_half ybal);
      write_node yp a x b (left_half ybal);
      write_node tree yp y zp T.Even;
      true
    }
    T.Even -> {
      write_node zp a x yp T.RightHigh;
      write_node tree zp z d T.LeftHigh;
      false
    }
    T.RightHigh -> {
      write_node zp a x yp T.Even;
      write_node tree zp z d T.Even;
      true
    }
  }
}

(* Stores a node that had balance [bal] before its left subtree grew, or its
   right subtree shrank, by one.  If the left subtree grew, the node grew unless
   the result is true; if the right one shrank, the node shrank if it is true. *)
fn tilt_left (#t:Type0) (tree:tree_t t)
  (bal:T.balance) (l:tree_t t) (x:t) (r:tree_t t { Some? tree })
  (#lt #rt:G.erased (T.tree t))
  requires (Some?.v tree |-> 'n0)
  requires tree_repr l lt
  requires tree_repr r rt
  requires pure (T.tilted_left bal lt rt)
  returns lower:bool
  ensures tree_repr tree (T.rebalance_avl (T.Node x lt rt))
  ensures pure (T.height (T.rebalance_avl (T.Node x lt rt)) ==
                1 + T.max (T.height lt) (T.height rt + 1) - (if lower then 1 else 0))
{
  match bal {
    T.LeftHigh -> { fix_left_high tree x l r }
    T.Even -> { write_node tree l x r T.LeftHigh; false }
    T.RightHigh -> { write_node tree l x r T.Even; true }
  }
}

(* The mirror image *)
fn tilt_right (#t:Type0) (tree:tree_t t)
  (bal:T.balance) (l:tree_t t) (x:t) (r:tree_t t { Some? tree })
  (#lt #rt:G.erased (T.tree t))
  requires (Some?.v tree |-> 'n0)
  requires tree_repr l lt
  requires tree_repr r rt
  requires pure (T.tilted_right bal lt rt)
  returns lower:bool
  ensures tree_repr tree (T.rebalance_avl (T.Node x lt rt))
  ensures pure (T.height (T.rebalance_avl (T.Node x lt rt)) ==
                1 + T.max (T.height lt + 1) (T.height rt) - (if lower then 1 else 0))
{
  match bal {
    T.RightHigh -> { fix_right_high tree x l r }
    T.Even -> { write_node tree l x r T.RightHigh; false }
    T.LeftHigh -> { write_node tree l x r T.Even; true }
  }
}

(* Also returns whether the tree is higher than before *)
fn rec insert_avl_repr (#t:Type0) {| total_order t |} (tree:tree_t t) (key: t)
  (#ft:G.erased (T.tree t))
  requires tree_repr tree ft
  requires pure (T.is_avl ft)
  returns res:(tree_t t & bool)
  ensures (let (y, _) = res in tree_repr y (T.insert_avl ft key))
  ensures pure (T.height (T.insert_avl ft key) == T.height ft + (if snd res then 1 else 0))
  decreases (T.height ft)
{
  match tree {
    None -> {
      is_tree_case_none None;
      elim_is_tree_leaf None;
      let y = singleton key;
      (y, true)
    }
    Some vl -> {
      is_tree_case_some1 (Some vl) vl;
      let l, x, r, bal = read_node tree;
      if (ge (compare x key)) {
        T.insert_avl_proof_aux (_left ft) key x;
        T.balance_step x (_left ft) (_right ft) (T.insert_avl (_left ft) key) (_right ft);
        let l', grew = insert_avl_repr l key;
        if (grew) {
          let lower = tilt_left tree bal l' x r;
          (tree, not lower)
        } else {
          write_node tree l' x r bal;
          (tree, false)
        }
      } else {
        T.insert_avl_proof_aux (_right ft) key x;
        T.balance_step x (_left ft) (_right ft) (_left ft) (T.insert_avl (_right ft) key);
        let r', grew = insert_avl_repr r key;
        if (grew) {
          let lower = tilt_right tree bal l x r';
          (tree, not lower)
        } else {
          write_node tree l x r' bal;
          (tree, false)
        }
      }
    }
  }
}

fn rec tree_max_c (#t:Type0) (tree:tree_t t) (#l:G.erased(T.tree t){T.Node? l})
  preserves tree_repr tree l
  returns y:t
  ensures pure (y == T.tree_max l)
  decreases (T.height l)
{
  match tree {
    None -> {
      is_tree_case_none None;
      unreachable ()
    }
    Some vl -> {
      is_tree_case_some (Some vl) vl;
      let n = !vl;
      match n.right {
        None -> {
          let d = n.data;
          is_tree_case_none n.right;
          intro_is_tree_node tree vl;
          d
        }
        Some vlr -> {
          is_tree_case_some1 n.right vlr;
          let max = tree_max_c n.right;
          intro_is_tree_node tree vl;
          max
        }
      }
      
    }
  }
}

fn rec tree_min_c (#t:Type0) (tree:tree_t t) (#l:G.erased(T.tree t){T.Node? l})
  preserves tree_repr tree l
  returns y:t
  ensures pure (y == T.tree_min l)
  decreases (T.height l)
{
  match tree {
    None -> {
      is_tree_case_none None;
      unreachable ()
    }
    Some vl -> {
      is_tree_case_some (Some vl) vl;
      let n = !vl;
      match n.left {
        None -> {
          let d = n.data;
          is_tree_case_none n.left;
          intro_is_tree_node tree vl;
          d
        }
        Some vll -> {
          is_tree_case_some1 n.left vll;
          let min = tree_min_c n.left;
          intro_is_tree_node tree vl;
          min
        }
      }

    }
  }
}

fn free_node (#t:Type0) (tree:tree_t t { Some? tree })
  requires Some?.v tree |-> 'n
{
  let Some p = tree;
  Box.free p
}

(* Also returns whether the tree is lower than before *)
fn rec delete_avl_repr (#t:Type0) {| total_order t |} (tree:tree_t t) (key: t)
  (#ft:G.erased (T.tree t))
  requires tree_repr tree ft
  requires pure (T.is_avl ft)
  returns res:(tree_t t & bool)
  ensures (let (y, _) = res in tree_repr y (T.delete_avl ft key))
  ensures pure (T.height (T.delete_avl ft key) == T.height ft - (if snd res then 1 else 0))
  decreases (T.height ft)
{
  match tree {
    None -> {
      is_tree_case_none None;
      (tree, false)
    }
    Some vl -> {
      is_tree_case_some1 (Some vl) vl;
      let l, x, r, bal = read_node tree;
      match compare x key {
        Eq -> {
          match l {
            None -> {
              is_tree_case_none None #(_left ft);
              elim_is_tree_leaf #t None;
              free_node tree;
              (r, true)
            }
            Some lp -> {
              is_tree_case_some1 (Some lp) lp;
              match r {
                None -> {
                  is_tree_case_none None #(_right ft);
                  elim_is_tree_leaf #t None;
                  free_node tree;
                  (Some lp, true)
                }
                Some rp -> {
                  is_tree_case_some1 (Some rp) rp;
                  let m = tree_max_c (Some lp);
                  T.delete_avl_proof_aux (_left ft) m m;
                  T.balance_step m (_left ft) (_right ft) (T.delete_avl (_left ft) m) (_right ft);
                  let l', shrunk = delete_avl_repr (Some lp) m;
                  if (shrunk) {
                    let lower = tilt_right tree bal l' m (Some rp);
                    (tree, lower)
                  } else {
                    write_node tree l' m (Some rp) bal;
                    (tree, false)
                  }
                }
              }
            }
          }
        }
        Gt -> {
          T.delete_avl_proof_aux (_left ft) key x;
          T.balance_step x (_left ft) (_right ft) (T.delete_avl (_left ft) key) (_right ft);
          let l', shrunk = delete_avl_repr l key;
          if (shrunk) {
            let lower = tilt_right tree bal l' x r;
            (tree, lower)
          } else {
            write_node tree l' x r bal;
            (tree, false)
          }
        }
        Lt -> {
          T.delete_avl_proof_aux (_right ft) key x;
          T.balance_step x (_left ft) (_right ft) (_left ft) (T.delete_avl (_right ft) key);
          let r', shrunk = delete_avl_repr r key;
          if (shrunk) {
            let lower = tilt_left tree bal l x r';
            (tree, lower)
          } else {
            write_node tree l x r' bal;
            (tree, false)
          }
        }
      }
    }
  }
}

///////////////////////////////////////////////////////////////////////////////
// The public interface: a tree in memory that is ordered and balanced

let is_tree #t {| total_order t |} (ct:tree_t t) (ft:T.tree t) : slprop =
  tree_repr ct ft ** pure (T.is_avl ft)

ghost
fn is_tree_is_avl (#t:Type0) {| total_order t |} (x:tree_t t) (#ft:T.tree t)
  preserves is_tree x ft
  ensures pure (T.is_avl ft)
{
  unfold is_tree x ft;
  fold is_tree x ft
}

fn height (#t:Type0) {| total_order t |} (x:tree_t t) (#ft:G.erased (T.tree t))
  preserves is_tree x ft
  returns n:nat
  ensures pure (n == T.height ft)
{
  unfold is_tree x ft;
  let n = height_repr x;
  fold is_tree x ft;
  n
}

fn is_empty (#t:Type0) {| total_order t |} (x:tree_t t) (#ft:G.erased (T.tree t))
  preserves is_tree x ft
  returns b:bool
  ensures pure (b <==> T.is_empty ft)
{
  unfold is_tree x ft;
  let b = is_empty_repr x;
  fold is_tree x ft;
  b
}

fn create (t:Type0) {| total_order t |} ()
  returns x:tree_t t
  ensures is_tree x T.Leaf
{
  let x = create_repr t ();
  fold is_tree x T.Leaf;
  x
}

fn mem (#t:Type0) {| total_order t |} (x:tree_t t) (v: t) (#ft:G.erased (T.tree t))
  preserves is_tree x ft
  returns b:bool
  ensures pure (b <==> T.mem ft v)
{
  unfold is_tree x ft;
  let b = mem_repr x v;
  fold is_tree x ft;
  b
}

fn insert_avl (#t:Type0) {| total_order t |} (tree:tree_t t) (key: t)
  (#l:G.erased (T.tree t))
  requires is_tree tree l
  returns y:tree_t t
  ensures is_tree y (T.insert_avl l key)
{
  unfold is_tree tree l;
  T.insert_avl_proof l key;
  let y, _ = insert_avl_repr tree key;
  fold is_tree y (T.insert_avl l key);
  y
}

fn delete_avl (#t:Type0) {| total_order t |} (tree:tree_t t) (key: t)
  (#l:G.erased (T.tree t))
  requires is_tree tree l
  returns y:tree_t t
  ensures is_tree y (T.delete_avl l key)
{
  unfold is_tree tree l;
  T.delete_avl_proof l key;
  let y, _ = delete_avl_repr tree key;
  fold is_tree y (T.delete_avl l key);
  y
}

fn pop_min (#t:Type0) {| total_order t |} (tree:tree_t t) (#l:G.erased(T.tree t){T.Node? l})
  requires is_tree tree l
  returns r : (t & tree_t t)
  ensures is_tree (snd r) (T.delete_avl l (fst r))
  ensures pure (fst r == T.tree_min l)
{
  unfold is_tree tree l;
  let k = tree_min_c tree;
  fold is_tree tree l;
  let y = delete_avl tree k;
  (k, y)
}
