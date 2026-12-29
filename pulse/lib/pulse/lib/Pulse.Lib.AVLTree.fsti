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

//Pulse AVL tree interface. Inspired from Steel. The FStar spec file is adopted from Steel
//----------------------------------------------------------------------------------------------------------
module Pulse.Lib.AVLTree
#lang-pulse
open Pulse.Lib.Pervasives
open Pulse.Lib.TotalOrder

module T = Pulse.Lib.Spec.AVLTree
module G = FStar.Ghost

val tree_t  (a:Type u#0): Type u#0

/// [ct] points to a tree with the contents and shape of [ft], which is ordered
/// by the [total_order] instance and balanced. The instance is part of the
/// predicate, so all operations on a tree use the same order.
val is_tree (#t:Type0) {| total_order t |} ([@@@mkey] ct:tree_t t) (ft:T.tree t) : slprop

ghost
fn is_tree_is_avl (#t:Type0) {| total_order t |} (x:tree_t t) (#ft:T.tree t)
  preserves is_tree x ft
  ensures pure (T.is_avl ft)

fn height (#t:Type0) {| total_order t |} (x:tree_t t) (#ft:G.erased (T.tree t))
  preserves is_tree x ft
  returns  n : nat
  ensures pure (n == T.height ft)

fn is_empty (#t:Type0) {| total_order t |} (x:tree_t t) (#ft:G.erased(T.tree t))
  preserves is_tree x ft
  returns  b : bool
  ensures pure (b <==> (T.is_empty ft))

fn create (t:Type0) {| total_order t |} ()
  returns  x : tree_t t
  ensures  is_tree x T.Leaf

/// Binary search: visits at most one node per level
fn mem (#t:Type0) {| total_order t |} (x:tree_t t) (v: t) (#ft:G.erased (T.tree t))
  preserves is_tree x ft
  returns  b : bool
  ensures pure (b <==> (T.mem ft v))

fn insert_avl
  (#t:Type0) {| total_order t |} (tree:tree_t t) (key: t)
  (#l: G.erased(T.tree t))
  requires is_tree tree l
  returns  y : tree_t t
  ensures  is_tree y (T.insert_avl l key)

fn delete_avl
  (#t:Type0) {| total_order t |} (tree:tree_t t) (key: t)
  (#l: G.erased(T.tree t))
  requires is_tree tree l
  returns  y : tree_t t
  ensures  is_tree y (T.delete_avl l key)

fn pop_min
  (#t:Type0) {| total_order t |} (tree:tree_t t)
  (#l: G.erased(T.tree t){T.Node? l})
  requires is_tree tree l
  returns r : (t & tree_t t)
  ensures is_tree (snd r) (T.delete_avl l (fst r))
  ensures pure (fst r == T.tree_min l)
