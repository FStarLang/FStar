(* AVL trees ordered by a [total_order] instance: every operation, including
   the lookup that relies on the tree being ordered, driven from [main]. *)
module PulseAVL
#lang-pulse
open Pulse
open Pulse.Lib.TotalOrder
open Pulse.Lib.AVLTree
open FStar.Order

module T = Pulse.Lib.Spec.AVLTree
module U32 = FStar.UInt32

let compare_u32 (x y: U32.t) : order =
  if U32.lt x y then Lt else if x = y then Eq else Gt

instance total_order_u32 : total_order U32.t = {
  compare = compare_u32;
  properties = ();
}

let reversed : total_order U32.t = {
  compare = (fun x y -> compare_u32 y x);
  properties = ();
}

(* A tree built with one order cannot be used with another. *)
[@@expect_failure [19]]
fn mixed_orders (x: tree_t U32.t) (#ft: erased (T.tree U32.t))
  requires is_tree #_ #total_order_u32 x ft
  returns y: tree_t U32.t
  ensures is_tree #_ #reversed y (T.insert_avl #_ #reversed ft 0ul)
{
  insert_avl #_ #reversed x 0ul
}

(* The keys (i * 37) % 101 for i < 101 are 0..100 in a scrambled order. *)
let key (i: U32.t { U32.v i < 101 }) : U32.t = U32.rem (U32.mul i 37ul) 101ul

(* The number of keys below 101 whose membership is not [k >= bound]. *)
fn count_wrong (x: tree_t U32.t) (bound: U32.t) (#ft: erased (T.tree U32.t))
  preserves is_tree x ft
  returns n: U32.t
{
  let mut k = 0ul;
  let mut wrong = 0ul;
  while (U32.lt !k 101ul)
    invariant exists* vk vw.
      k |-> vk ** wrong |-> vw ** is_tree x ft **
      pure (U32.v vk <= 101 /\ U32.v vw <= U32.v vk)
    decreases (101 - U32.v !k)
  {
    let found = mem x !k;
    if (found <> U32.gte !k bound) {
      wrong := U32.add !wrong 1ul;
    };
    k := U32.add !k 1ul;
  };
  !wrong
}

fn delete_below (x: tree_t U32.t) (k bound: U32.t)
  requires is_tree x 'ft
  returns y: tree_t U32.t
  ensures exists* ft. is_tree y ft
{
  if (U32.lt k bound) { delete_avl x k } else { x }
}

(* Pops the least key, and reports whether it is [k]. *)
fn min_is (x: tree_t U32.t) (k: U32.t)
  requires is_tree x 'ft
  returns r: (bool & tree_t U32.t)
  ensures exists* ft. is_tree (snd r) ft
{
  let empty = is_empty x;
  if (empty) {
    let r = (false, x);
    rewrite is_tree x 'ft as is_tree (snd r) 'ft;
    r
  } else {
    let p = pop_min x;
    let r = (fst p = k, snd p);
    with ft. rewrite is_tree (snd p) ft as is_tree (snd r) ft;
    r
  }
}

fn main ()
  returns r: U32.t
{
  let empty_tree = create U32.t ();
  let mut tree = empty_tree;
  let mut i = 0ul;
  while (U32.lt !i 101ul)
    invariant exists* vi x ft.
      i |-> vi ** tree |-> x ** is_tree x ft ** pure (U32.v vi <= 101)
    decreases (101 - U32.v !i)
  {
    let x = insert_avl !tree (key !i);
    tree := x;
    i := U32.add !i 1ul;
  };
  let wrong_full = count_wrong !tree 0ul;

  i := 0ul;
  while (U32.lt !i 101ul)
    invariant exists* vi x ft.
      i |-> vi ** tree |-> x ** is_tree x ft ** pure (U32.v vi <= 101)
    decreases (101 - U32.v !i)
  {
    let x = delete_below !tree (key !i) 50ul;
    tree := x;
    i := U32.add !i 1ul;
  };
  let wrong_half = count_wrong !tree 50ul;

  let mut wrong_min = 0ul;
  i := 50ul;
  while (U32.lt !i 101ul)
    invariant exists* vi vw x ft.
      i |-> vi ** wrong_min |-> vw ** tree |-> x ** is_tree x ft **
      pure (U32.v vi <= 101 /\ U32.v vw <= U32.v vi)
    decreases (101 - U32.v !i)
  {
    let r = min_is !tree !i;
    if (not (fst r)) {
      wrong_min := U32.add !wrong_min 1ul;
    };
    tree := snd r;
    i := U32.add !i 1ul;
  };

  let empty = is_empty !tree;
  let x = !tree;
  drop_ (is_tree x _);
  if (wrong_full = 0ul && wrong_half = 0ul && !wrong_min = 0ul && empty) { 0ul } else { 1ul }
}
