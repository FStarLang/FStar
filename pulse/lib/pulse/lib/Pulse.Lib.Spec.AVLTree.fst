//This file is adapted from the steel repository: it orders keys with the
//total_order class, and adds delete_avl and its proof.
module Pulse.Lib.Spec.AVLTree
#lang-pulse

module M = FStar.Math.Lib
open FStar.Order
open Pulse.Lib.TotalOrder

#set-options "--fuel 1 --ifuel 1"

(*** Type definitions *)

(**** The tree structure *)

type tree (a: Type) =
  | Leaf : tree a
  | Node: data: a -> left: tree a -> right: tree a -> tree a

(**** Binary search trees *)

type node_data (a b: Type) = {
  key: a;
  payload: b;
}

let kv_tree (a: Type) (b: Type) = tree (node_data a b)

(* The order laws of [total_order], in the form the proofs below need *)
let compare_flip (#a: Type) {| total_order a |} (x y: a)
  : Lemma (compare x y == flip_order (compare y x) /\ (compare x y == Eq <==> x == y))
          [SMTPat (compare x y)]
  = let _ = properties #a in ()

let compare_trans (#a: Type) {| total_order a |} (x y z: a)
  : Lemma (requires ge (compare x y) /\ ge (compare y z))
          (ensures ge (compare x z))
          [SMTPat (compare x y); SMTPat (compare y z)]
  = let _ = properties #a in ()

let rec forall_keys (#a: Type) (t: tree a) (cond: a -> bool) : bool =
  match t with
  | Leaf -> true
  | Node data left right ->
    cond data && forall_keys left cond && forall_keys right cond

let key_left (#a: Type) {| total_order a |} (root key: a) : bool =
  ge (compare root key)

let key_right (#a: Type) {| total_order a |} (root key: a) : bool =
  le (compare root key)

let rec is_bst (#a: Type) {| total_order a |} (x: tree a) : bool =
  match x with
  | Leaf -> true
  | Node data left right ->
    is_bst left && is_bst right &&
    forall_keys left (key_left data) &&
    forall_keys right (key_right data)

let bst (a: Type) {| total_order a |} = x:tree a {is_bst x}

(*** Operations *)

(**** empty *)
let is_empty (#a: Type) (r: tree a) : b:bool{b == true <==> r == Leaf} =
 match r with
 | Leaf -> true
 | _ -> false

(**** Lookup *)

let rec mem (#a: Type) (r: tree a) (x: a) : prop =
  match r with
  | Leaf -> False
  | Node data left right ->
    (data == x) \/ (mem right x) \/ mem left x

let rec bst_search (#a: Type) {| total_order a |} (x: bst a) (key: a) : option a =
  match x with
  | Leaf -> None
  | Node data left right ->
    let delta = compare data key in
    if lt delta then bst_search right key else
    if gt delta then bst_search left key else
    Some data

let rec forall_keys_mem (#a: Type) (t: tree a) (cond: a -> bool) (x: a)
  : Lemma (requires forall_keys t cond /\ mem t x) (ensures cond x)
  = match t with
  | Leaf -> ()
  | Node data left right ->
    Classical.move_requires (forall_keys_mem left cond) x;
    Classical.move_requires (forall_keys_mem right cond) x

(* The key can only be in the subtree that the comparison selects *)
let bst_mem (#a: Type) {| total_order a |} (x: tree a {Node? x /\ is_bst x}) (key: a)
  : Lemma (let Node data left right = x in
           mem x key <==>
             (match compare data key with
              | Eq -> True
              | Lt -> mem right key
              | Gt -> mem left key))
  = let Node data left right = x in
    Classical.move_requires (forall_keys_mem left (key_left data)) key;
    Classical.move_requires (forall_keys_mem right (key_right data)) key

(**** Height *)

let rec height (#a: Type) (x: tree a) : nat =
  match x with
  | Leaf -> 0
  | Node data left right ->
    if height left > height right then (height left) + 1
    else (height right) + 1

(**** Append *)

let rec append_left (#a: Type) (x: tree a) (v: a) : tree a =
  match x with
  | Leaf -> Node v Leaf Leaf
  | Node x left right -> Node x (append_left left v) right

let rec append_right (#a: Type) (x: tree a) (v: a) : tree a =
  match x with
  | Leaf -> Node v Leaf Leaf
  | Node x left right -> Node x left (append_right right v)


(**** Insertion *)

(**** BST insertion *)

let rec insert_bst (#a: Type) {| total_order a |} (x: bst a) (key: a) : tree a =
  match x with
  | Leaf -> Node key Leaf Leaf
  | Node data left right ->
    let delta = compare data key in
    if ge delta then begin
      let new_left = insert_bst left key in
      Node data new_left right
    end else begin
      let new_right = insert_bst right key in
      Node data left new_right
    end

let rec insert_bst_preserves_forall_keys
  (#a: Type)
  {| total_order a |}
  (x: bst a)
  (key: a)
  (cond: a -> bool)
    : Lemma
      (requires (forall_keys x cond /\ cond key))
      (ensures (forall_keys (insert_bst x key) cond))
  =
  match x with
  | Leaf -> ()
  | Node data left right ->
    let delta = compare data key in
    if ge delta then
      insert_bst_preserves_forall_keys left key cond
    else
      insert_bst_preserves_forall_keys right key cond

let rec insert_bst_preserves_bst
  (#a: Type)
  {| total_order a |}
  (x: bst a)
  (key: a)
    : Lemma(is_bst (insert_bst x key))
  =
  match x with
  | Leaf -> ()
  | Node data left right ->
    let delta = compare data key in
    if ge delta then begin
      insert_bst_preserves_forall_keys left key (key_left data);
      insert_bst_preserves_bst left key
    end else begin
      insert_bst_preserves_forall_keys right key (key_right data);
      insert_bst_preserves_bst right key
    end

(**** AVL insertion *)

let rec is_balanced (#a: Type) (x: tree a) : bool =
  match x with
  | Leaf -> true
  | Node data left right ->
    M.abs(height right - height left) <= 1 &&
    is_balanced(right) &&
    is_balanced(left)

let is_avl (#a: Type) {| total_order a |} (x: tree a) : prop =
  is_bst x /\ is_balanced x

let avl (a: Type) {| total_order a |} = x: tree a {is_avl x}

let rotate_left (#a: Type) (r: tree a) : option (tree a) =
  match r with
  | Node x t1 (Node z t2 t3) -> Some (Node z (Node x t1 t2) t3)
  | _ -> None

let rotate_right (#a: Type) (r: tree a) : option (tree a) =
  match r with
  | Node x (Node z t1 t2) t3 -> Some (Node z t1 (Node x t2 t3))
  | _ -> None

let rotate_right_left (#a: Type) (r: tree a) : option (tree a) =
  match r with
  | Node x t1 (Node z (Node y t2 t3) t4) -> Some (Node y (Node x t1 t2) (Node z t3 t4))
  | _ -> None

let rotate_left_right (#a: Type) (r: tree a) : option (tree a) =
  match r with
  | Node x (Node z t1 (Node y t2 t3)) t4 -> Some (Node y (Node z t1 t2) (Node x t3 t4))
  | _ -> None

(** rotate preserves bst *)
let rec forall_keys_trans (#a: Type) (t: tree a) (cond1 cond2: a -> bool)
  : Lemma (requires (forall x. cond1 x ==> cond2 x) /\ forall_keys t cond1)
          (ensures forall_keys t cond2)
  = match t with
  | Leaf -> ()
  | Node data left right ->
    forall_keys_trans left cond1 cond2; forall_keys_trans right cond1 cond2

let rotate_left_bst (#a:Type) {| total_order a |} (r:tree a)
  : Lemma (requires is_bst r /\ Some? (rotate_left r)) (ensures is_bst (Some?.v (rotate_left r)))
  = match r with
  | Node x t1 (Node z t2 t3) ->
      assert (is_bst (Node z t2 t3));
      assert (is_bst (Node x t1 t2));
      forall_keys_trans t1 (key_left x) (key_left z)

let rotate_right_bst (#a:Type) {| total_order a |} (r:tree a)
  : Lemma (requires is_bst r /\ Some? (rotate_right r)) (ensures is_bst (Some?.v (rotate_right r)))
  = match r with
  | Node x (Node z t1 t2) t3 ->
      assert (is_bst (Node z t1 t2));
      assert (is_bst (Node x t2 t3));
      forall_keys_trans t3 (key_right x) (key_right z)

let rotate_right_left_bst (#a:Type) {| total_order a |} (r:tree a)
  : Lemma (requires is_bst r /\ Some? (rotate_right_left r)) (ensures is_bst (Some?.v (rotate_right_left r)))
  = match r with
  | Node x t1 (Node z (Node y t2 t3) t4) ->
    assert (is_bst (Node z (Node y t2 t3) t4));
    assert (is_bst (Node y t2 t3));
    let left = Node x t1 t2 in
    let right = Node z t3 t4 in

    assert (forall_keys (Node y t2 t3) (key_right x));
    assert (forall_keys t2 (key_right x));
    assert (is_bst left);

    assert (is_bst right);

    forall_keys_trans t1 (key_left x) (key_left y);
    assert (forall_keys left (key_left y));

    forall_keys_trans t4 (key_right z) (key_right y);
    assert (forall_keys right (key_right y))


let rotate_left_right_bst (#a:Type) {| total_order a |} (r:tree a)
  : Lemma (requires is_bst r /\ Some? (rotate_left_right r)) (ensures is_bst (Some?.v (rotate_left_right r)))
  = match r with
  | Node x (Node z t1 (Node y t2 t3)) t4 ->
    // Node y (Node z t1 t2) (Node x t3 t4)
    assert (is_bst (Node z t1 (Node y t2 t3)));
    assert (is_bst (Node y t2 t3));
    let left = Node z t1 t2 in
    let right = Node x t3 t4 in

    assert (is_bst left);

    assert (forall_keys (Node y t2 t3) (key_left x));
    assert (forall_keys t2 (key_left x));
    assert (is_bst right);

    forall_keys_trans t1 (key_left z) (key_left y);
    assert (forall_keys left (key_left y));

    forall_keys_trans t4 (key_right x) (key_right y);
    assert (forall_keys right (key_right y))

(** Same elements before and after rotate **)

let rotate_left_key_left (#a:Type) {| total_order a |} (r:tree a) (root:a)
  : Lemma (requires forall_keys r (key_left root) /\ Some? (rotate_left r))
          (ensures  forall_keys (Some?.v (rotate_left r)) (key_left root))
  = match r with
  | Node x t1 (Node z t2 t3) ->
      assert (forall_keys (Node z t2 t3) (key_left root));
      assert (forall_keys (Node x t1 t2) (key_left root))

let rotate_left_key_right (#a:Type) {| total_order a |} (r:tree a) (root:a)
  : Lemma (requires forall_keys r (key_right root) /\ Some? (rotate_left r))
          (ensures  forall_keys (Some?.v (rotate_left r)) (key_right root))
  = match r with
  | Node x t1 (Node z t2 t3) ->
      assert (forall_keys (Node z t2 t3) (key_right root));
      assert (forall_keys (Node x t1 t2) (key_right root))

let rotate_right_key_left (#a:Type) {| total_order a |} (r:tree a) (root:a)
  : Lemma (requires forall_keys r (key_left root) /\ Some? (rotate_right r))
          (ensures  forall_keys (Some?.v (rotate_right r)) (key_left root))
  = match r with
  | Node x (Node z t1 t2) t3 ->
      assert (forall_keys (Node z t1 t2) (key_left root));
      assert (forall_keys (Node x t2 t3) (key_left root))

let rotate_right_key_right (#a:Type) {| total_order a |} (r:tree a) (root:a)
  : Lemma (requires forall_keys r (key_right root) /\ Some? (rotate_right r))
          (ensures  forall_keys (Some?.v (rotate_right r)) (key_right root))
  = match r with
  | Node x (Node z t1 t2) t3 ->
      assert (forall_keys (Node z t1 t2) (key_right root));
      assert (forall_keys (Node x t2 t3) (key_right root))

let rotate_right_left_key_left (#a:Type) {| total_order a |} (r:tree a) (root:a)
  : Lemma (requires forall_keys r (key_left root) /\ Some? (rotate_right_left r))
          (ensures  forall_keys (Some?.v (rotate_right_left r)) (key_left root))
  = match r with
  | Node x t1 (Node z (Node y t2 t3) t4) ->
    assert (forall_keys (Node z (Node y t2 t3) t4) (key_left root));
    assert (forall_keys (Node y t2 t3) (key_left root));
    let left = Node x t1 t2 in
    let right = Node z t3 t4 in
    assert (forall_keys left (key_left root));
    assert (forall_keys right (key_left root))


let rotate_right_left_key_right (#a:Type) {| total_order a |} (r:tree a) (root:a)
  : Lemma (requires forall_keys r (key_right root) /\ Some? (rotate_right_left r))
          (ensures  forall_keys (Some?.v (rotate_right_left r)) (key_right root))
  = match r with
  | Node x t1 (Node z (Node y t2 t3) t4) ->
    assert (forall_keys (Node z (Node y t2 t3) t4) (key_right root));
    assert (forall_keys (Node y t2 t3) (key_right root));
    let left = Node x t1 t2 in
    let right = Node z t3 t4 in
    assert (forall_keys left (key_right root));
    assert (forall_keys right (key_right root))

let rotate_left_right_key_left (#a:Type) {| total_order a |} (r:tree a) (root:a)
  : Lemma (requires forall_keys r (key_left root) /\ Some? (rotate_left_right r))
          (ensures  forall_keys (Some?.v (rotate_left_right r)) (key_left root))
  = match r with
  | Node x (Node z t1 (Node y t2 t3)) t4 ->
    // Node y (Node z t1 t2) (Node x t3 t4)
    assert (forall_keys (Node z t1 (Node y t2 t3)) (key_left root));
    assert (forall_keys (Node y t2 t3) (key_left root));
    let left = Node z t1 t2 in
    let right = Node x t3 t4 in

    assert (forall_keys left (key_left root));
    assert (forall_keys right (key_left root))

let rotate_left_right_key_right (#a:Type) {| total_order a |} (r:tree a) (root:a)
  : Lemma (requires forall_keys r (key_right root) /\ Some? (rotate_left_right r))
          (ensures  forall_keys (Some?.v (rotate_left_right r)) (key_right root))
  = match r with
  | Node x (Node z t1 (Node y t2 t3)) t4 ->
    // Node y (Node z t1 t2) (Node x t3 t4)
    assert (forall_keys (Node z t1 (Node y t2 t3)) (key_right root));
    assert (forall_keys (Node y t2 t3) (key_right root));
    let left = Node z t1 t2 in
    let right = Node x t3 t4 in

    assert (forall_keys left (key_right root));
    assert (forall_keys right (key_right root))


(** Balancing operation for AVLs *)

let rebalance_avl (#a: Type) (x: tree a) : tree a =
    match x with
    | Leaf -> x
    | Node data left right ->

      if is_balanced x then x
      else (

        if height left - height right > 1 then (
          let Node ldata lleft lright = left in
          if height lright > height lleft then (
            match rotate_left_right x with
            | Some y -> y
            | _ -> x
          ) else (
            match rotate_right x with
            | Some y -> y
            | _ -> x
          )

        ) else if height left - height right < -1 then (
          let Node rdata rleft rright = right in
            if height rleft > height rright then (
              match rotate_right_left x with
              | Some y -> y
              | _ -> x
            ) else (
              match rotate_left x with
              | Some y -> y
              | _ -> x
            )
        ) else (
          x
        )
      )


let rebalance_avl_proof (#a: Type) {| total_order a |} (x: tree a)
  (root:a)
  : Lemma
  (requires is_bst x /\ (
    match x with
    | Leaf -> True
    | Node data left right ->
      is_balanced left /\ is_balanced right /\
      height left - height right <= 2 /\
      height right - height left <= 2
    )
  )
  (ensures is_avl (rebalance_avl x) /\
     (forall_keys x (key_left root) ==> forall_keys (rebalance_avl x) (key_left root)) /\
     (forall_keys x (key_right root) ==> forall_keys (rebalance_avl x) (key_right root))
  )
  =
    match x with
    | Leaf -> ()
    | Node data left right ->
      let x_f = rebalance_avl x in
      let Node f_data f_left f_right = x_f in
      if is_balanced x then ()
      else (
        if height left - height right > 1 then (
          assert (height left = height right + 2);
          let Node ldata lleft lright = left in
          if height lright > height lleft then (
            assert (height left = height lright + 1);
            rotate_left_right_bst x;
            Classical.move_requires (rotate_left_right_key_left x) root;
            Classical.move_requires (rotate_left_right_key_right x) root;

            let Node y t2 t3 = lright in
            let Node x (Node z t1 (Node y t2 t3)) t4 = x in
            assert (f_data == y);
            assert (f_left == Node z t1 t2);
            assert (f_right == Node x t3 t4);
            assert (lright == Node y t2 t3);

            // Left part

            assert (is_balanced lright);
            assert (height t1 - height t2 <= 1);

            assert (height t2 - height t1 <= 1);

            assert (is_balanced t1);

            assert (is_balanced (Node y t2 t3));
            assert (is_balanced t2);

            assert (is_balanced f_left);


            // Right part
            assert (height t3 - height t4 <= 1);
            assert (height t4 - height t3 <= 1);

            assert (is_balanced t3);
            assert (is_balanced t4);
            assert (is_balanced f_right)

          ) else (
            rotate_right_bst x;
            Classical.move_requires (rotate_right_key_left x) root;
            Classical.move_requires (rotate_right_key_right x) root;

            assert (is_balanced f_left);
            assert (is_balanced f_right);
            assert (is_balanced x_f)
          )

        ) else if height left - height right < -1 then (
          let Node rdata rleft rright = right in
          if height rleft > height rright then (
            rotate_right_left_bst x;
            Classical.move_requires (rotate_right_left_key_left x) root;
            Classical.move_requires (rotate_right_left_key_right x) root;

            let Node x t1 (Node z (Node y t2 t3) t4) = x in
            assert (f_data == y);
            assert (f_left == Node x t1 t2);
            assert (f_right == Node z t3 t4);

            // Right part
            assert (is_balanced rleft);
            assert (height t3 - height t4 <= 1);
            assert (height t4 - height t4 <= 1);

            assert (is_balanced (Node y t2 t3));
            assert (is_balanced f_right);

            // Left part
            assert (is_balanced t1);
            assert (is_balanced t2);
            assert (is_balanced f_left)

          ) else (
            rotate_left_bst x;
            Classical.move_requires (rotate_left_key_left x) root;
            Classical.move_requires (rotate_left_key_right x) root;

            assert (is_balanced f_left);
            assert (is_balanced f_right);
            assert (is_balanced x_f)
          )
        )
      )

(** Insertion **)

let rec insert_avl (#a: Type) {| total_order a |} (x: tree a) (key: a) : tree a =
  match x with
  | Leaf -> Node key Leaf Leaf
  | Node data left right ->
    let delta = compare data key in
    if ge delta then (
      let new_left = insert_avl left key in
      let tmp = Node data new_left right in
      rebalance_avl tmp
    ) else (
      let new_right = insert_avl right key in
      let tmp = Node data left new_right in
      rebalance_avl tmp
    )

let rec tree_max (#a: Type)  (x: tree a {Node? x}) : a =
  match x with
  | Node d _ Leaf -> d
  | Node _ _ r -> tree_max r

let rec tree_min (#a: Type)  (x: tree a {Node? x}) : a =
  match x with
  | Node d Leaf _ -> d
  | Node _ l _ -> tree_min l


(** Deletion **)
let rec delete_avl (#a: Type) {| total_order a |} (x: tree a) (key: a) : tree a =
  match x with
  | Leaf -> Leaf
  | Node data left right ->
    let delta = compare data key in
    if delta = Eq then (
      match left, right with
      | Leaf , Leaf -> Leaf
      | Node _ _ _ , Leaf -> left
      | Leaf , Node _ _ _ -> right
      | _ -> let m = tree_max left in
             let new_left = delete_avl left m in
             let tmp = Node m new_left right in
             rebalance_avl tmp
    )
    else
    (
      if gt delta then (
        assert (gt delta);
        let new_left = delete_avl left key in
        let tmp = Node data new_left right in
        rebalance_avl tmp
      )
      else (
        assert (lt delta);
        let new_right = delete_avl right key in
        let tmp = Node data left new_right in
        rebalance_avl tmp
      )
    )



#push-options "--z3rlimit 50"

let rec insert_avl_proof_aux (#a: Type) {| total_order a |} (x: avl a) (key: a)
  (root:a)

  : Lemma (requires is_avl x)
    (ensures (
      let res = insert_avl x key in
      is_avl res /\
      height x <= height res /\
      height res <= height x + 1 /\
      (forall_keys x (key_left root) /\ key_left root key ==> forall_keys res (key_left root)) /\
      (forall_keys x (key_right root) /\ key_right root key ==> forall_keys res (key_right root)))

    )
  = match x with
  | Leaf -> ()
  | Node data left right ->
    let delta = compare data key in
    if ge delta then (
      let new_left = insert_avl left key in
      let tmp = Node data new_left right in

      insert_avl_proof_aux left key data;
      // Need this one for propagating that all elements are smaller than root
      insert_avl_proof_aux left key root;

      rebalance_avl_proof tmp root

    ) else (
      let new_right = insert_avl right key in
      let tmp = Node data left new_right in

      insert_avl_proof_aux right key data;
      insert_avl_proof_aux right key root;

      rebalance_avl_proof tmp root
    )

  

#pop-options

let insert_avl_proof (#a: Type) {| total_order a |} (x: avl a) (key: a)
  : Lemma (requires is_avl x) (ensures is_avl (insert_avl x key))
  = Classical.forall_intro (Classical.move_requires (insert_avl_proof_aux x key))

(** Deletion preserves the invariant **)

let rec forall_keys_tree_max (#a: Type) (x: tree a {Node? x}) (cond: a -> bool)
  : Lemma (requires forall_keys x cond) (ensures cond (tree_max x))
  = match x with
  | Node _ _ Leaf -> ()
  | Node _ _ r -> forall_keys_tree_max r cond

#push-options "--fuel 2"
let rec tree_max_is_max (#a: Type) {| total_order a |} (x: tree a {Node? x})
  : Lemma (requires is_bst x) (ensures forall_keys x (key_left (tree_max x)))
  = match x with
  | Node _ _ Leaf -> ()
  | Node d l r ->
    tree_max_is_max r;
    forall_keys_tree_max r (key_right d);
    forall_keys_trans l (key_left d) (key_left (tree_max r))
#pop-options

#push-options "--z3rlimit 50"

let rec delete_avl_proof_aux (#a: Type) {| total_order a |} (x: avl a) (key: a) (root: a)
  : Lemma
    (ensures (
      let res = delete_avl x key in
      is_avl res /\
      height res <= height x /\
      height x <= height res + 1 /\
      (forall_keys x (key_left root) ==> forall_keys res (key_left root)) /\
      (forall_keys x (key_right root) ==> forall_keys res (key_right root))))
    (decreases x)
  = match x with
  | Leaf -> ()
  | Node data left right ->
    match compare data key with
    | Eq -> (
      match left, right with
      | Leaf, _ | _, Leaf -> ()
      | _ ->
        let m = tree_max left in
        tree_max_is_max left;
        forall_keys_tree_max left (key_left data);
        forall_keys_trans right (key_right data) (key_right m);
        Classical.move_requires (forall_keys_tree_max left) (key_left root);
        Classical.move_requires (forall_keys_tree_max left) (key_right root);
        delete_avl_proof_aux left m m;
        delete_avl_proof_aux left m root;
        rebalance_avl_proof (Node m (delete_avl left m) right) root)
    | Gt ->
      delete_avl_proof_aux left key data;
      delete_avl_proof_aux left key root;
      rebalance_avl_proof (Node data (delete_avl left key) right) root
    | Lt ->
      delete_avl_proof_aux right key data;
      delete_avl_proof_aux right key root;
      rebalance_avl_proof (Node data left (delete_avl right key)) root

#pop-options

let delete_avl_proof (#a: Type) {| total_order a |} (x: avl a) (key: a)
  : Lemma (is_avl (delete_avl x key))
  = delete_avl_proof_aux x key key

(*** Balance factors *)

(* What an implementation can store in a node instead of its height: which
   subtree is higher.  Unlike a height, it cannot overflow. *)
type balance = | LeftHigh | Even | RightHigh

let balance_of (#a: Type) (left right: tree a) : balance =
  if height left > height right then LeftHigh
  else if height left = height right then Even
  else RightHigh

let height_diff (b: balance) : int =
  match b with
  | LeftHigh -> 1
  | Even -> 0
  | RightHigh -> -1

let max (x y: int) : int = if x > y then x else y

(* A node with balance [b] whose left subtree grew, or right subtree shrank, by one *)
let tilted_left (#a: Type) (b: balance) (left right: tree a) : prop =
  is_balanced left /\ is_balanced right /\
  height left - height right == height_diff b + 1

(* The mirror image *)
let tilted_right (#a: Type) (b: balance) (left right: tree a) : prop =
  is_balanced left /\ is_balanced right /\
  height left - height right == height_diff b - 1

(* Replacing the subtrees of a balanced node, [left] and [right], by ones whose
   heights differ by at most one in total *)
let balance_step (#a: Type) (x: a) (left right left' right': tree a)
  : Lemma
    (requires is_balanced (Node x left right) /\ is_balanced left' /\ is_balanced right')
    (ensures (
      let b = balance_of left right in
      let dl = height left' - height left in
      let dr = height right' - height right in
      (dl - dr == 1 ==> tilted_left b left' right') /\
      (dl - dr == -1 ==> tilted_right b left' right') /\
      (dl == dr ==>
        balance_of left' right' == b /\
        rebalance_avl (Node x left' right') == Node x left' right')))
  = ()

#push-options "--fuel 4 --ifuel 2 --z3rlimit 40"

(* The rotation that [rebalance_avl] does on a node whose left subtree is too
   high, and the balances after it, in terms of the balances before it. *)
let rebalance_left_high (#a: Type) (x: a) (left right: tree a)
  : Lemma
    (requires tilted_left LeftHigh left right)
    (ensures (
      let res = rebalance_avl (Node x left right) in
      Node? left /\ (
      let Node z t1 t2 = left in
      match balance_of t1 t2 with
      | RightHigh ->
        Node? t2 /\ (
        let Node y t2 t3 = t2 in
        res == Node y (Node z t1 t2) (Node x t3 right) /\
        balance_of t1 t2 == (if balance_of t2 t3 = RightHigh then LeftHigh else Even) /\
        balance_of t3 right == (if balance_of t2 t3 = LeftHigh then RightHigh else Even) /\
        balance_of (Node z t1 t2) (Node x t3 right) == Even /\
        height res == height left)
      | b ->
        res == Node z t1 (Node x t2 right) /\
        balance_of t2 right == (if b = Even then LeftHigh else Even) /\
        balance_of t1 (Node x t2 right) == (if b = Even then RightHigh else Even) /\
        height res == height left + (if b = Even then 1 else 0))))
  = ()

let rebalance_right_high (#a: Type) (x: a) (left right: tree a)
  : Lemma
    (requires tilted_right RightHigh left right)
    (ensures (
      let res = rebalance_avl (Node x left right) in
      Node? right /\ (
      let Node z t2 t3 = right in
      match balance_of t2 t3 with
      | LeftHigh ->
        Node? t2 /\ (
        let Node y t1 t2 = t2 in
        res == Node y (Node x left t1) (Node z t2 t3) /\
        balance_of left t1 == (if balance_of t1 t2 = RightHigh then LeftHigh else Even) /\
        balance_of t2 t3 == (if balance_of t1 t2 = LeftHigh then RightHigh else Even) /\
        balance_of (Node x left t1) (Node z t2 t3) == Even /\
        height res == height right)
      | b ->
        res == Node z (Node x left t2) t3 /\
        balance_of left t2 == (if b = Even then RightHigh else Even) /\
        balance_of (Node x left t2) t3 == (if b = Even then LeftHigh else Even) /\
        height res == height right + (if b = Even then 1 else 0))))
  = ()

#pop-options
