module FunctionRestriction

(* Passing a function at a smaller domain eta-expands it, as there is no
   subtyping on domains (see Bug5239). These test that the expansions are
   inserted where needed, and that the SMT encoding can relate them without
   calls to extensionality lemmas. *)

#set-options "--fuel 0 --ifuel 0"

(* Restrictions of a function to equal domains, written differently, are equal. *)

assume val fold (lo hi:nat) (a:(i:nat{lo <= i /\ i <= hi} -> Type))
                (f:(i:nat{lo <= i /\ i < hi} -> a i -> a (i+1))) : int

let equal_bounds (n:nat) (a:(i:nat{i <= n} -> Type)) (f:(i:nat{i < n} -> a i -> a (i+1)))
  = assert (fold 0 n a f == fold 0 (0+n) a f)

let fixed_a (a:Type) (i:nat) = a

let equal_bounds_fixed (n:nat) (a:Type) (f:(i:nat{i < n+1} -> a -> a))
  = assert (fold 1 (1+n) (fixed_a a) f == fold 1 (n+1) (fixed_a a) f)

let sub_fold (lo n hi:nat) (a:(i:nat{i <= hi} -> Type)) (f:(i:nat{i < hi} -> a i -> a (i+1)))
  : Pure int (requires lo + n <= hi) (ensures fun _ -> True)
  = fold lo (lo + n) a f

let unfold_sub_fold (n hi:nat) (a:(i:nat{i <= hi} -> Type)) (f:(i:nat{i < hi} -> a i -> a (i+1)))
  : Lemma (requires n <= hi) (ensures sub_fold 0 n hi a f == fold 0 n a f) = ()

(* Restricting in two steps is the same as in one. *)
let transitive (f:int -> int) =
  let g : nat -> int = f in
  let h : (x:int{x > 0}) -> int = g in
  let h' : (x:int{x > 0}) -> int = f in
  assert (h == h')

(* A proper restriction is not the function itself. *)
[@@expect_failure [19]]
let proper_restriction (n hi:nat) (f:(i:nat{i < hi} -> int))
  : Lemma (requires n < hi) (ensures (fun (i:nat{i < n}) -> f i) === f) = ()

[@@expect_failure [19]]
let consistent (f:int -> int) : Lemma False =
  let g : nat -> int = f in
  let h : (x:int{x > 0}) -> int = f in ()

(* Recursive functions used at a smaller domain in their own bodies. *)

let app (n:nat) (h:(y:nat{y < n}) -> int) : int = if n = 0 then 0 else h (n-1)

let rec rec_arg (x:nat) : int = app x rec_arg

let rec rec_partial (a:int) (x:nat) : int = app x (rec_partial a) + app x (rec_partial a)

let rec even (x:nat) : bool =
  if x = 0 then true else (let g : (y:nat{y < x}) -> bool = odd in g (x-1))
and odd (x:nat) : bool = if x = 0 then false else even (x-1)

let rec rec_dv (x:int) : Dv int = let k : int -> Dv int = rec_dv in k x

let rec_arg_norm () = assert_norm (rec_arg 3 == 0)

#push-options "--fuel 1"
let rec_arg_smt () = assert (rec_arg 0 == 0)
#pop-options

(* A precondition is part of the domain. *)
type partial = x:int -> y:int -> Pure int (requires x >= 0) (ensures fun _ -> True)
let call (f:partial) : Tot partial = fun x y -> f x y
let rec rec_pre (fuel:nat) : partial =
  fun x y -> if fuel = 0 then 0 else call (rec_pre (fuel - 1)) x y

(* Lemmas with a refined argument, passed as they are. *)
assume val q : int -> prop
assume val r : int -> prop
assume val q_r (x:int{q x}) : Lemma (r x)
let forall_q_r () : Lemma (forall (x:int{q x}). r x) = FStar.Classical.forall_intro q_r
