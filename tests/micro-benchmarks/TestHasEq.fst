(*
   Copyright 2008-2018 Microsoft Research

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
module TestHasEq

type mlist (a:Type) =
  | MNil : mlist a
  | MCons: hd:a -> tl:nlist a -> mlist a

and nlist (a:Type) =
  | NNil : nlist a
  | NCons: hd:a -> tl:mlist a -> nlist a

let test1 _ = assert (hasEq (mlist nat) /\ hasEq (nlist nat))

//the default, optimized hasEq scheme fails for type t
//as it cannot prove that (b x) has decidable equality
//so either, one can use noeq, in which case F* will not
//allow decidable equality on t
//or, one can say unopteq in which case, F* will use an
//alternate, unoptimized hasEq scheme
//using the alternate scheme, we can, e.g., prove test2
//but cannot prove hasEq (t nat (fun x -> (y:nat{y > x} -> bool)))
unopteq type t (a:Type) (b:a -> Type) =
  | C: x:a -> y:b x -> t a b

let test2 _ = assert (hasEq (t nat (fun x -> y:nat{y > x})))

type t1 (a:Type) =
  | C1: x:a -> y:nat -> z:nat{z = y + 2} -> t1 a

let test3 = assert (hasEq (t1 bool))

let test4 = assert (hasEq (dtuple2 nat (fun x -> y:nat{y > x})))

assume type tp (t:Type0) : prop

type t2 (t:Type0{tp t}) =
  | Bad: t2 t

(*
 * hasEq (t3 a) depends on hasEq a, so the eqtype annotation fails
 *)
[@@expect_failure]
type t3 (a:Type0) :eqtype =
  | C3: x:a -> t3 a

type t4 (a:Type0) :eqtype =  //this succeeds, since independent of a, t4 hasEq
  | C4 : x:nat -> t4 a

(*
 * The eqtype annotation is honored on every type of a mutual bundle,
 * not only on its first one
 *)
[@@expect_failure [19]]
type t5 (a:Type0) = | C5 : x:a -> t5 a
and t6 (a:Type0) : eqtype = | C6 : x:a -> t6 a

type t7 (a:Type0) = | C7 : x:a -> t7 a
and t8 (a:Type0) : eqtype = | C8 : x:nat -> t8 a

type t9 (a:Type0) = | C9 : x:a -> t9 a


let _ = assert (hasEq (t9 bool))
(*
 * Reducing basic hasEq axioms in the normalizer
 *)
#push-options "--no_smt"
let test_1514 () =
  assert (hasEq int); assert (hasEq bool); assert (hasEq string); assert (hasEq unit);
  assert (hasEq (x:int{x > 2}))
#pop-options


(*
 * erasable inductives should not have hasEq
 * F* should also give an error if an erasable inductive is annotated with unopteq
 *)
[@@erasable]
noeq
type erasable_t =
  | C_erasable_t : erasable_t
  | D_erasable_t : erasable_t

[@@expect_failure]
let test (x:erasable_t{C_erasable_t? x}) (y:erasable_t{D_erasable_t? y}) : Tot (n:int{n == 1}) =
  if x = y then 0 else 1  //this would extract to if () = () then 0 else 1 if we allowed equality on erasable_t

[@@erasable; expect_failure]
unopteq type erasable_t2 =
  | C_erasable_2 : erasable_t2

(*
 * unopteq is restricted to non-recursive types.
 *)
let ge (a:Type) = FStar.Ghost.erased bool & a

[@@expect_failure [12]]
unopteq type ge_t = | GA : ge ge_t -> ge_t | GB : ge_t

[@@expect_failure [12]]
unopteq type pair_t = | PA : int & pair_t -> pair_t | PB : pair_t

[@@expect_failure [12]]
unopteq type higher_unopteq : Type u#1 = | Higher : higher_unopteq -> higher_unopteq

[@@expect_failure [12]]
unopteq type mutual_a = | MA : mutual_b -> mutual_a
and mutual_b = | MB : mutual_a -> mutual_b

(*
 * hasEq of an inductive whose soundness condition holds syntactically:
 * fields of parameter types, of other inductives applied to them, through
 * abbreviations, and recursive occurrences, directly or nested. These are
 * discharged without SMT queries, which [--no_smt] checks.
 *)
#push-options "--no_smt"
type he_u (a:Type) = | HeU : x:option a -> y:list a -> he_u a

let he_int = int
type he_ab = | HeAB : he_int -> he_ab

type he_pr (a:Type) (b:Type) = | HePr : a -> b -> nat -> he_pr a b

type he_tree (a:Type) = | HeLeaf : he_tree a | HeNode : he_tree a -> a -> he_tree a -> he_tree a

type he_rose (a:Type) = | HeRose : a -> list (he_rose a) -> he_rose a

(* Each of these needs its own unfolding. *)
let he_l1 = list int
let he_l2 = list he_l1
let he_l3 = option he_l2
let he_l4 = list he_l3
let he_l5 = option he_l4
let he_l6 = list he_l5
type he_deep = | HeDeep : he_l6 -> he_deep

(* The hasEq axiom of an unopteq type is about its fields, not its parameters:
   [hasEq int] does not give [hasEq (he_uo int)]. *)
unopteq type he_uo (a:Type) = | HeUO : (a -> int) -> he_uo a
[@@expect_failure]
type he_uses_uo = | HeUUO : he_uo int -> he_uses_uo

(* Only the axiom F* generated counts, not a user definition of its name. *)
let he_fun = int -> int
let he_fun__uu___haseq = ()
[@@expect_failure]
type he_uses_fun = | HeUFun : he_fun -> he_uses_fun

(* Mutual and indexed types, whose own occurrences are checked by parameter. *)
type he_m (a:Type0) = | HeM0 : he_m a | HeM : a -> he_n a -> he_m a
and he_n (a:Type0) = | HeN0 : he_n a | HeN : he_m a -> he_n a
type he_vec (a:Type0) : int -> Type0 =
  | HeVNil : he_vec a 0
  | HeVCons : #n:int -> a -> he_vec a n -> he_vec a (n + 1)

(* An abbreviation used twice is unfolded once, not once per use. *)
let he_p0 = int
let he_p1 = he_p0 & he_p0
let he_p2 = he_p1 & he_p1
let he_p3 = he_p2 & he_p2
let he_p4 = he_p3 & he_p3
let he_p5 = he_p4 & he_p4
let he_p6 = he_p5 & he_p5
let he_p7 = he_p6 & he_p6
let he_p8 = he_p7 & he_p7
let he_p9 = he_p8 & he_p8
let he_p10 = he_p9 & he_p9
let he_p11 = he_p10 & he_p10
let he_p12 = he_p11 & he_p11
let he_p13 = he_p12 & he_p12
let he_p14 = he_p13 & he_p13
let he_p15 = he_p14 & he_p14
let he_p16 = he_p15 & he_p15
let he_p17 = he_p16 & he_p16
let he_p18 = he_p17 & he_p17
let he_p19 = he_p18 & he_p18
let he_p20 = he_p19 & he_p19
let he_p21 = he_p20 & he_p20
let he_p22 = he_p21 & he_p21
let he_p23 = he_p22 & he_p22
let he_p24 = he_p23 & he_p23
type he_wide = | HeWide : he_p24 -> he_wide
#pop-options

let _ = assert (hasEq (he_u int))
let _ = assert (hasEq he_ab)
let _ = assert (hasEq (he_pr bool string))
let _ = assert (hasEq (he_tree int))
let _ = assert (hasEq (he_rose int))
let _ = assert (hasEq he_deep)

(* ... and where it does not: a field of function type, or of a noeq type,
   and an instance at a type without decidable equality. *)
[@@expect_failure [19]]
type he_fn (a:Type) = | HeFn : (a -> a) -> he_fn a

noeq type he_nf = | HeNF : f:(int -> int) -> he_nf
[@@expect_failure [19]]
type he_uses_nf = | HeUNF : he_nf -> he_uses_nf

type he_box (a:Type) = | HeBox : a -> he_box a
[@@expect_failure [19]]
let _ = assert (hasEq (he_box (int -> int)))
