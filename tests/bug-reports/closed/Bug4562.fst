module Bug4562

(* A local let rec is encoded to SMT as an uninterpreted symbol. Its name must
   identify the term: it used to be derived from a hash code only. *)

let left () : (r:nat{r == 21395}) =
  let rec go (m:nat) : (r:nat{r == 21395}) = 21395 in
  go 0

let right () : (r:nat{r == 35553}) =
  let rec go (m:nat) : (r:nat{r == 35553}) = 35553 in
  go 0

[@@expect_failure [19]]
let bug () : Lemma False =
  assert (left () == 21395);
  assert (right () == 35553);
  assert False

(* These two literals had the same hash code since small integers became their
   own hash code. *)
let left_big () : (r:nat{r == 4611686018427387906}) =
  let rec go (m:nat) : (r:nat{r == 4611686018427387906}) = 4611686018427387906 in
  go 0

let right_big () : (r:nat{r == 130990149767294770}) =
  let rec go (m:nat) : (r:nat{r == 130990149767294770}) = 130990149767294770 in
  go 0

[@@expect_failure [19]]
let bug_big () : Lemma False =
  assert (left_big () == 4611686018427387906);
  assert (right_big () == 130990149767294770);
  assert False

(* The symbol must also depend on the free universe variables of the term. *)
let univ (_:unit) : Type u#(a+1) =
  let rec go (n:nat) : Type u#(a+1) = Type u#a in
  go 0

let univ_0 () : Lemma (univ u#0 () == Type u#0) =
  assert_norm (univ u#0 () == Type u#0)
let univ_1 () : Lemma (univ u#1 () == Type u#1) =
  assert_norm (univ u#1 () == Type u#1)

[@@expect_failure [19]]
let bug_univ () : Lemma False = univ_0 (); univ_1 ()

(* Equal terms still share a symbol, whatever their bound variables are called. *)
let shared (n:nat) =
  assert ((let rec go (m:nat) : Dv nat = go n in go) ==
          (let rec loop (k:nat) : Dv nat = loop n in loop))

let univ_shared (_:unit) : Type u#(a+1) =
  let rec go (n:nat) : Type u#(a+1) = Type u#a in
  go 0
let univ_shared_ok () : Lemma (univ u#0 () == univ_shared u#0 ()) = ()

(* [range_of] observes the position of its argument, so these two are not equal. *)
let range_left () : FStar.Range.range =
  let rec go (n:nat) : FStar.Range.range = range_of 1 in
  go 0

let range_right () : FStar.Range.range =
  let rec go (n:nat) : FStar.Range.range = range_of 1 in
  go 0

[@@expect_failure [19]]
let bug_range () : Lemma (range_left () == range_right ()) = ()
