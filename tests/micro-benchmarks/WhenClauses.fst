module WhenClauses

(* [when] clauses, in verified code *)

open FStar.Tactics.V2

(* The clause is known in its branch, and its negation in the later ones. *)
let positive (x:option int) : nat =
  match x with
  | Some y when y > 0 -> y
  | Some y -> assert (y <= 0); 0 - y
  | None -> 0

let abs (x:int) : y:nat{y == x \/ y == -x} =
  match x with
  | y when y >= 0 -> y
  | y -> -y

(* Exhaustiveness takes the clauses into account *)
let exhaustive (x:int) : int =
  match x with
  | y when y > 0 -> 1
  | y when y <= 0 -> 2

let exhaustive_ctor (x:either int bool) : int =
  match x with
  | Inl y when y > 0 -> 1
  | Inr b when b -> 2
  | Inl y when y <= 0 -> 3
  | Inr b when not b -> 4

[@@expect_failure [19]]
let not_exhaustive (x:int) : int =
  match x with
  | y when y > 0 -> 1

[@@expect_failure [19]]
let not_exhaustive_ctor (x:option int) : int =
  match x with
  | None -> 0
  | Some y when y > 0 -> 1
  | Some y when y < 0 -> 2

(* The clause does not hold after its branch *)
[@@expect_failure [19]]
let not_known (x:option int) : nat =
  match x with
  | Some y when y > 0 -> y
  | Some y -> y
  | None -> 0

(* The clause is checked knowing that the pattern matches, only *)
let pre (x:int) (y:option (z:int{z <> 0})) : int =
  match y with
  | Some z when x / z > 1 -> x / z
  | _ -> 0

let pre_scrutinee (l:list int) : int =
  match l with
  | _ :: _ when List.Tot.hd l > 0 -> List.Tot.hd l
  | _ -> 0

[@@expect_failure [19]]
let bad_pre (x y:int) : int =
  match y with
  | z when x / z > 1 -> 1
  | _ -> 0

(* Nested, disjunctive and dependent patterns *)
let nested (x:list (option int & int)) : int =
  match x with
  | (Some a, b) :: _ when a > b -> assert (a - b > 0); a - b
  | (Some a, b) :: tl -> assert (a <= b); b - a
  | _ -> 0

let disj (x:either int int) : nat =
  match x with
  | Inl y | Inr y when y >= 0 -> y
  | Inl y | Inr y -> -y

let dep (x:(n:nat & (i:int{i > n}))) : pos =
  match x with
  | (| n, i |) when i > n + 1 -> i - n - 1
  | (| n, i |) -> assert (i == n + 1); 1

(* Recursive calls in branches and clauses *)
let rec mem (x:int) (l:list int) : bool =
  match l with
  | [] -> false
  | hd :: tl when hd = x || mem x tl -> true
  | _ -> false

let rec mem_iff (x:int) (l:list int) : Lemma (mem x l <==> List.Tot.memP x l) =
  match l with
  | [] -> ()
  | _ :: tl -> mem_iff x tl

[@@expect_failure [19]]
let rec diverges (l:list int) : bool =
  match l with
  | hd :: tl when diverges l -> true
  | _ -> false

(* Ghost clauses make the match ghost *)
let ghost_when (x:Ghost.erased int) : GTot nat =
  match x with
  | y when Ghost.reveal y >= 0 -> Ghost.reveal y
  | _ -> 0

[@@expect_failure]
let ghost_when_tot (x:Ghost.erased int) (y:int) : Tot int =
  match y with
  | _ when Ghost.reveal x >= 0 -> 1
  | _ -> 0

[@@expect_failure]
let ill_typed_when (y:int) : int =
  match y with
  | z when z -> 1
  | _ -> 0

(* What the branches of an effectful match return is known after it *)
assume val dv_ge : x:int -> Dv (y:int{y >= x})

let effectful_branches (x:option int) : Dv unit =
  let r = match x with
    | Some y when y > 0 -> dv_ge y
    | _ -> dv_ge 1 in
  assert (r > 0)

let effectful_branches_scrutinee (x:int) : Dv unit =
  let r = match x with
    | y when y > 0 -> dv_ge y
    | y -> dv_ge (1 - y) in
  assert (r > 0);
  assert (r >= x)

[@@expect_failure [19]]
let effectful_branches_bad (x:int) : Dv unit =
  let r = match x with
    | y when y > 0 -> dv_ge y
    | y -> dv_ge y in
  assert (r > 0)

let returns_when (b:bool) (x:option int) : (if b then int else bool) =
  match x returns (if b then int else bool) with
  | Some y when b -> y
  | _ when b -> 0
  | _ -> true

(* Types may be defined with clauses *)
let ty (x:int) : Type0 =
  match x with
  | y when y > 0 -> int
  | _ -> bool

let of_ty (x:int) : ty x =
  match x with
  | y when y > 0 -> 17
  | _ -> true

(* Reduction, with both normalizers *)
let classify (x:option int) : int =
  match x with
  | Some y when y > 10 -> 1
  | Some y when y > 5 -> 2
  | Some 3 when true -> 3
  | None when false -> 4
  | _ -> 5

let _ = assert_norm (classify (Some 11) == 1)
let _ = assert_norm (classify (Some 7) == 2)
let _ = assert_norm (classify (Some 3) == 3)
let _ = assert_norm (classify None == 5)
let _ = assert (classify (Some 11) == 1) by (norm [delta; iota; zeta; primops; nbe]; trefl ())
let _ = assert (classify (Some 7) == 2) by (norm [delta; iota; zeta; primops; nbe]; trefl ())
let _ = assert (classify (Some 3) == 3) by (norm [delta; iota; zeta; primops; nbe]; trefl ())
let _ = assert (classify None == 5) by (norm [delta; iota; zeta; primops; nbe]; trefl ())

(* An undecided clause blocks the match *)
let stuck (x:int) (z:int) =
  match x with
  | y when y > z -> y - z
  | y -> z - y

let _ = assert (forall z. stuck 1 z == stuck 1 z /\ stuck 1 z >= 0) by (norm [delta; iota; zeta; primops; nbe])
let _ = assert (forall z. stuck 1 z >= 0) by (norm [delta; iota; zeta; primops])

[@@expect_failure]
let _ = assert (forall z. stuck 1 z == 1 - z) by (norm [delta; iota; zeta; primops; nbe])

(* Matches differing in their clauses only are different *)
[@@expect_failure]
let _ = assert (forall (x:int). (match x with | y when y > 0 -> 1 | _ -> 2) ==
                           (match x with | y when y > 1 -> 1 | _ -> 2)) by (let _ = forall_intro () in trefl ())

let _ = assert (forall (x:int). (match x with | y when y > 0 -> 1 | _ -> 2) ==
                           (match x with | z when z > 0 -> 1 | _ -> 2)) by (let _ = forall_intro () in trefl ())

(* The reflected syntax has no clauses; they are not silently dropped *)
let _ = assert True by (
  let t = `(match 0 with | y when y > 0 -> 1 | _ -> 2) in
  match FStar.Stubs.Reflection.V2.Builtins.inspect_ln t with
  | FStar.Stubs.Reflection.V2.Data.Tv_Unsupp -> trivial ()
  | _ -> fail "dropped the when clause")

(* and visiting a term preserves them *)
let _ = assert (forall (x:int). (match x with | y when y > 0 -> y | _ -> 1) > 0) by (
  change (visit_tm (fun t -> t) (cur_goal ())))

(* A clause is not a strictly positive position *)
assume val test (a:Type0) : bool

[@@expect_failure [3]]
noeq
type neg =
  | Neg : (match 0 with | _ when test neg -> int | _ -> bool) -> neg

(*** Effectful clauses *)

(* The effect of a clause is one of the match, and cannot be reifiable *)
assume val dv_bool : int -> Dv bool
assume val ml_bool : int -> FStar.All.ML bool

let effectful_when (y:int) : Dv int =
  match y with
  | z when dv_bool z -> 1
  | _ -> 0

let ml_when (x:option int) : FStar.All.ML nat =
  match x with
  | Some y when ml_bool y && y > 0 -> if y > 0 then y else 0
  | Some y when y > 0 -> y
  | Some y when ml_bool y -> assert (y <= 0); 0 - y
  | _ -> 0

[@@expect_failure]
let effectful_when_tot (y:int) : Tot int =
  match y with
  | z when dv_bool z -> 1
  | _ -> 0

[@@expect_failure]
let effectful_when_let (y:int) : Tot int =
  let r = match y with
    | z when dv_bool z -> 1
    | _ -> 0 in
  r

[@@expect_failure [236]]
let tac_when (y:int) : Tac int =
  match y with
  | z when (dump ""; true) -> 1
  | _ -> 0

(* Neither can that of the match *)
[@@expect_failure [236]]
let dv_when_tac_branch (y:int) : Tac int =
  match y with
  | z when dv_bool z -> dump ""; 1
  | _ -> 0

(* but such a match can be used in one with such an effect *)
let dv_when_in_tac (y:int) : Tac int =
  let r = match y with
    | z when dv_bool z -> 1
    | _ -> 0 in
  dump "";
  match r with
  | z when dv_bool z -> 1
  | _ -> 0

let dv_when_in_lambda (l:list int) : FStar.All.ML (list bool) =
  FStar.List.map (function | z when dv_bool z -> ml_bool z | _ -> false) l

(* The result of a clause is not known in its branch, or after it *)
[@@expect_failure [19; 19]]
let result_unknown (y:int) : Dv nat =
  match y with
  | z when (let b = dv_bool z in b && z >= 0) -> z
  | _ -> 0

[@@expect_failure [19; 19]]
let result_unknown_later (y:int) : Dv nat =
  match y with
  | z when (let b = dv_bool z in b || z >= 0) -> 0
  | z -> 0 - z

(* but the pattern matched, and earlier pure clauses failed *)
let pattern_known (x:option int) : Dv int =
  match x with
  | Some y when y > 0 -> y
  | Some y when dv_bool y -> assert (Some? x /\ y <= 0); Some?.v x
  | Some y -> assert (y <= 0); y
  | None -> 0

(* The branch may not be taken *)
[@@expect_failure [19]]
let not_exhaustive_dv (x:option int) : Dv int =
  match x with
  | None -> 0
  | Some y when dv_bool y -> 1

[@@expect_failure [19]]
let not_exhaustive_dv_var (x:int) : Dv int =
  match x with
  | y when dv_bool y -> 1
  | y when not (dv_bool y) -> 1

[@@expect_failure [19]]
let not_skipped (x:option int) : Dv unit =
  match x with
  | Some y when dv_bool y -> ()
  | _ -> assert (None? x)

(* What the type of the result says is known *)
assume val is_pos : x:int -> Dv (b:bool{b <==> x > 0})
assume val maybe_pos : x:int -> Dv (b:bool{b ==> x > 0})

let refined (x:option int) : Dv nat =
  match x with
  | Some y when is_pos y -> assert (y > 0); y
  | Some y -> assert (y <= 0); 0 - y
  | None -> 0

let refined_one_sided (x:int) : Dv nat =
  match x with
  | y when maybe_pos y -> y
  | _ -> 0

[@@expect_failure [19]]
let refined_one_sided_bad (x:int) : Dv nat =
  match x with
  | y when maybe_pos y -> y
  | y -> 0 - y

let refined_exhaustive (x:int) : Dv nat =
  match x with
  | y when is_pos y -> y
  | y when y <= 0 -> 0

(* What is known after the match *)
let after (x:option int) : Dv unit =
  let r = match x with
    | Some y when y > 5 -> dv_ge y
    | Some y when dv_bool y -> dv_ge 7
    | Some y when y > 3 -> dv_ge (y + 1)
    | Some y when dv_bool (y + 1) -> dv_ge 8
    | _ -> dv_ge 1 in
  assert (r > 0);
  assert (Some? x /\ Some?.v x > 3 ==> r > 4)

[@@expect_failure [19]]
let after_bad (x:option int) : Dv unit =
  let r = match x with
    | Some y when dv_bool y -> dv_ge 7
    | _ -> dv_ge 1 in
  assert (Some? x ==> r >= 7)

[@@expect_failure [19]]
let after_bad_2 (x:option int) : Dv unit =
  let r = match x with
    | Some y when dv_bool y -> dv_ge 1
    | _ -> dv_ge 7 in
  assert (r >= 7)

let after_wild (x:int) : Dv unit =
  let r = match x with
    | y when dv_bool y -> dv_ge y
    | y -> dv_ge (y + 1) in
  assert (r >= x)

let after_pure_branches (x:int) : Dv unit =
  let r : int = match x with
    | y when dv_bool y -> 1
    | _ -> 2 in
  assert (r > 0)

(* whose type may depend on what the clause says *)
assume val dv_div : x:int{x <> 0} -> Dv (y:int{y >= 100 / x})

let after_refined (x:int) : Dv int =
  let r = match x with
    | y when is_pos y -> dv_div y
    | _ -> dv_ge 1 in
  r

(* Such a match is only equal to itself *)
[@@expect_failure]
let _ = assert (forall (x:int). (fun () -> match x with | y when dv_bool y -> 1 | _ -> 2) ==
                           (fun () -> match x with | y when dv_bool y -> 2 | _ -> 2))
          by (let _ = forall_intro () in trefl ())
