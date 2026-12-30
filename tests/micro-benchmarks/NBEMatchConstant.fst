module NBEMatchConstant

(* NBE used to treat every scrutinee it did not recognize as definitely
different from a constant pattern, and so skipped branches that could match. *)

open FStar.Tactics.V2

let fst_is_one (p:int & int) : bool =
  match p with
  | (1, _) -> true
  | _ -> false

[@@expect_failure [228]]
let symbolic_component (x:int) : Lemma (fst_is_one (x, 0) == false) =
  assert (fst_is_one (x, 0) == false)
    by (norm [nbe; primops; delta; iota; zeta]; trefl ())

let matching_component () =
  assert (fst_is_one (1, 0) == true)
    by (norm [nbe; primops; delta; iota; zeta]; trefl ())

let different_component () =
  assert (fst_is_one (2, 0) == false)
    by (norm [nbe; primops; delta; iota; zeta]; trefl ())

(* [1ul] as a single constant, not an application of [__uint_to_t] *)
let k : FStar.UInt32.t =
  _ by (exact (pack (Tv_Const (C_MachineInt 1 (seal FStar.IntegerLiteral.Dec) Unsigned Int32))))

let k_is_one : bool =
  match k with
  | 1ul -> true
  | _ -> false

let k_is_two : bool =
  match k with
  | 2ul -> true
  | _ -> false

[@@expect_failure [228]]
let machine_int_wrong_branch () =
  assert (k_is_one == false)
    by (norm [nbe; primops; delta; iota; zeta]; trefl ())

let machine_int_match () =
  assert (k_is_one == true)
    by (norm [nbe; primops; delta; iota; zeta]; trefl ())

let machine_int_mismatch () =
  assert (k_is_two == false)
    by (norm [nbe; primops; delta; iota; zeta]; trefl ())
