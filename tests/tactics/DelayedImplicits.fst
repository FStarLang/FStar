module DelayedImplicits

(* Implicit type arguments are delayed by default, and [force_implicits]
   opts back into normalizing them like explicit arguments. *)

open FStar.Tactics.V2

let steps = [weak; delta; zeta; iota; primops]

let rec strip (t:term) : Tac term =
  match inspect t with
  | Tv_AscribedT e _ _ _
  | Tv_AscribedC e _ _ _ -> strip e
  | _ -> t

let first_implicit (t:term) : Tac term =
  let _, args = collect_app (strip t) in
  match args with
  | (a, Q_Implicit) :: _ -> a
  | _ -> fail ("no implicit argument in " ^ term_to_string t)

let naturals : list nat = [1; 2]

(* The implicit type argument of [Cons] keeps the abbreviation [nat]. *)
let _ = assert True by (
  let t = norm_term steps (`naturals) in
  guard (term_eq (first_implicit t) (`nat)))

(* With [force_implicits], it is unfolded to a refinement of [int]. *)
let _ = assert True by (
  let t = norm_term (force_implicits :: steps) (`naturals) in
  match inspect (first_implicit t) with
  | Tv_Refine _ _ -> ()
  | _ -> fail "expected nat to unfold to a refinement")

let two : option nat = Some (1 + 1)
let two_value : option nat = Some 2

(* Explicit arguments are still normalized. A quoted literal would get a
   different universe instantiation, so compare against a definition. *)
let _ = assert True by (
  let t = strip (norm_term steps (`two)) in
  let v = strip (norm_term [delta_only [`%two_value]] (`two_value)) in
  guard (term_eq t v))

assume val indexed (#n:nat) (_:unit) : nat

let _ = assert True by (
  let t = norm_term steps (`(indexed #(1 + 1) ())) in
  guard (term_eq (first_implicit t) (`2)))

(* Other computationally irrelevant implicits are delayed too: erased
   values and proofs. *)
module E = FStar.Ghost

assume val with_erased (#n:E.erased nat) (_:unit) : nat
let erased_two : E.erased nat = E.hide (1 + 1)

let _ = assert True by (
  let t = norm_term steps (`(with_erased #erased_two ())) in
  guard (term_eq (first_implicit t) (`erased_two)))

let _ = assert True by (
  let t = norm_term (force_implicits :: steps) (`(with_erased #erased_two ())) in
  guard (not (term_eq (first_implicit t) (`erased_two))))

assume val with_proof (#_:squash (1 + 1 == 2)) (_:unit) : nat
let two_proof : squash (1 + 1 == 2) = ()

let _ = assert True by (
  let t = norm_term steps (`(with_proof #two_proof ())) in
  guard (term_eq (first_implicit t) (`two_proof)))
