module DelayedImplicits

(* The [delayed_implicits] normalization step leaves implicit arguments
   unnormalized, and normalizes explicit arguments as usual. *)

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
  let t = norm_term (delayed_implicits :: steps) (`naturals) in
  guard (term_eq (first_implicit t) (`nat)))

(* Without [delayed_implicits], it is unfolded to a refinement of [int]. *)
let _ = assert True by (
  let t = norm_term steps (`naturals) in
  guard (not (term_eq (first_implicit t) (`nat))))

let two : option nat = Some (1 + 1)
let two_value : option nat = Some 2

(* Explicit arguments are still normalized. A quoted literal would get a
   different universe instantiation, so compare against a definition. *)
let _ = assert True by (
  let t = strip (norm_term (delayed_implicits :: steps) (`two)) in
  let v = strip (norm_term [delta_only [`%two_value]] (`two_value)) in
  guard (term_eq t v))
