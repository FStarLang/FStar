module Bug2953

open FStar.Reflection
open FStar.Tactics.Effect

let f (t : term) : Tac (term) = t

noeq
type ty =  | A : bool -> term -> ty

let open_view (tv:ty) : Tac unit =
  match tv with
  | A recf body when recf=false ->
    let _ : term = f body in
    ()
  | _ -> ()

(* The effect of a when clause cannot be reifiable *)
assume val effectful : int -> Tac bool

[@@expect_failure [236]]
let effectful_when (x:int) : Tac int =
  match x with
  | y when effectful y -> 1
  | _ -> 0

(* A variable only used in the clause is printed *)
[@@expect_failure [19]]
let printed (x:int) : Lemma ((match x with | y when y > 0 -> 1 | _ -> 2) == 1) = ()
