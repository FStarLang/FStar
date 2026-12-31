module DotPatterns

(* Dot patterns are not tested at runtime, so a tactic may only use them for
   the parameters of an inductive, never for its fields. *)

module U32 = FStar.UInt32
open FStar.Tactics.V2

type t = | C : b:U32.t -> a:U32.t -> t

type box (a:Type) = | Box : v:a -> box a

let scrutinee () : Tac term =
  match List.Tot.rev (cur_vars ()) with
  | x :: _ -> binding_to_term x
  | _ -> fail "no var"

let fv_of (t:term) : Tac fv =
  match inspect t with
  | Tv_FVar fv | Tv_UInst fv _ -> fv
  | _ -> fail "not an fvar"

(* [match p with C .3ul .1ul -> C?.b p]: the branch would assume [p == C 3ul 1ul]
   while it runs for every [p]. *)
let match_dot_fields () : Tac unit =
  let pt = scrutinee () in
  let pat = Pat_Cons {head = fv_of (`C); univs = None;
                      subpats = [(Pat_Dot_Term {t = Some (`3ul)}, false);
                                 (Pat_Dot_Term {t = Some (`1ul)}, false)]} in
  let body = `(C?.b (`#pt) <: y:U32.t{y == 3ul}) in
  exact (pack (Tv_Match pt None [(pat, body)]))

[@@expect_failure [114]]
let f : (p:t -> y:U32.t{y == 3ul}) = fun p -> _ by (match_dot_fields ())

(* A dot pattern on the parameter of [box] is still fine. *)
let match_dot_param () : Tac unit =
  let pt = scrutinee () in
  let v : simple_binder = fresh_binder (`U32.t) in
  let pat = Pat_Cons {head = fv_of (`Box); univs = None;
                      subpats = [(Pat_Dot_Term {t = Some (`U32.t)}, true);
                                 (Pat_Var {v = binder_to_namedv v; sort = seal (`U32.t)}, false)]} in
  exact (pack (Tv_Match pt None [(pat, binder_to_term v)]))

let g : (p:box U32.t -> y:U32.t{y == Box?.v p}) = fun p -> _ by (match_dot_param ())
