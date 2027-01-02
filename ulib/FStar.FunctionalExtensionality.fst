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

module FStar.FunctionalExtensionality

open FStar.Stubs.Tactics.V2.Builtins
open FStar.Stubs.Reflection.Types
open FStar.Stubs.Tactics.Types
open FStar.Tactics.Effect
(* we're early enough in the module stack that we need to reimplement
   a few of the tactic helpers *)
noextract
let try_with (f : unit -> Tac 'a) (h : exn -> Tac 'a) : Tac 'a =
    match catch f with
    | Inl e -> h e
    | Inr x -> x

noextract
let l_to_r (t:term) : Tac unit =
  ctrl_rewrite BottomUp
    (fun  _ -> true, Continue)
    (fun _ ->
      try t_apply_lemma false true t
      with _ -> t_trefl false)

let quantifier_as_lemma (#a:Type) (#b: a -> prop)
                        (f:squash (forall (x:a). b x))
                        (x:a)
    : Lemma (b x)
    = ()

let feq_eq (#a:Type) (#b:a -> Type) (f g:arrow a b) (sq_feq:squash (feq f g))
  : Lemma (f == g)
  = assert ((fun (x:a) -> f x) == (fun (x:a) -> g x))
       by (l_to_r (quote (quantifier_as_lemma sq_feq));
           t_trefl false);
    assert (f == (fun (x:a) -> f x));
    assert (g == (fun (x:a) -> g x))

let extensionality a b f g
  = introduce feq f g ==> f == g with feq_eq f g ()

let feq_g_eq (#a:Type) (#b:a -> Type) (f g:arrow_g a b) (sq_feq:squash (feq_g f g))
  : Lemma (f == g)
  = assert ((fun (x:a) -> f x) == (fun (x:a) -> g x))
       by (l_to_r (quote (quantifier_as_lemma sq_feq));
           t_trefl false);
    assert (f == (fun (x:a) -> f x));
    assert (g == (fun (x:a) -> g x))

let extensionality_g a b f g
  = introduce feq_g f g ==> f == g with feq_g_eq f g ()
