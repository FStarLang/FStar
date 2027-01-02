(*
   Copyright 2024 Microsoft Research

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

module PulseCore.IndirectionTheory

open FStar.FunctionalExtensionality
let pred' #f (ff: functor u#a f) (n: nat) (knot_t: (m:nat {m<n} -> Type u#(a+1))) : Type u#(a+1) =
  restricted_t (m:nat {m<n}) fun m -> knot_t m ^-> prop

let f_ext #t #s (f g: restricted_t t s) (h: (x:t -> squash (f x == g x))) : squash (f == g) =
  introduce forall x. f x == g x with h x; extensionality _ _ f g

irreducible let irred_true : b:bool{b} = true // gadget to control unfolding

(* [k' ff] is used partially applied, as the [knot_t] argument of [pred'], and
   [k'_eq] below relies on the defining equation firing there. *)
[@@FStar.Attributes.smt_arity 2]
let rec k' #f (ff: functor u#a f) : nat -> Type u#(a+1) =
  fun n -> if irred_true then f (pred' ff n (k' ff)) else (assert False; Type u#a)

(* Named, so that the restriction of [k' ff] to [m < n] is the same term
   everywhere. *)
let k'_pred #f (ff: functor u#a f) (n: nat) : Type u#(a+1) = pred' ff n (k' ff)

let k'_eq #f (ff: functor u#a f) (n: nat) : squash (k' ff n == f (k'_pred ff n)) =
  norm_spec [delta_once [`%k'; `%k'_pred]; zeta_full; iota] (k' ff n)

let k'_unfold #f (#ff: functor u#a f) (#n: Ghost.erased nat) (x: k' ff n) : f (k'_pred ff n) =
  k'_eq ff n; x

let k'_fold #f (#ff: functor u#a f) (#n: Ghost.erased nat) (x: f (k'_pred ff n)) : k' ff n =
  k'_eq ff n; x

type knot_t #f (ff: functor f) = m: Ghost.erased nat & k' #f ff m

let unpack_pred #f (#ff: functor u#a f) n (x: k'_pred ff n) : predicate ff =
  on_dom (knot_t ff) #(fun _ -> prop) fun (|m, h|) -> if m < n then x m h else False

let pack_pred #f (#ff: functor u#a f) n (x: predicate ff) : k'_pred ff n =
  on_dom (m:nat {m<n}) fun m -> on_dom _ fun h -> x (| Ghost.hide m, h |)

let pack_unpack_pred #f (ff: functor u#a f) #n (x: k'_pred ff n) =
  f_ext (pack_pred n (unpack_pred n x)) x fun m ->
    f_ext (pack_pred n (unpack_pred n x) m) (x m) fun x -> ()

let level #f #ff x = dfst x
let pack #f #ff m x = (| m, k'_fold (ff.fmap (pack_pred #f #ff m) x) |)
let unpack #f #ff x = ff.fmap (unpack_pred (dfst x)) (k'_unfold (dsnd x))

let unpack_pack_pred #f (#ff: functor u#a f) (n:nat) (x: predicate ff) =
  f_ext ((unpack_pred n (pack_pred n x))) (approx n x) fun _ -> ()

let fmap_inverse #f (ff: functor u#a f) (#a #b:Type) (g: b -> a) (h: a -> b)
    (inv: (x:a -> squash (g (h x) == x))) (y: f a) : squash (ff.fmap g (ff.fmap h y) == y) =
  ff.fmap_comp a b a g h;
  f_ext (compose g h) id inv;
  ff.fmap_id a y;
  assert compose (ff.fmap g) (ff.fmap h) y == id y

let pack_unpack #f #ff (| n, h |) =
  let h' = k'_unfold h in
  fmap_inverse ff #(k'_pred ff n) #(predicate ff) (pack_pred n) (unpack_pred n) (pack_unpack_pred ff) h';
  assert pack n (unpack #f #ff (| n, h |)) == (| n, h |)

let unpack_pack #f #ff n h =
  ff.fmap_comp _ _ _ (unpack_pred n) (pack_pred #f #ff n);
  f_ext (compose (unpack_pred n) (pack_pred #f #ff n)) (approx n) fun x -> unpack_pack_pred n x
