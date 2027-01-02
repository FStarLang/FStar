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
module PulseCore.Semantics

module U = Pulse.Lib.Raise
module ST = PulseCore.HoareStateMonad
module NST = PulseCore.NondeterministicHoareStateMonad
module PNST = PulseCore.PartialNondeterministicHoareStateMonad
module F = FStar.FunctionalExtensionality

open FStar.Ghost
open FStar.FunctionalExtensionality
open PulseCore.PartialNondeterministicHoareStateMonad

/// We start by defining some basic notions for a commutative monoid.
///
/// We could reuse FStar.Algebra.CommMonoid, but this style with
/// quantifiers is more convenient for the proof done here.

let associative #a (f: a -> a -> a) =
  forall x y z. f x (f y z) == f (f x y) z

let commutative #a (f: a -> a -> a) =
  forall x y. f x y == f y x

let is_unit #a (x:a) (f:a -> a -> a) =
  forall y. f x y == y /\ f y x == y

(**
 * A state typeclass:
 *  - [s] is the type of states
 *  - [budget] is the amount of fuel needed to run actions on [s]
 *  - [pred] is the type of state assertions
 *  - [emp] is the empty state assertion
 *  - [star] is the separating conjunction of state assertions
 *  - [interp p s] is the interpretation of a state assertion [p] in a state [s]
 *  - [invariant] is an internal invariant that a caller can instantiate and is maintained
 *                by every action and the semantics as a whole
 *  - [laws] state that {pred, emp, star} are a commutative monoid
 *)
noeq
type state : Type u#(s + 1)= {
  s:Type u#s;
  budget: s -> GTot int;
  pred:Type u#s;
  emp: pred;
  star: pred -> pred -> pred;
  interp: pred -> s -> prop;
  invariant: s -> pred;
  laws: squash (associative star /\ commutative star /\ is_unit emp star);
}

(** [post a c] is a postcondition on [a]-typed result *)
let post (s:state) a = a ^-> s.pred

(**
 * Computations come in two grades [d:bool]:
 *  - [d = false]: total computations. Every action preserves (or increases)
 *    the budget, there is no [Delay] node, and every tree is a well-founded
 *    (possibly infinitely branching) data structure. Operations on these trees
 *    are total.
 *  - [d = true]: possibly divergent computations. Actions may consume one unit
 *    of budget, and [Delay] nodes allow arbitrary (Dv) unfolding.
 *)
let act_pre (st:state u#s) (p frame:st.pred) (s0:st.s) : prop =
  st.budget s0 > 0 /\ st.interp ((p `st.star` frame) `st.star` st.invariant s0) s0

let budget_ok (st:state u#s) (d:bool) (s0 s1:st.s) : prop =
  if d then st.budget s0 - st.budget s1 <= 1 else st.budget s1 >= st.budget s0

let act_post (st:state u#s) (d:bool) (p frame:st.pred) (s0 s1:st.s) : prop =
  budget_ok st d s0 s1 /\ st.interp ((p `st.star` frame) `st.star` st.invariant s1) s1

(** Actions are interpreted into a total, state-passing monad [st_sep].
    For grade [false], actions may not consume budget. *)
let st_sep_aux (st:state)
               (d:bool)
               (inv:st.s -> st.pred)
               (a:Type)
               (pre:st.pred)
               (post:a -> st.pred) =
  ST.st #(st.s) a
    (fun s0 -> st.budget s0 > 0 /\ st.interp (pre `st.star` inv s0) s0 )
    (fun s0 x s1 -> budget_ok st d s0 s1 /\ st.interp (post x `st.star` inv s1) s1)

let st_sep st d a pre post = st_sep_aux st d st.invariant a pre post

let pnst_sep (st:state u#s) (a:Type u#a) (prefuel postfuel: nat) (pre:st.pred) (post:a -> st.pred) =
  PNST.pnst #(st.s) a
    (fun s0 -> st.budget s0 >= prefuel /\ st.interp (pre `st.star` st.invariant s0) s0 )
    (fun _ x s1 -> st.budget s1 >= postfuel /\ st.interp (post x `st.star` st.invariant s1) s1)

(** [action st d a]: atomic actions are, intuitively, single steps of
 *  state-transforming computations.
 *  However, we augment them with two features:
 *   1. they have pre-condition [pre] and post-condition [post]
 *   2. their type guarantees that they are frameable
 *  Thanks to Matt Parkinson for suggesting to set up atomic actions
 *  as frame-preserving steps.
 *  Also see: https://www.microsoft.com/en-us/research/wp-content/uploads/2016/02/views.pdf
 *)
noeq
type action (st:state u#s) (d:bool) (a:Type u#a) : Type u#(max a s) = {
  pre: st.pred;
  post: post st a;
  step: (
    frame:st.pred ->
    st_sep st d a (st.star pre frame) 
                  (fun x -> st.star (post x) frame)
  )
 }
  
let as_post (#st:state u#s) (#a:Type u#a) (p:st.pred)
: post st a
= F.on_dom a (fun _ -> p)

(** [thread #st d p]: a forked thread, a result-free computation tree
 *  with precondition [p] and postcondition [emp].
 *
 *  Actions are represented as resumptions: an action node holds a total
 *  function that, given a frame and a suitable state, returns the next
 *  tree and the next state. The action's result type is hidden inside
 *  the closure, so the tree lives in the universe of the state.
 *)
noeq
type thread (#st:state u#s) (d:bool) : st.pred -> Type u#s =
  | TDone:
      thread d st.emp
  | TAct:
      #p:st.pred ->
      f:(frame:st.pred -> s0:st.s { act_pre st p frame s0 } -> Tot (tres d frame s0)) ->
      thread d p
  | TPar:
      #p0:st.pred ->
      #p:st.pred ->
      t0:thread d p0 ->
      k:thread d p ->
      thread d (p0 `st.star` p)
  | TDelay:
      #p:st.pred ->
      squash (d == true) ->
      th:(unit -> Dv (thread d p)) ->
      thread d p

and tres (#st:state u#s) (d:bool) : st.pred -> st.s -> Type u#s =
  | TRes:
      #frame:st.pred ->
      #s0:st.s ->
      #p:st.pred ->
      next:thread d p ->
      s1:st.s { act_post st d p frame s0 s1 } ->
      tres d frame s0

(** [tree #st d a q p]:
 *  A free monad for state and parallel composition with generic actions,
 *  and, at grade [true], divergence.
 *
 *  [a] and [q] are uniform, strictly positive parameters; only the
 *  precondition [p] is an index.
 *  
 *  Universe-polymorphic in both the state and result type,
 *  and no larger than either.
 *)
noeq
type tree (#st:state u#s) (d:bool)
          ([@@@strictly_positive] a:Type u#a)
          ([@@@strictly_positive] q:post st a)
  : st.pred -> Type u#(max s a) =
  | Ret:
      x:a ->
      tree d a q (q x)
  | Act:
      #p:st.pred ->
      f:(frame:st.pred -> s0:st.s { act_pre st p frame s0 } -> Tot (res d a q frame s0)) ->
      tree d a q p
  | Par: // runs t0 concurrently without waiting for it
      #p0:st.pred ->
      #p:st.pred ->
      t0:thread d p0 ->
      k:tree d a q p ->
      tree d a q (p0 `st.star` p)
  | Delay:
      #p:st.pred ->
      squash (d == true) ->
      th:(unit -> Dv (tree d a q p)) ->
      tree d a q p

and res (#st:state u#s) (d:bool)
        ([@@@strictly_positive] a:Type u#a)
        ([@@@strictly_positive] q:post st a)
  : st.pred -> st.s -> Type u#(max s a) =
  | Res:
      #frame:st.pred ->
      #s0:st.s ->
      #p:st.pred ->
      next:tree d a q p ->
      s1:st.s { act_post st d p frame s0 s1 } ->
      res d a q frame s0

(** [m #st d a pre post]: the computation type, with the usual argument order *)
let m (#st:state u#s) (d:bool) ([@@@strictly_positive] a:Type u#a) (pre:st.pred) ([@@@strictly_positive] post:post st a)
: Type u#(max s a)
= tree #st d a post pre

/// The semantics comes in two levels:
///
///   1. A single-step relation [step] which selects an atomic action to
///      execute in the tree of threads
///
///   2. A top-level driver [run] which repeatedly invokes [step]
///      until it returns with a result and final state.

noeq
type tstep_result (#st:state u#s) (d:bool) =
  | TStep: next:st.pred -> //precondition of the reduct
           t:thread #st d next -> //the reduct
           tstep_result #st d

noeq
type step_result (#st:state u#s) (d:bool) (a:Type u#a) (q:post st a) =
  | Step: next:st.pred -> //precondition of the reduct
          m:tree #st d a q next -> //the reduct
          step_result #st d a q

let budget_ok_fuel (st:state u#s) (d:bool) (s0 s1:st.s) (fuel:nat)
: Lemma (requires budget_ok st d s0 s1 /\ st.budget s0 >= fuel)
        (ensures st.budget s1 >= fuel - 1)
= ()

(**
 * [step_thread t frame]: Reduces a single step of thread [t], while framing
 * the assertion [frame]
 *)
let rec step_thread
    (#st:state u#s)
    (#d:bool)
    (#p:st.pred)
    (t:thread #st d p)
    (frame:st.pred)
    (fuel: erased pos)
: Tot (pnst_sep st
        (tstep_result #st d)
        fuel (fuel - 1)
        (p `st.star` frame)
        (fun x -> TStep?.next x `st.star` frame))
      (decreases t)
= match t with
  | TDone ->
    weaken <| return <| TStep st.emp TDone
  | TAct f ->
    let s : ST.st #st.s (tstep_result #st d)
              (fun s0 -> st.budget s0 >= fuel /\ st.interp ((p `st.star` frame) `st.star` st.invariant s0) s0)
              (fun _ x s1 -> st.budget s1 >= fuel - 1 /\ st.interp ((TStep?.next x `st.star` frame) `st.star` st.invariant s1) s1)
      = fun s0 ->
          let r = f frame s0 in
          (TStep _ (TRes?.next r), TRes?.s1 r)
    in
    weaken <| PNST.lift <| NST.lift s
  | TPar #_ #_ #p0 #pk t0 k ->
    let choose (b:bool)
    : pnst_sep st
        (tstep_result #st d) fuel (fuel-1)
        (p `st.star` frame)
        (fun x -> (TStep?.next x `st.star` frame))
    = if b
      then weaken <| 
           bind (step_thread t0 (pk `st.star` frame) fuel)
                (fun x -> return <| TStep _ <| TPar (TStep?.t x) k)
      else weaken <| 
           bind (step_thread k (p0 `st.star` frame) fuel)
                (fun x -> return <| TStep _ <| TPar t0 (TStep?.t x))
    in
    weaken <| bind (lift <| NST.flip()) choose 
  | TDelay _ th ->
    let k (_:unit)
    : Dv (pnst_sep st (tstep_result #st d) fuel (fuel - 1)
                   (p `st.star` frame)
                   (fun x -> TStep?.next x `st.star` frame))
    = let t' = th () in
      weaken <| return <| TStep _ t'
    in
    weaken <| bind (return ()) k

(**
 * [step f frame]: Reduces a single step of [f], while framing
 * the assertion [frame]
 *)
let rec step 
    (#st:state u#s)
    (#d:bool)
    (#p:st.pred)
    (#a:Type u#a)
    (#q:post st a)
    (f:tree #st d a q p)
    (frame:st.pred)
    (fuel: erased pos)
: Tot (pnst_sep st
        (step_result d a q)
        fuel (fuel - 1)
        (p `st.star` frame)
        (fun x -> Step?.next x `st.star` frame))
      (decreases f)
= match f with
  | Ret x -> 
    weaken <| return <| Step (q x) (Ret x)
  | Act f ->
    let s : ST.st #st.s (step_result d a q)
              (fun s0 -> st.budget s0 >= fuel /\ st.interp ((p `st.star` frame) `st.star` st.invariant s0) s0)
              (fun _ x s1 -> st.budget s1 >= fuel - 1 /\ st.interp ((Step?.next x `st.star` frame) `st.star` st.invariant s1) s1)
      = fun s0 ->
          let r = f frame s0 in
          (Step _ (Res?.next r), Res?.s1 r)
    in
    weaken <| PNST.lift <| NST.lift s
  | Par #_ #_ #_ #_ #pre0 #prek TDone k ->
    weaken <| return <| Step prek k
  | Par #_ #_ #_ #_ #pre0 #prek t0 k ->
    let choose (b:bool)
    : pnst_sep st
        (step_result d a q) fuel (fuel-1)
        (p `st.star` frame)
        (fun x -> (Step?.next x `st.star` frame))
    = if b
      then weaken <| 
           bind (step_thread t0 (prek `st.star` frame) fuel)
                (fun x -> return <| Step _ <| Par (TStep?.t x) k)
      else weaken <| 
           bind (step k (pre0 `st.star` frame) fuel)
                (fun x -> return <| Step _ <| Par t0 (Step?.m x))
    in
    weaken <| bind (lift <| NST.flip()) choose 
  | Delay _ th ->
    let k (_:unit)
    : Dv (pnst_sep st (step_result d a q) fuel (fuel - 1)
                   (p `st.star` frame)
                   (fun x -> Step?.next x `st.star` frame))
    = let f' = th () in
      weaken <| return <| Step _ f'
    in
    weaken <| bind (return ()) k

let rec loop #t () : Dv t = loop ()

(** The main partial correctness result:
 *    m computations can be interpreted into pnst_sep computations 
 *)    
let rec run (#st:state u#s) 
            (#d:bool)
            (#pre:st.pred)
            (#a:Type u#a) 
            (#post:post st a)
            (f:m d a pre post)
            (fuel: nat)
: Dv (pnst_sep st a fuel 0 pre post)
= match f with
  | Ret x -> 
    weaken <| return x
  | _ ->
    if fuel = 0 then loop () else
    let k (s:step_result d a post)
    : Dv (pnst_sep st a (fuel - 1) 0 (Step?.next s `st.star` st.emp) post)
    = let Step _ f = s in
      weaken (run f (fuel - 1))
    in
    weaken <| bind (step f st.emp fuel) k
    
let tape = nat -> bool
(** The main partial correctness result:
 *    m computations can be interpreted into nmst_sep computations 
 *)    
let run_alt (#st:state u#s) 
            (#d:bool)
            (#pre:st.pred)
            (#a:Type u#a) 
            (#post:post st a)
            (f:m d a pre post)
            (s0:st.s { st.interp (st.star pre (st.invariant s0)) s0 })
            (t:tape)
            (fuel: nat { st.budget s0 >= fuel })
: Dv (res:(a & st.s) { st.interp (st.star (post res._1) (st.invariant res._2)) res._2 })
= let (x, s, _) = repr (run f fuel) s0 t 0 in
  (x, s)

(** [return]: easy, just use Ret *)
let ret (#st:state) (#d:bool) (#a:Type) (x:a) (post:post st a)
  : m d a (post x) post
  = Ret x

(** Lifting an action into a computation *)
let act
    (#st:state u#s)
    (#d:bool)
    (#t:Type u#a)
    (a:action st d t)
: m d t a.pre a.post
= Act (fun frame s0 ->
    let (x, s1) = a.step frame s0 in
    Res #st #d #t #a.post #frame #s0 #(a.post x) (Ret x) s1)

(** Lifting a total computation into a possibly divergent one *)
let rec lift_thread (#st:state u#s) (#p:st.pred) (t:thread #st false p)
: Tot (thread #st true p) (decreases t)
= match t with
  | TDone -> TDone
  | TAct f ->
    TAct (fun frame s0 ->
      assert (f frame s0 << t);
      let r = f frame s0 in
      TRes (lift_thread (TRes?.next r)) (TRes?.s1 r))
  | TPar t0 k -> TPar (lift_thread t0) (lift_thread k)

let rec lift_tree (#st:state u#s) (#a:Type u#a) (#q:post st a) (#p:st.pred)
                  (f:tree #st false a q p)
: Tot (tree #st true a q p) (decreases f)
= match f with
  | Ret x -> Ret x
  | Act g ->
    Act (fun frame s0 ->
      assert (g frame s0 << f);
      let r = g frame s0 in
      Res (lift_tree (Res?.next r)) (Res?.s1 r))
  | Par t0 k -> Par (lift_thread t0) (lift_tree k)

let lift (#st:state u#s) (#a:Type u#a) (#pre:st.pred) (#post:post st a)
         (f:m false a pre post)
: m true a pre post
= lift_tree f

(**
 * [bind]: sequential composition works by pushing `g` into the continuation
 * at each node, finally applying it at the terminal `Ret`.
 * Forked threads are untouched.
 *)
let rec bind_tot
     (#st:state u#s)
     (#a:Type u#a)
     (#b:Type u#b)
     (#p:st.pred)
     (#q:post st a)
     (#r:post st b)
     (f:m false a p q)
     (g: (x:a -> m false b (q x) r))
  : Tot (m false b p r) (decreases f)
  = match f with
    | Ret x -> g x
    | Act k ->
      Act (fun frame s0 ->
        assert (k frame s0 << f);
        let rs = k frame s0 in
        Res (bind_tot (Res?.next rs) g) (Res?.s1 rs))
    | Par t0 k ->
      Par t0 (bind_tot k g)

let rec bind_dv
     (#st:state u#s)
     (#a:Type u#a)
     (#b:Type u#b)
     (#p:st.pred)
     (#q:post st a)
     (#r:post st b)
     (f:m true a p q)
     (g: (x:a -> Dv (m true b (q x) r)))
  : Dv (m true b p r)
  = match f with
    | Ret x -> g x
    | Act k ->
      Act (fun frame s0 ->
        let rs = k frame s0 in
        Res (Delay #st #true #b #r () (fun _ -> bind_dv (Res?.next rs) g)) (Res?.s1 rs))
    | Par t0 k ->
      Par t0 (bind_dv k g)
    | Delay _ th ->
      Delay () (fun _ -> bind_dv (th ()) g)

(** A total bind for divergent computations, delaying all the work *)
let bind_div
     (#st:state u#s)
     (#a:Type u#a)
     (#b:Type u#b)
     (#p:st.pred)
     (#q:post st a)
     (#r:post st b)
     (f:m true a p q)
     (g: (x:a -> Dv (m true b (q x) r)))
  : m true b p r
  = Delay () (fun _ -> bind_dv f g)

let par_frame (#st:state u#s) (#d:bool) (#a:Type u#a) (#q:post st a)
              (#p0 #pk #fr:st.pred)
              (t0:thread #st d p0)
              (k:tree #st d a q (pk `st.star` fr))
: tree #st d a q ((p0 `st.star` pk) `st.star` fr)
= let _ : squash (associative st.star) = st.laws in
  assert ((p0 `st.star` pk) `st.star` fr == p0 `st.star` (pk `st.star` fr));
  coerce_eq () (Par t0 k)

/// Computations can be framed: we just thread the frame through the
/// entire computation, passing it over every (frameable) action.
/// Forked threads are untouched.
let rec frame_tot (#st:state u#s)
              (#a:Type u#a)
              (#p:st.pred)
              (#q:post st a)
              (fr:st.pred)
              (f:m false a p q)
   : Tot (m false a (p `st.star` fr) (F.on_dom a (fun x -> q x `st.star` fr))) (decreases f)
   = match f with
     | Ret x -> Ret x
     | Act k ->
       Act (fun frame s0 ->
         assert (k (fr `st.star` frame) s0 << f);
         let rs = k (fr `st.star` frame) s0 in
         Res (frame_tot fr (Res?.next rs)) (Res?.s1 rs))
     | Par #_ #_ #_ #_ #p0 #pk t0 k ->
       let k' = frame_tot fr k in
       par_frame t0 k'

let rec frame_dv (#st:state u#s)
              (#a:Type u#a)
              (#p:st.pred)
              (#q:post st a)
              (fr:st.pred)
              (f:m true a p q)
   : Dv (m true a (p `st.star` fr) (F.on_dom a (fun x -> q x `st.star` fr)))
   = match f with
     | Ret x -> Ret x
     | Act k ->
       Act (fun frame s0 ->
         let rs = k (fr `st.star` frame) s0 in
         Res (Delay () (fun _ -> frame_dv fr (Res?.next rs))) (Res?.s1 rs))
     | Par #_ #_ #_ #_ #p0 #pk t0 k ->
       let k' = frame_dv fr k in
       par_frame t0 k'
     | Delay _ th ->
       Delay () (fun _ -> frame_dv fr (th ()))

let frame_div (#st:state u#s)
              (#a:Type u#a)
              (#p:st.pred)
              (#q:post st a)
              (fr:st.pred)
              (f:m true a p q)
   : m true a (p `st.star` fr) (F.on_dom a (fun x -> q x `st.star` fr))
   = Delay () (fun _ -> frame_dv fr f)

(** Homomorphisms on assertions that commute with star and emp can be
    applied to an entire computation (including its forked threads), provided
    they can be applied to each action step. Steps are presented
    generically, with the result type [r] and post-assertion [post]. *)
let step_fn (st:state u#s) (d:bool) (r:Type u#r) (p:st.pred) (post:r -> st.pred) =
  frame:st.pred -> s0:st.s { act_pre st p frame s0 } ->
    Tot (x:r & s1:st.s { act_post st d (post x) frame s0 s1 })

let is_hom (#st:state u#s) (hom:st.pred -> st.pred) =
  hom st.emp == st.emp /\ (forall x y. hom (x `st.star` y) == hom x `st.star` hom y)

let hom_fn (st:state u#s) (d:bool) (hom:st.pred -> st.pred) =
  #r:Type u#r -> #p:st.pred -> #post:(r -> st.pred) ->
  step_fn st d r p post ->
  step_fn st d r (hom p) (fun x -> hom (post x))

let rec apply_hom_thread_tot (#st:state u#s)
              (hom: st.pred -> st.pred { is_hom hom })
              (hom_act: hom_fn u#s u#s st false hom)
              (#p:st.pred)
              (t:thread #st false p)
   : Tot (thread #st false (hom p)) (decreases t)
   = match t with
     | TDone -> TDone
     | TAct f ->
       let g : step_fn st false (p':st.pred & thread #st false (hom p')) p (fun x -> dfst x) =
         fun frame s0 ->
           assert (f frame s0 << t);
           let rs = f frame s0 in
           (| (| _, apply_hom_thread_tot hom hom_act (TRes?.next rs) |), TRes?.s1 rs |)
       in
       TAct (fun frame s0 ->
         let (| (| p', t' |), s1 |) = hom_act g frame s0 in
         TRes #st #false #frame #s0 #(hom p') t' s1)
     | TPar t0 k ->
       TPar (apply_hom_thread_tot hom hom_act t0) (apply_hom_thread_tot hom hom_act k)

let rec apply_hom_tot (#st:state u#s)
              (hom: st.pred -> st.pred { is_hom hom })
              (hom_act: hom_fn u#s u#(max s a) st false hom)
              (hom_thread: hom_fn u#s u#s st false hom)
              (#a:Type u#a)
              (#p:st.pred)
              (#q:post st a)
              (f:m false a p q)
   : Tot (m false a (hom p) (F.on_dom a (fun x -> hom (q x)))) (decreases f)
   = match f with
     | Ret x -> Ret x
     | Act k ->
       let q' : post st a = F.on_dom a (fun x -> hom (q x)) in
       let g : step_fn st false (p':st.pred & tree #st false a q' (hom p')) p (fun x -> dfst x) =
         fun frame s0 ->
           assert (k frame s0 << f);
           let rs = k frame s0 in
           (| (| _, apply_hom_tot hom hom_act hom_thread (Res?.next rs) |), Res?.s1 rs |)
       in
       Act (fun frame s0 ->
         let (| (| p', f' |), s1 |) = hom_act g frame s0 in
         Res #st #false #a #q' #frame #s0 #(hom p') f' s1)
     | Par t0 k ->
       Par (apply_hom_thread_tot hom hom_thread t0) (apply_hom_tot hom hom_act hom_thread k)

let rec apply_hom_thread_dv (#st:state u#s)
              (hom: st.pred -> st.pred { is_hom hom })
              (hom_act: hom_fn u#s u#s st true hom)
              (#p:st.pred)
              (t:thread #st true p)
   : Dv (thread #st true (hom p))
   = match t with
     | TDone -> TDone
     | TAct f ->
       let g : step_fn st true (p':st.pred & thread #st true (hom p')) p (fun x -> dfst x) =
         fun frame s0 ->
           let rs = f frame s0 in
           let t' : thread #st true (hom (TRes?.p rs)) =
             TDelay () (fun _ -> apply_hom_thread_dv hom hom_act (TRes?.next rs)) in
           (| (| TRes?.p rs, t' |), TRes?.s1 rs |)
       in
       TAct (fun frame s0 ->
         let (| (| p', t' |), s1 |) = hom_act g frame s0 in
         TRes #st #true #frame #s0 #(hom p') t' s1)
     | TPar t0 k ->
       TPar (apply_hom_thread_dv hom hom_act t0) (apply_hom_thread_dv hom hom_act k)
     | TDelay _ th ->
       TDelay () (fun _ -> apply_hom_thread_dv hom hom_act (th ()))

let rec apply_hom_dv (#st:state u#s)
              (hom: st.pred -> st.pred { is_hom hom })
              (hom_act: hom_fn u#s u#(max s a) st true hom)
              (hom_thread: hom_fn u#s u#s st true hom)
              (#a:Type u#a)
              (#p:st.pred)
              (#q:post st a)
              (f:m true a p q)
   : Dv (m true a (hom p) (F.on_dom a (fun x -> hom (q x))))
   = match f with
     | Ret x -> Ret x
     | Act k ->
       let q' : post st a = F.on_dom a (fun x -> hom (q x)) in
       let g : step_fn st true (p':st.pred & tree #st true a q' (hom p')) p (fun x -> dfst x) =
         fun frame s0 ->
           let rs = k frame s0 in
           let f' : tree #st true a q' (hom (Res?.p rs)) =
             Delay () (fun _ -> apply_hom_dv hom hom_act hom_thread (Res?.next rs)) in
           (| (| Res?.p rs, f' |), Res?.s1 rs |)
       in
       Act (fun frame s0 ->
         let (| (| p', f' |), s1 |) = hom_act g frame s0 in
         Res #st #true #a #q' #frame #s0 #(hom p') f' s1)
     | Par t0 k ->
       Par (apply_hom_thread_dv hom hom_thread t0) (apply_hom_dv hom hom_act hom_thread k)
     | Delay _ th ->
       Delay () (fun _ -> apply_hom_dv hom hom_act hom_thread (th ()))

(**
 * [fork]: Parallel execution using fork.
 * A unit computation with postcondition emp becomes a thread
 * (structurally, for total computations), placed in a `Par` node with
 * `Ret` as its continuation.
 **)
let rec to_thread_tot (#st:state u#s) (#p:st.pred) (f:m false unit p (as_post st.emp))
: Tot (thread #st false p) (decreases f)
= match f with
  | Ret _ -> TDone
  | Act k ->
    TAct (fun frame s0 ->
      assert (k frame s0 << f);
      let rs = k frame s0 in
      TRes (to_thread_tot (Res?.next rs)) (Res?.s1 rs))
  | Par t0 k -> TPar t0 (to_thread_tot k)

let rec to_thread_dv (#st:state u#s) (#p:st.pred) (f:m true unit p (as_post st.emp))
: Dv (thread #st true p)
= match f with
  | Ret _ -> TDone
  | Act k ->
    TAct (fun frame s0 ->
      let rs = k frame s0 in
      TRes (TDelay () (fun _ -> to_thread_dv (Res?.next rs))) (Res?.s1 rs))
  | Par t0 k -> TPar t0 (to_thread_dv k)
  | Delay _ th -> TDelay () (fun _ -> to_thread_dv (th ()))

let fork_tot (#st:state u#s) #p0 (f:m false unit p0 (as_post st.emp))
 : m false unit p0 (as_post st.emp)
 = Par (to_thread_tot f) (Ret ())

let fork_div (#st:state u#s) #p0 (f:m true unit p0 (as_post st.emp))
 : m true unit p0 (as_post st.emp)
 = Par (TDelay () (fun _ -> to_thread_dv f)) (Ret ())

let conv (#st:state u#s) (d:bool) (a:Type u#a)
         (#p:st.pred)
         (#q:post st a)
         (q':post st a { forall x. q x == q' x })
: Lemma (m d a p q == m d a p q')
= F.extensionality _ _ q q'

(*** Total correctness for grade-false computations ***)

/// Grade-false trees are well-founded, and every action preserves the
/// budget. So, under any scheduler (tape), and from any state with a
/// positive budget, a total computation runs to completion, with no fuel
/// and no possibility of looping.
///
/// The proof defines a one-step reduction relation on configurations
/// (a precondition paired with a tree), shows that every configuration is
/// accessible (by product induction for parallel composition), and then
/// runs the scheduler by well-founded recursion on the accessibility proof.

let tcfg (st:state u#s) : Type u#s = (p:st.pred & thread #st false p)
let cfg (st:state u#s) (a:Type u#a) (q:post st a) : Type u#(max s a) = (p:st.pred & tree #st false a q p)

noeq
type tred (#st:state u#s) : tcfg st -> tcfg st -> Type u#s =
  | TRAct:
      #p:st.pred ->
      f:(frame:st.pred -> s0:st.s { act_pre st p frame s0 } -> Tot (tres #st false frame s0)) ->
      frame:st.pred ->
      s0:st.s { act_pre st p frame s0 } ->
      tred (| TRes?.p (f frame s0), TRes?.next (f frame s0) |) (| p, TAct f |)
  | TRDoneL:
      #p:st.pred ->
      k:thread #st false p ->
      tred (| p, k |) (| st.emp `st.star` p, TPar TDone k |)
  | TRDoneR:
      #p0:st.pred ->
      t0:thread #st false p0 ->
      tred (| p0, t0 |) (| p0 `st.star` st.emp, TPar t0 TDone |)
  | TRParL:
      #p0:st.pred -> #p0':st.pred -> #p:st.pred ->
      #t0:thread #st false p0 -> #t0':thread #st false p0' ->
      k:thread #st false p ->
      tred (| p0', t0' |) (| p0, t0 |) ->
      tred (| p0' `st.star` p, TPar t0' k |) (| p0 `st.star` p, TPar t0 k |)
  | TRParR:
      #p0:st.pred -> #p:st.pred -> #p':st.pred ->
      t0:thread #st false p0 ->
      #k:thread #st false p -> #k':thread #st false p' ->
      tred (| p', k' |) (| p, k |) ->
      tred (| p0 `st.star` p', TPar t0 k' |) (| p0 `st.star` p, TPar t0 k |)

noeq
type red (#st:state u#s) (#a:Type u#a) (#q:post st a) : cfg st a q -> cfg st a q -> Type u#(max s a) =
  | RAct:
      #p:st.pred ->
      f:(frame:st.pred -> s0:st.s { act_pre st p frame s0 } -> Tot (res #st false a q frame s0)) ->
      frame:st.pred ->
      s0:st.s { act_pre st p frame s0 } ->
      red (| Res?.p (f frame s0), Res?.next (f frame s0) |) (| p, Act f |)
  | RDone:
      #p:st.pred ->
      k:tree #st false a q p ->
      red (| p, k |) (| st.emp `st.star` p, Par TDone k |)
  | RParL:
      #p0:st.pred -> #p0':st.pred -> #p:st.pred ->
      #t0:thread #st false p0 -> #t0':thread #st false p0' ->
      k:tree #st false a q p ->
      tred (| p0', t0' |) (| p0, t0 |) ->
      red (| p0' `st.star` p, Par t0' k |) (| p0 `st.star` p, Par t0 k |)
  | RParR:
      #p0:st.pred -> #p:st.pred -> #p':st.pred ->
      t0:thread #st false p0 ->
      #k:tree #st false a q p -> #k':tree #st false a q p' ->
      red (| p', k' |) (| p, k |) ->
      red (| p0 `st.star` p', Par t0 k' |) (| p0 `st.star` p, Par t0 k |)

(** Accessibility, in Type, so that the scheduler can recurse on it *)
noeq
type acc (#t:Type u#t) (r:t -> t -> Type u#t) (x:t) : Type u#t =
  | AccIntro : (y:t -> r y x -> acc r y) -> acc r x

let rec tacc_par (#st:state u#s) (#p0 #p:st.pred)
  (t0:thread #st false p0) (k:thread #st false p)
  (h0:acc (tred #st) (| p0, t0 |)) (hk:acc (tred #st) (| p, k |))
: Tot (acc (tred #st) (| p0 `st.star` p, TPar t0 k |)) (decreases %[h0; hk])
= AccIntro (fun (y:tcfg st) (r:tred y (| p0 `st.star` p, TPar t0 k |)) ->
    match r with
    | TRDoneL _ -> hk
    | TRDoneR _ -> h0
    | TRParL #_ #_ #p0' #_ #_ #t0' _ r0 ->
      let AccIntro f0 = h0 in
      tacc_par t0' k (f0 (| p0', t0' |) r0) hk
    | TRParR #_ #_ #_ #p' _ #_ #k' rk ->
      let AccIntro fk = hk in
      tacc_par t0 k' h0 (fk (| p', k' |) rk))

let rec tred_wf (#st:state u#s) (#p:st.pred) (t:thread #st false p)
: Tot (acc (tred #st) (| p, t |)) (decreases t)
= match t with
  | TDone -> AccIntro (fun (y:tcfg st) (r:tred y (| p, t |)) -> false_elim ())
  | TAct f ->
    AccIntro (fun (y:tcfg st) (r:tred y (| p, t |)) ->
      let TRAct _ frame s0 = r in
      assert (f frame s0 << t);
      tred_wf (TRes?.next (f frame s0)))
  | TPar t0 k -> tacc_par t0 k (tred_wf t0) (tred_wf k)

let rec acc_par (#st:state u#s) (#a:Type u#a) (#q:post st a) (#p0 #p:st.pred)
  (t0:thread #st false p0) (k:tree #st false a q p)
  (h0:acc (tred #st) (| p0, t0 |)) (hk:acc (red #st #a #q) (| p, k |))
: Tot (acc (red #st #a #q) (| p0 `st.star` p, Par t0 k |)) (decreases %[h0; hk])
= AccIntro (fun (y:cfg st a q) (r:red y (| p0 `st.star` p, Par t0 k |)) ->
    match r with
    | RDone _ -> hk
    | RParL #_ #_ #_ #_ #p0' #_ #_ #t0' _ r0 ->
      let AccIntro f0 = h0 in
      acc_par t0' k (f0 (| p0', t0' |) r0) hk
    | RParR #_ #_ #_ #_ #_ #p' _ #_ #k' rk ->
      let AccIntro fk = hk in
      acc_par t0 k' h0 (fk (| p', k' |) rk))

let rec red_wf (#st:state u#s) (#a:Type u#a) (#q:post st a) (#p:st.pred) (t:tree #st false a q p)
: Tot (acc (red #st #a #q) (| p, t |)) (decreases t)
= match t with
  | Ret _ -> AccIntro (fun (y:cfg st a q) (r:red y (| p, t |)) -> false_elim ())
  | Act f ->
    AccIntro (fun (y:cfg st a q) (r:red y (| p, t |)) ->
      let RAct _ frame s0 = r in
      assert (f frame s0 << t);
      red_wf (Res?.next (f frame s0)))
  | Par t0 k -> acc_par t0 k (tred_wf t0) (red_wf k)

(** One total scheduler step, in the nondeterministic (but total) state monad.
    The budget never decreases. *)
let nst_sep (st:state u#s) (a:Type u#a) (pre:st.pred) (post:a -> st.pred) =
  NST.nst #(st.s) a
    (fun s0 -> st.budget s0 > 0 /\ st.interp (pre `st.star` st.invariant s0) s0)
    (fun s0 x s1 -> st.budget s1 >= st.budget s0 /\ st.interp (post x `st.star` st.invariant s1) s1)

let tstep_t (#st:state u#s) (#p:st.pred) (t:thread #st false p) =
  c:tcfg st & tred c (| p, t |)

// With ifuel 1, some goals loop in Z3 until they reach the rlimit.
#push-options "--initial_ifuel 2"
let rec tstep_tot (#st:state u#s) (#p:st.pred)
  (t:thread #st false p { ~(TDone? t) })
  (frame:st.pred)
: Tot (nst_sep st (tstep_t t) (p `st.star` frame) (fun x -> dfst (dfst x) `st.star` frame))
      (decreases t)
= let _ : squash (associative st.star /\ commutative st.star /\ is_unit st.emp st.star) = st.laws in
  match t with
  | TAct f ->
    let s : ST.st #st.s (tstep_t t)
              (fun s0 -> st.budget s0 > 0 /\ st.interp ((p `st.star` frame) `st.star` st.invariant s0) s0)
              (fun s0 x s1 -> st.budget s1 >= st.budget s0 /\
                st.interp ((dfst (dfst x) `st.star` frame) `st.star` st.invariant s1) s1)
      = fun s0 ->
          let r = f frame s0 in
          ((| (| _, TRes?.next r |), TRAct f frame s0 |), TRes?.s1 r)
    in
    NST.weaken (NST.lift s)
  | TPar #_ #_ #p0 #pk TDone k ->
    NST.weaken (NST.return #_ #(tstep_t t) (| (| pk, k |), TRDoneL k |))
  | TPar #_ #_ #p0 #pk t0 TDone ->
    NST.weaken (NST.return #_ #(tstep_t t) (| (| p0, t0 |), TRDoneR t0 |))
  | TPar #_ #_ #p0 #pk t0 k ->
    let choose (b:bool)
    : nst_sep st (tstep_t t) (p `st.star` frame) (fun x -> dfst (dfst x) `st.star` frame)
    = if b
      then NST.weaken <|
           (let step_left (x:tstep_t t0)
             : nst_sep st (tstep_t t) (dfst (dfst x) `st.star` (pk `st.star` frame)) (fun y -> dfst (dfst y) `st.star` frame)
             = let (| (| p0', t0' |), r0 |) = x in
               NST.weaken (NST.return #_ #(tstep_t t) (| (| p0' `st.star` pk, TPar t0' k |), TRParL k r0 |))
           in
            NST.bind (tstep_tot t0 (pk `st.star` frame)) step_left)
      else NST.weaken <|
           (let step_right (x:tstep_t k)
             : nst_sep st (tstep_t t) (dfst (dfst x) `st.star` (p0 `st.star` frame)) (fun y -> dfst (dfst y) `st.star` frame)
             = let (| (| pk', k' |), rk |) = x in
               NST.weaken (NST.return #_ #(tstep_t t) (| (| p0 `st.star` pk', TPar t0 k' |), TRParR t0 rk |))
           in
            NST.bind (tstep_tot k (p0 `st.star` frame)) step_right)
    in
    NST.weaken (NST.bind (NST.flip ()) choose)

let step_t (#st:state u#s) (#a:Type u#a) (#q:post st a) (#p:st.pred) (t:tree #st false a q p) =
  c:cfg st a q & red c (| p, t |)

let rec step_tot (#st:state u#s) (#a:Type u#a) (#q:post st a) (#p:st.pred)
  (t:tree #st false a q p { ~(Ret? t) })
  (frame:st.pred)
: Tot (nst_sep st (step_t t) (p `st.star` frame) (fun x -> dfst (dfst x) `st.star` frame))
      (decreases t)
= let _ : squash (associative st.star /\ commutative st.star /\ is_unit st.emp st.star) = st.laws in
  match t with
  | Act f ->
    let s : ST.st #st.s (step_t t)
              (fun s0 -> st.budget s0 > 0 /\ st.interp ((p `st.star` frame) `st.star` st.invariant s0) s0)
              (fun s0 x s1 -> st.budget s1 >= st.budget s0 /\
                st.interp ((dfst (dfst x) `st.star` frame) `st.star` st.invariant s1) s1)
      = fun s0 ->
          let r = f frame s0 in
          ((| (| _, Res?.next r |), RAct f frame s0 |), Res?.s1 r)
    in
    NST.weaken (NST.lift s)
  | Par #_ #_ #_ #_ #p0 #pk TDone k ->
    NST.weaken (NST.return #_ #(step_t t) (| (| pk, k |), RDone k |))
  | Par #_ #_ #_ #_ #p0 #pk t0 k ->
    let left ()
    : nst_sep st (step_t t) (p `st.star` frame) (fun x -> dfst (dfst x) `st.star` frame)
    = NST.weaken <|
      (let step_left (x:tstep_t t0)
        : nst_sep st (step_t t) (dfst (dfst x) `st.star` (pk `st.star` frame)) (fun y -> dfst (dfst y) `st.star` frame)
        = let (| (| p0', t0' |), r0 |) = x in
          NST.weaken (NST.return #_ #(step_t t) (| (| p0' `st.star` pk, Par t0' k |), RParL k r0 |))
      in
       NST.bind (tstep_tot t0 (pk `st.star` frame)) step_left)
    in
    if Ret? k then left ()
    else
      let choose (b:bool)
      : nst_sep st (step_t t) (p `st.star` frame) (fun x -> dfst (dfst x) `st.star` frame)
      = if b then left ()
        else NST.weaken <|
             (let step_right (x:step_t k)
               : nst_sep st (step_t t) (dfst (dfst x) `st.star` (p0 `st.star` frame)) (fun y -> dfst (dfst y) `st.star` frame)
               = let (| (| pk', k' |), rk |) = x in
                 NST.weaken (NST.return #_ #(step_t t) (| (| p0 `st.star` pk', Par t0 k' |), RParR t0 rk |))
             in
              NST.bind (step_tot k (p0 `st.star` frame)) step_right)
      in
      NST.weaken (NST.bind (NST.flip ()) choose)

#pop-options

(** The scheduler loop, by well-founded recursion on accessibility *)
let rec run_acc (#st:state u#s) (#a:Type u#a) (#q:post st a)
  (c:cfg st a q) (h:acc (red #st #a #q) c)
: Tot (nst_sep st a (dfst c) q) (decreases h)
= let _ : squash (associative st.star /\ commutative st.star /\ is_unit st.emp st.star) = st.laws in
  let (| p, t |) = c in
  match t with
  | Ret x -> NST.weaken (NST.return x)
  | _ ->
    let k (x:step_t t)
    : nst_sep st a (dfst (dfst x) `st.star` st.emp) q
    = let (| c', r |) = x in
      let AccIntro g = h in
      NST.weaken (run_acc c' (g c' r))
    in
    NST.weaken (NST.bind (step_tot t st.emp) k)

(** The main total correctness result: from any state with a positive budget
    that satisfies its precondition, and under any scheduler, a total computation
    returns a result satisfying its postcondition, and does not consume budget. *)
let run_total (#st:state u#s) 
              (#pre:st.pred)
              (#a:Type u#a) 
              (#post:post st a)
              (f:m false a pre post)
              (s0:st.s { st.budget s0 > 0 /\ st.interp (st.star pre (st.invariant s0)) s0 })
              (t:tape)
: Tot (res:(a & st.s) {
        st.interp (st.star (post res._1) (st.invariant res._2)) res._2 /\
        st.budget res._2 >= st.budget s0 })
= let (x, s, _) = NST.repr (run_acc (| pre, f |) (red_wf f)) s0 t 0 in
  (x, s)
