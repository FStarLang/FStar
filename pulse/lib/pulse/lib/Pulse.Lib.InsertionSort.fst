module Pulse.Lib.InsertionSort
#lang-pulse
open Pulse.Lib.Pervasives
module A = Pulse.Lib.Array
module SZ = FStar.SizeT
open FStar.SizeT { (+), (-), (<) }
module Seq = FStar.Seq
open Pulse.Lib.TotalOrder
open Pulse.Lib.Indexable

let rec upd_count (#t:Type) {| total_order t |} (s:Seq.seq t) (i:nat) (x:t) (z:t)
: Lemma
  (requires i < Seq.length s)
  (ensures (
    if Seq.index s i ==? x
    then Seq.upd s i x == s
    else (
      if z ==? x
      then count x (Seq.upd s i x) == count x s + 1
      else if z ==? Seq.index s i
      then count z (Seq.upd s i x) == count z s - 1
      else count z (Seq.upd s i x) == count z s)
  ))
  (decreases Seq.length s)
  [SMTPat (count z  (Seq.upd s i x))]
= if Seq.index s i ==? x
  then assert (Seq.equal (Seq.upd s i x) s)
  else (
    if i = 0 then ()
    else upd_count (Seq.tail s) (i - 1) x z
  )

let ordered 
      (#t:Type)
      {| total_order t |}
      (s0 s1:Seq.seq t)
= forall i j. 
  0 <= i /\ i < Seq.length s0 /\
  0 <= j /\ j < Seq.length s1  ==>
  Seq.index s0 i <=? Seq.index s1 j 

let slice_index (#t:Type) (s:Seq.seq t) (i j k:nat) 
: Lemma 
  (ensures (i <= j /\ j < k /\ k <= Seq.length s ==>
            Seq.index s j == Seq.index (Seq.slice s i k) (j - i <: nat)))
  [SMTPat (Seq.slice s i k);
   SMTPat (Seq.index s j)]
= ()

let sorted_concat
      (#t:Type)
      {| total_order t |}
      (s0 s1:Seq.seq t)
: Lemma 
  (requires
    sorted s0 /\
    sorted s1 /\
    ordered s0 s1)
  (ensures sorted (Seq.append s0 s1))
= () 

inline_for_extraction noextract
fn ( .() ) u#a
        (#t: Type u#a) (#c: Type0) {| indexable c t |}
        (a: c)
        (i: SZ.t)
        (#s: erased (Seq.seq t) {SZ.v i < Seq.length s})
preserves a |-> s
returns x: t
ensures pure (x == Seq.index s (SZ.v i))
{
  read a i
}

inline_for_extraction noextract
fn ( .()<- ) u#a
        (#t: Type u#a) (#c: Type0) {| indexable c t |}
        (a: c)
        (i: SZ.t)
        (v: t)
        (#s: erased (Seq.seq t) {SZ.v i < Seq.length s})
requires a |-> s
ensures  exists* s'.
  (a |-> s') **
  pure (s' == Seq.upd s (SZ.v i) v)
{
  write a i v;
}

let inner_invariant 
      (#t:Type)
      {| total_order t |}
      (s0 s':Seq.seq t)
      (key:t)
      (vi vj:SZ.t)
      (done:bool)
= 0 <= SZ.v vi /\
  SZ.v vi < SZ.v vj /\
  SZ.v vj < Seq.length s' /\
  Seq.length s' == Seq.length s0 /\ (
  let ai = Seq.index s' (SZ.v vi) in
  let lhs = Seq.slice s' 0 (SZ.v vi + 1 <: nat) in
  let rhs = Seq.slice s' (SZ.v vi + 1) (SZ.v vj + 1 <: nat) in
  let slot = Seq.index s' (SZ.v vi + 1 <: nat) in
  sorted lhs /\
  sorted rhs /\
  ordered lhs (Seq.upd rhs 0 ai) /\
  (if done
   then vi == 0sz /\ slot == ai /\ permutation s0 (Seq.upd s' 0 key)
   else if SZ.v vi + 1 = SZ.v vj then slot == key /\ permutation s0 s'
   else slot == Seq.index s' (SZ.v vi + 2) /\ permutation s0 (Seq.upd s' (SZ.v vi + 1) key)) /\
  (forall (k:nat). 0 <= k /\ k < Seq.length rhs ==> Seq.index rhs k >=? key))

#push-options "--fuel 0 --ifuel 1"
#restart-solver
let init_inner_invariant
      (#t:Type)
      {| total_order t |}
      (s:Seq.seq t)
      (vj:SZ.t)
: Lemma
  (requires
    0 < SZ.v vj /\
    SZ.v vj < Seq.length s /\
    sorted (Seq.slice s 0 (SZ.v vj)))
  (ensures inner_invariant s s (Seq.index s (SZ.v vj)) (vj - 1sz) vj false)
= ()
#pop-options

#push-options "--fuel 0 --ifuel 1 --z3rlimit_factor 5"
#restart-solver
let step_inner_invariant
      (#t:Type)
      {| total_order t |}
      (s s0 s1:Seq.seq t) (key:t)
      (vi vj : SZ.t)
: Lemma
  (requires 
    inner_invariant s s0 key vi vj false /\
    Seq.index s0 (SZ.v vi) >? key /\
    s1 == Seq.upd s0 (SZ.v vi + 1 <: nat) (Seq.index s0 (SZ.v vi)))
  (ensures (
    let vi' = if vi = 0sz then 0sz else vi - 1sz in
    let done = (vi = 0sz) in
    inner_invariant s s1 key vi' vj done))
= () 
#pop-options

#push-options "--fuel 0 --ifuel 1 --z3rlimit_factor 2"
#restart-solver
let step_outer_invariant
      (#t:Type)
      {| total_order t |}
      (s s0:Seq.seq t) (key:t)
      (vi vj : SZ.t)
      (done:bool)
: Lemma
  (requires 
    inner_invariant s s0 key vi vj done /\
    (done \/ Seq.index s0 (SZ.v vi) <=? key))
  (ensures (
    let ix = if done then 0 else SZ.v vi + 1 <: nat in
    let s' = Seq.upd s0 ix key in
    sorted (Seq.slice s' 0 (SZ.v vj + 1 <: nat)) /\
    permutation s s'))
= () 
#pop-options


#push-options "--z3rlimit_factor 3"
fn insertion_sort u#a
      (#t:Type u#a)
      {| total_order t |}
      (#c:Type0) {| indexable c t |}
      (a:c)
      (len:SZ.t)
      (#s:erased (Seq.seq t){ Seq.length s == SZ.v len })
requires a |-> s
requires pure (SZ.v len > 0)
ensures exists* s'. (a |-> s') **
  pure (Seq.length s' == Seq.length s /\ sorted #t s' /\ permutation s s')
{
  let mut j = 1sz;
  while (!j < len)
    invariant live j
    invariant live a
    invariant
      pure (
        1 <= SZ.v !j /\ 
        SZ.v !j <= SZ.v len /\
        Seq.length (value_of a) == Seq.length s /\
        sorted (Seq.slice (value_of a) 0 (SZ.v !j)) /\
        permutation s (value_of a)
      )
    decreases (SZ.v len - SZ.v !j)
  {
    let vj = !j;
    j := vj + 1sz;
    let key = a.(vj);
    let mut i : SZ.t = vj - 1sz;
    let mut done = false;
    with ss. assert (a |-> ss);
    init_inner_invariant ss vj;
    while (
      (not !done && a.(!i) >? key)
    )
      invariant live i
      invariant live done
      invariant exists* (s':Seq.seq t { inner_invariant ss s' key (!i) vj (!done)}).
          a |-> s'
      decreases (SZ.v !i)
    {
      let vi = !i;
      with s0. assert (a |-> s0);
      a.(vi + 1sz) <- a.(vi);
      with s1. assert (a |-> s1);
      step_inner_invariant ss s0 s1 key vi vj;
      if (vi = 0sz) { done := true; break }
      else { assert pure (SZ.v vi > 0); i := vi - 1sz; }
    };
    with s0. assert (a |-> s0);
    let vi = !i;
    let done = !done;
    step_outer_invariant ss s0 key vi vj done;
    if (done)
    {
      a.(vi) <- key;
    }
    else 
    {
      a.(vi + 1sz) <- key;
    }
  };
  with s'. assert (a |-> s');
  assert pure (Seq.slice s' 0 (Seq.length s') `Seq.equal` s');
}
#pop-options

instance total_order_int : total_order int = {
  compare = FStar.Order.compare_int;
  properties = ()
}

fn insertion_sort_int
      (a:A.array int)
      (len:SZ.t)
      (#s:erased (Seq.seq int) { Seq.length s == SZ.v len })
requires
  a |-> s
requires pure (SZ.v len > 0)
ensures
  exists* s'. (a |-> s') **
  pure (sorted s' /\ permutation s s')
{
  insertion_sort a len
}
