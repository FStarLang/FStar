(*
   Copyright 2023 Microsoft Research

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

module PulseTutorial.SpinLock
#lang-pulse

open Pulse.Lib.Pervasives

module A = Pulse.Lib.Atomic

module U32 = FStar.UInt32

//lock$
let maybe (b:bool) (p:slprop) =
  if b then p else emp

let lock_inv (r:A.atomic_box U32.t) (p:slprop) : slprop =
  exists* v. (r |-> v) ** maybe (v = 0ul) p

noeq
type lock = {
  r:A.atomic_box U32.t;
  i:iname;
}

let lock_alive (l:lock) (p:slprop) =
  inv l.i (lock_inv l.r p)
//end lock$

 //dup_lock_alive$
ghost
fn dup_lock_alive (l:lock) (p:slprop)
  preserves lock_alive l p
  ensures lock_alive l p
{
  unfold lock_alive;
  dup_inv l.i (lock_inv l.r p);
  fold lock_alive;
  fold lock_alive
}
//end dup_lock_alive$

 //new_lock$
fn new_lock (p:slprop)
requires p
returns l:lock
ensures lock_alive l p
{
   let r = A.alloc_box 0ul;
   fold (maybe (0ul = 0ul) p);
   fold (lock_inv r p);
   let i = new_invariant (lock_inv r p);
   let l = {r;i};
   rewrite (inv i (lock_inv r p)) as
           (inv l.i (lock_inv l.r p));
   fold lock_alive;
   l
}
//end new_lock$


//acquire_sig$
divergent
fn rec acquire (#p:slprop) (l:lock)
preserves lock_alive l p
ensures p
//end acquire_sig$
//acquire_body$
{
  unfold lock_alive;
  later_credit_buy 1;
  let b = 
    with_invariants bool emp_inames l.i (lock_inv l.r p)
      emp (fun b -> maybe b p) fn _ {
      unfold lock_inv;
      with vv. assert l.r |-> vv;
      let b = A.compare_exchange_box l.r 0ul 1ul;
      if b
      { 
        rewrite each vv as 0ul;
        fold (maybe false p);
        rewrite (maybe false p) as (maybe (1ul = 0ul) p);
        fold (lock_inv l.r p);
        true
      }
      else
      {
        fold (lock_inv l.r p);
        fold (maybe false p);
        false
      }
    };
  fold lock_alive;
  if b { rewrite (maybe b p) as p; }
  else { rewrite (maybe b p) as emp; acquire l }
}
//end acquire_body$

//release$
fn release (#p:slprop) (l:lock)
preserves lock_alive l p
requires p
requires later_credit 1
{
  unfold lock_alive;
  with_invariants unit emp_inames l.i (lock_inv l.r p) p (fun _ -> emp) fn _ {
    unfold lock_inv;
    A.store_box l.r 0ul;
    drop_ (maybe _ _); //maybe release without acquire
    fold (maybe (0ul = 0ul) p);
    fold (lock_inv l.r p);
  };
  fold lock_alive
}
//end release$
