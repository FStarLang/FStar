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

module Pulse.Lib.Swap.Array
#lang-pulse
open Pulse.Lib.Pervasives
module SZ = FStar.SizeT
module A = Pulse.Lib.Array
module AP = Pulse.Lib.ArrayPtr
module Swap = Pulse.Lib.Swap

inline_for_extraction noextract [@@noextract_to "krml"]
fn array_swap
  (#t: Type0)
  (a: A.array t)
  (lb: SZ.t) (rb: SZ.t)
  (mb: SZ.t)
  (#s1 #s2: Ghost.erased (Seq.seq t))
  requires (
    A.pts_to_range a (SZ.v lb) (SZ.v mb) s1 **
    A.pts_to_range a (SZ.v mb) (SZ.v rb) s2
  )
  returns mb' : SZ.t
  ensures (
    A.pts_to_range a (SZ.v lb) (SZ.v mb') s2 **
    A.pts_to_range a (SZ.v mb') (SZ.v rb) s1 **
    pure (array_swap_post lb rb mb mb')
  )
{
  A.pts_to_range_prop a #(SZ.v lb) #(SZ.v mb);
  A.pts_to_range_prop a #(SZ.v mb) #(SZ.v rb);
  A.pts_to_range_join a (SZ.v lb) (SZ.v mb) (SZ.v rb);
  let p = AP.from_array_range a lb;
  Swap.swap p (mb `SZ.sub` lb) (rb `SZ.sub` lb) #s1 #s2;
  AP.to_array_range p a;
  rewrite (A.pts_to_range a (SZ.v lb) (SZ.v lb + Seq.length (Seq.append s2 s1)) (Seq.append s2 s1))
       as (A.pts_to_range a (SZ.v lb) (SZ.v rb) (Seq.append s2 s1));
  let mb' = lb `SZ.add` (rb `SZ.sub` mb);
  A.pts_to_range_split a (SZ.v lb) (SZ.v mb') (SZ.v rb);
  with s2' s1'. assert (
    A.pts_to_range a (SZ.v lb) (SZ.v mb') s2' **
    A.pts_to_range a (SZ.v mb') (SZ.v rb) s1');
  Seq.lemma_append_inj s2' s1' s2 s1;
  mb'
}
