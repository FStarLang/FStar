(*
   Copyright 2008-2014 Nikhil Swamy and Microsoft Research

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
module FStarC.Range.Type

open FStarC.Effect

(* Note: the [deq]/[ord] instances for [pos] live in FStarC.Range.Ops, not
   here, so that this module stays below the typeclass/reflection layer. *)

(* [pos] is a packed (line, col) integer; see ulib/FStar.Range.fst. *)
[@@ PpxDerivingYoJson; PpxDerivingShow]
val pos : Type0

[@@ PpxDerivingYoJson; PpxDerivingShow]
val rng : Type0

(* The compiler and metaprograms share the type of ranges, and its
   implementation. *)
[@@ PpxDerivingYoJson; PpxDerivingShow]
type range = FStar.Range.range

(* So we can write Range.t *)
type t = range

val dummy_rng : rng

val dummyRange: range
val use_range: range -> rng
val def_range: range -> rng
val range_of_rng: def_rng:rng -> use_rng:rng -> range
val set_use_range: range -> rng -> range
val set_def_range: range -> rng -> range
val mk_pos: int -> int -> pos
val mk_rng : string -> pos -> pos -> rng
val mk_range: string -> pos -> pos -> range

(* The representation of [rng] and [pos], for FStarC.Syntax.Serialize.  [rng_of_parts]
   is [mk_rng] for a file name that already is a basename. *)
val file_of_rng : rng -> string
val start_of_rng : rng -> pos
val end_of_rng : rng -> pos
val rng_of_parts : string -> pos -> pos -> rng
val int_of_pos : pos -> int
val pos_of_int : int -> pos

val json_of_pos: pos -> FStarC.Json.json
val json_of_rng: rng -> FStarC.Json.json
val json_of_range: range -> FStarC.Json.json
