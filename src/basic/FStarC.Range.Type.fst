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

open FStarC
open FStarC.Effect

friend FStar.Range
open FStar.Range
module R = FStar.Range

(* The types and their representation are defined in FStar.Range. *)
let pos = R.pos
let rng = R.rng

let dummy_rng = R.dummy_rng
let dummyRange = R.range_0
let use_range r = r.use_range
let def_range r = r.def_range
let range_of_rng = R.range_of_rng
let set_use_range r2 use_rng =
  if use_rng <> dummy_rng then
    {r2 with use_range=use_rng; def_range=(if r2.def_range=dummy_rng then use_rng else r2.def_range)}
  else r2
let set_def_range r2 def_rng =
  if def_rng <> dummy_rng then
    {r2 with def_range=def_rng}
  else r2
let mk_pos = R.mk_pos
let mk_rng file_name start_pos end_pos = {
    file_name = file_name;
    start_pos = start_pos;
    end_pos   = end_pos
}

let mk_range f b e = let r = mk_rng f b e in range_of_rng r r

let file_of_rng r = r.file_name
let start_of_rng r = r.start_pos
let end_of_rng r = r.end_pos
let rng_of_parts file_name start_pos end_pos = { file_name; start_pos; end_pos }
let int_of_pos p = p
let pos_of_int i = i

open FStarC.Json
let json_of_pos (r: pos): json
  = JsonAssoc [
      "line", JsonInt (pos_line r);
      "col", JsonInt (pos_col r);
    ]
let json_of_rng (r: rng): json
  = JsonAssoc [
      "file_name", JsonStr r.file_name;
      "start_pos", json_of_pos r.start_pos;
      "end_pos", json_of_pos r.end_pos;
    ]
let json_of_range (r: range): json
  = JsonAssoc [
      "def", json_of_rng r.def_range;
      "use", json_of_rng r.use_range;
    ]
