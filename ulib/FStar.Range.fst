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
module FStar.Range

(* This is the one implementation of ranges: it is what the compiler uses
   itself. FStarC.Range.Type and FStarC.Range.Ops [friend] this module to see
   the representation, and the reduction rules for the functions in the
   interface (FStarC.TypeChecker.Primops.Range) call the definitions below. *)

[@@ PpxDerivingYoJson; PpxDerivingShow ]
type file_name = string

(* A source position is a (line, col) pair packed into a single integer,
   with col in the low 16 bits and line above it.

   Ranges hang off every AST node and are serialized into every .checked
   file, so the representation is worth optimizing: as a two-field record a
   [pos] costs a 3-word heap block, whereas packed it is an immediate (zarith
   represents small integers as unboxed OCaml ints).

   The split is chosen so that neither field is a practical limit. A column
   beyond [col_limit] is clamped, so columns get the generous half: 65535 is
   far past the longest line in any real source (the longest in this
   repository is 2713 characters). Lines are not clamped, they merely lose the
   compact encoding: Marshal writes an int in 5 bytes while it fits in 32 bits
   and 9 bytes beyond, so a file over 32767 lines costs 4 extra bytes per
   position but stays exact.

   Packing preserves the lexicographic (line, col) order, so packed positions
   may be compared directly as integers. *)
let col_limit = 65536   (* 2^16 *)

[@@ PpxDerivingYoJson; PpxDerivingShow ]
type pos = int

let pos_line (p:pos) : int = p / col_limit
let pos_col (p:pos) : int = p % col_limit

[@@ PpxDerivingYoJson; PpxDerivingShow ]
type rng : eqtype = {
  file_name:file_name;
  (* The parser stores include-relative source paths, such as A/B/C.fst,
     rather than machine-specific absolute paths. *)
  start_pos:pos;
  end_pos:pos;
}
(* Boxed under Cherry: every syntax node, identifier and error carries a
   range, so passing one should be passing a pointer rather than six counted
   fields. *)
[@@ PpxDerivingYoJson; PpxDerivingShow; FStar.Attributes.cherry_boxed ]
type range : eqtype = {
  def_range:rng;
  use_range:rng
}

let max (i j : int) : int = if i < j then j else i
let min (i j : int) : int = if i < j then i else j

let dummy_pos : pos = 0

let mk_pos (l c : int) : pos =
  let l = max 0 l in
  let c = max 0 c in
  l * col_limit + (if c >= col_limit then col_limit - 1 else c)

let range_of_rng (d u : rng) : range = { def_range = d; use_range = u }

let dummy_rng : rng = {
  file_name = "dummy";
  start_pos = dummy_pos;
  end_pos = dummy_pos
}

let range_0 = range_of_rng dummy_rng dummy_rng

let mk_range file from_line from_col to_line to_col =
  let r = {
    file_name = file;
    start_pos = mk_pos from_line from_col;
    end_pos = mk_pos to_line to_col
  } in
  range_of_rng r r

let union_rng (r1 r2 : rng) : rng =
  if r1.file_name <> r2.file_name
  then r2
  else {
    file_name = r1.file_name;
    start_pos = min r1.start_pos r2.start_pos;
    end_pos = max r1.end_pos r2.end_pos
  }

let join_range r1 r2 =
  range_of_rng (union_rng r1.def_range r2.def_range)
               (union_rng r1.use_range r2.use_range)

let explode r =
  (r.def_range.file_name,
   pos_line r.def_range.start_pos,
   pos_col r.def_range.start_pos,
   pos_line r.def_range.end_pos,
   pos_col r.def_range.end_pos)
