module FStarC.TypeChecker.Primops.Range

open FStarC
open FStarC.Effect
open FStarC.List
open FStarC.Class.Monad

open FStarC.TypeChecker.Primops.Base
open FStarC.Range

module PC = FStarC.Parser.Const
module R = FStar.Range

(* Range ops. Ranges are no longer sealed, so [range] embeds directly via
   e_range and we no longer need the unsealed-wrapper hack. *)

(* These are the definitions that the interface of FStar.Range promises. *)
let ops = [
  mk5 0 PC.mk_range_lid R.mk_range;
  mk1 0 PC.__explode_range_lid R.explode;
  mk2 0 PC.join_range_lid R.join_range;
]
