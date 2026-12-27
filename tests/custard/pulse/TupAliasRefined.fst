module TupAliasRefined

module A = Pulse.Lib.Array
module U = FStar.UInt32

(* Unfolding [kind a] exposes a refinement whose sort is itself an alias.
   Missing that [pack] is a type hides the array rule from specialization. *)
type u0 = Type0
type kind (a:u0) = t:u0{t == option (A.array a)}
type pack (a:Type0) : kind a = option (A.array a)

type element = | First | Second

let pfst (x : 'a & 'b) : 'a = fst x

let both (x : U.t & pack element) (y : U.t & pack bool) : U.t =
  U.add_mod (pfst x) (pfst y)

let main () : FStar.All.ML FStar.Int32.t =
  if U.eq (both (1ul, None) (2ul, None)) 3ul then 0l else 1l
