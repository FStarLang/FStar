module SpecArgNormUnfold
open FStar.All
open FStar.IO

(* Issue #4828, as in SpecArgNorm, in the places where the irrelevant argument
   is not simply one of a stuck application.  [q12 1] unfolds to 4096
   conjuncts, which exceeds the small --custard_norm_budget the Makefile
   sets. *)
unfold let q0 (x:int) : prop = x == x
unfold let q1 (x:int) : prop = q0 x /\ q0 (x + 1)
unfold let q2 (x:int) : prop = q1 x /\ q1 (x + 1)
unfold let q3 (x:int) : prop = q2 x /\ q2 (x + 1)
unfold let q4 (x:int) : prop = q3 x /\ q3 (x + 1)
unfold let q5 (x:int) : prop = q4 x /\ q4 (x + 1)
unfold let q6 (x:int) : prop = q5 x /\ q5 (x + 1)
unfold let q7 (x:int) : prop = q6 x /\ q6 (x + 1)
unfold let q8 (x:int) : prop = q7 x /\ q7 (x + 1)
unfold let q9 (x:int) : prop = q8 x /\ q8 (x + 1)
unfold let q10 (x:int) : prop = q9 x /\ q9 (x + 1)
unfold let q11 (x:int) : prop = q10 x /\ q10 (x + 1)
unfold let q12 (x:int) : prop = q11 x /\ q11 (x + 1)

(* An [erased] field of an informative record: nothing informative can depend
   on it, even though the record itself can be matched on. *)
noeq type bundle = {
  spec: Ghost.erased prop;
  code: int -> int;
}

(* The [spec] argument of the record constructor. *)
[@@normalize_for_extraction [delta; zeta; iota; primops]]
let v () : bundle = { spec = Ghost.hide (q12 1); code = (fun x -> x + 1) }

let n0 (x:int) : int = (v ()).code x

(* Applications that are stuck, but whose result is informative. *)
let rec mk (#p:Ghost.erased prop) (n:nat) : Tot bundle (decreases n) =
  if n = 0 then { spec = p; code = (fun x -> x + 1) } else mk #p (n - 1)

let rec mk_pair (#p:Ghost.erased prop) (n:nat) : Tot (int & int) (decreases n) =
  if n = 0 then (5, 6) else mk_pair #p (n - 1)

[@@normalize_for_extraction [delta; iota; primops]]
let n1 (x:nat) : int = (mk #(q12 1) x).code x

[@@normalize_for_extraction [nbe; delta; iota; primops]]
let n2 (x:nat) : int = (mk #(q12 1) x).code x

[@@normalize_for_extraction [delta; iota; primops]]
let n3 (x:nat) : int = fst (mk_pair #(q12 1) x)

(* The body of an unfolded function may still apply an erased proof. *)
let with_proof (pf: (x:int -> squash (x == x))) (x:int) : int =
  pf x;
  x + 1

[@@normalize_for_extraction [nbe; delta_only [`%with_proof]; zeta; iota]]
let n4 (x:int) : int = with_proof (fun _ -> ()) x

let main () : ML unit =
  print_string (string_of_int (n0 1) ^ "\n");
  print_string (string_of_int (n1 2) ^ "\n");
  print_string (string_of_int (n2 3) ^ "\n");
  print_string (string_of_int (n3 4) ^ "\n");
  print_string (string_of_int (n4 5) ^ "\n")
