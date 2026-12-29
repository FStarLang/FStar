module Quals

open FStar.Tactics.V2

let tau () : Tac decls =
  let lb = {
    lb_fv = (pack_fv ["Quals"; "sp1"]);
    lb_us = [];
    lb_typ = (`int);
    lb_def = (`42);
  } in
  let se : sigelt = pack_sigelt (Sg_Let {isrec=false; lbs=[lb]}) in
  let se = set_sigelt_quals [Unfold_for_unification_and_vcgen; Inline_for_extraction] se in
  [se]

%splice[sp1] (tau ())

let test_sp1 () =
  assert True by (match lookup_typ (cur_env ()) ["Quals"; "sp1"] with
               | Some se ->
                 begin match sigelt_quals se with
                 | [Unfold_for_unification_and_vcgen; Inline_for_extraction] -> ()
                 | _ -> fail "1"
                 end
               | None -> fail "2")

(* The axiom F* generates for the equality of an inductive type has a qualifier
of its own. *)
type t = | A

let test_haseq_axiom () =
  assert True by (match lookup_typ (cur_env ()) ["Quals"; "t__uu___haseq"] with
               | Some se ->
                 let quals = sigelt_quals se in
                 if List.Tot.existsb InternalAssumption? quals
                 then
                   match sigelt_quals (set_sigelt_quals quals se) with
                   | quals' -> if List.Tot.existsb InternalAssumption? quals' then () else fail "3"
                 else fail "1"
               | None -> fail "2")
