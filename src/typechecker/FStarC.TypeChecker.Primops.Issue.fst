module FStarC.TypeChecker.Primops.Issue

open FStarC
open FStarC.Effect
open FStarC.Errors
open FStarC.Class.Monad

open FStarC.TypeChecker.Primops.Base

module PC = FStarC.Parser.Const

(* Only show the definition range, as [FStar.Range.explode] does: the use range
   depends on how the term was reduced. *)
let render_issue (i:issue) : ML (option string) =
  let def_only (r:Range.t) = Range.range_of_rng (Range.def_range r) (Range.def_range r) in
  Some (Errors.format_issue { i with issue_range = Option.map def_only i.issue_range })

let ops : list primitive_step =
  let mk_lid l = PC.p2l ["FStar"; "Issue"; l] in [
    mk1 0 (mk_lid "message_of_issue") Mkissue?.issue_msg;
    mk1 0 (mk_lid "level_of_issue") (fun i -> Errors.string_of_issue_level i.issue_level);
    mk1 0 (mk_lid "number_of_issue") (fun i -> i.issue_number);
    mk1 0 (mk_lid "range_of_issue") Mkissue?.issue_range;
    mk1 0 (mk_lid "context_of_issue") Mkissue?.issue_ctx;
    mk1' 0 (mk_lid "render_issue") render_issue render_issue;
    mk5 0 (mk_lid "mk_issue_doc") (fun level msg range number context ->
          { issue_level = Errors.issue_level_of_string level;
            issue_range = range;
            issue_number = number;
            issue_msg = msg;
            issue_ctx = context}
    );
  ]
