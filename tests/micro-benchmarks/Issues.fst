module Issues
open FStar.Issue
module T = FStar.Tactics.V2
// (* This test exercises the reflection of FStar.Issue *)

let print_issue (i:issue) : _ = message_of_issue i

let sample_range = range_of print_issue
let test_issue = mk_issue "Error" "Test" (Some sample_range)
                          (Some 17) ["this"; "context"]
let test = 
  (* Not checking the actual message... it's a doc *)
  assert (List.length (message_of_issue test_issue) = 1)
    by T.(compute(); trefl(); qed());
  assert (level_of_issue test_issue == "Error")
    by T.(compute(); trefl(); qed());
  assert (range_of_issue test_issue == (Some sample_range))
    by T.(compute(); trefl(); qed());
  assert (number_of_issue test_issue == (Some 17))
    by T.(compute(); trefl(); qed());
  assert (context_of_issue test_issue == ["this"; "context"])
    by T.(compute(); trefl(); qed())    

(* render_issue does not show the use range *)
let render (r:FStar.Range.range) : string =
  render_issue (mk_issue_doc "Error" [] (Some r) None [])

inline_for_extraction
let g () : FStar.Range.range = range_of 0

[@@expect_failure [19]]
let _ = assert_norm (String.length (render (range_of (set_range_of 0 (g ())))) > 60)

let _ = assert_norm (String.length (render (range_of (set_range_of 0 (g ())))) < 50)
let _ = assert_norm (String.length (render (g ())) < 50)
