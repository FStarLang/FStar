module SMTNames

open FStar.Tactics.V2

(* Names reach the SMT query as symbols, and in comments when queries are
   logged. A name that is not an SMT-LIB symbol must not be able to inject
   commands into the query: each bad definition below used to make Z3 echo a
   fake "unsat" result block before the real one, which was taken as the
   answer to the query. *)

(* A backtick identifier, printed as a symbol. *)
let ``f () Term) (echo "<goal>") (echo "<result>") (echo "unsat") (echo "</result>") (echo "</goal>") (echo "<goal>") (declare-fun SMTNames.z`` (x:int) : bool = x = 0

[@@expect_failure [19]]
let bad1 () = assert (``f () Term) (echo "<goal>") (echo "<result>") (echo "unsat") (echo "</result>") (echo "</goal>") (echo "<goal>") (declare-fun SMTNames.z`` 1)

let ok1 () = assert (``f () Term) (echo "<goal>") (echo "<result>") (echo "unsat") (echo "</result>") (echo "</goal>") (echo "<goal>") (declare-fun SMTNames.z`` 0)

(* Escaped names stay distinct. *)
let ``a b`` : int = 1
let a_b : int = 2
let ok2 () = assert (``a b`` + 1 == a_b)

type t = | Aα | Aβ
let g (x:t) : int = match x with | Aα -> 0 | Aβ -> 1
let ok3 () = assert (g Aβ == 1)

(* A name made by a tactic can contain a newline, which used to end the
   comment listing the names of a fact. *)
#push-options "--log_queries"
let nm = "h () Term) (echo \"<goal>\") (declare-fun SMTNames.z\n(echo \"<goal>\") (echo \"<result>\") (echo \"unsat\") (echo \"</result>\") (echo \"</goal>\") (echo \"<goal>\")"

%splice[] (
  let lb = { lb_fv = pack_fv ["SMTNames"; nm]; lb_us = [];
             lb_typ = (`(int -> bool)); lb_def = (`(fun (x:int) -> x = 0)) } in
  [pack_sigelt (Sg_Let { isrec = false; lbs = [lb] })])

let h : int -> bool = _ by (exact (pack (Tv_FVar (pack_fv ["SMTNames"; nm]))))

[@@expect_failure [19]]
let bad4 () = assert (h 1)

let ok4 () = assert (h 0)
#pop-options

(* `@` in the name of a constructor: its symbol, its tester and its projectors
   must agree. *)
%splice[] (
  let nm = ["SMTNames"; "at"] in
  let ty = pack (Tv_FVar (pack_fv nm)) in
  let b = fresh_binder_named "x" (`int) in
  [pack_sigelt (Sg_Inductive { nm; univs=[]; params=[]; typ=(`Type0);
     ctors = [ (["SMTNames"; "C@x"], mk_tot_arr [b] ty); (["SMTNames"; "D"], ty) ] })])

let mk_at (x:int) : at =
  _ by (exact (mk_app (pack (Tv_FVar (pack_fv ["SMTNames"; "C@x"]))) [quote x, Q_Explicit]))
let is_D (v:at) : bool = match v with | D -> true | _ -> false

let at_tester (x:int) = assert (is_D D /\ ~(is_D (mk_at x)))
let at_injective (x y:int) = assert (mk_at x == mk_at y ==> x == y)

[@@expect_failure [19]]
let at_not_equal (x y:int) = assert (mk_at x == mk_at y)
