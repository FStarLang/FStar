module Bug5097

(* Quotations and embedded values may only be equated if pure code cannot tell
   them apart. *)

open FStar.Tactics.V2
open FStar.Range
open FStar.Issue
open FStar.Stubs.Reflection.Types
open FStar.Stubs.Reflection.V2.Builtins
open FStar.Stubs.Reflection.V2.Data

(* A definition is equal to itself, however it is compared. *)
let q0 : term = `(fun (x:int) -> x + 0)
let same_smt () : Lemma (q0 == q0) = ()
let same_unif () : Lemma (q0 == q0) = _ by (norm [delta_only [`%q0]]; trefl ())
let same_antiquote (x:term) : Lemma (requires True) (ensures (let q = `(1 + (`#x)) in q == q)) = ()

(* Positions, observable with range_of_term *)
let line (t:term) : int = let (_, l, _, _, _) = explode (range_of_term t) in l
let p1 : term = `0
let p2 : term = `0
let p_distinct () : Lemma (~(p1 == p2)) =
  assert (line p1 + 1 == line p2) by (compute (); trefl ())
[@@expect_failure [19]]
let p_smt () : Lemma (p1 == p2) = ()
[@@expect_failure [228]]
let p_unif () : Lemma (p1 == p2) = _ by (norm [delta_only [`%p1; `%p2]]; trefl ())

(* The effect name as written *)
effect MyTot = Tot
[@@expect_failure [19]]
let eff_conv (p : term -> prop) (x : squash (p (`(unit -> Tot int))))
  : squash (p (`(unit -> MyTot int))) = x

(* Ascriptions *)
[@@expect_failure [19]]
let asc_core () : Lemma ((`(0 <: int)) == (`0)) =
  let x : (t:term{t == (`0)}) = (`(0 <: int)) in ()
let imp (a b:prop) : prop = a ==> b
[@@expect_failure [19; 19]]
let asc_simp (p:term -> prop) : Lemma (imp (p (`(0 <: int))) (p (`0))) =
  assert_norm (imp (p (`(0 <: int))) (p (`0)))

(* Antiquotations *)
[@@expect_failure [19]]
let antiquote (x y:term) : Lemma ((`(1 + (`#x))) == (`(1 + (`#y)))) = ()

(* The positivity of a binder, which is one of its attributes in the view *)
let lam (attrs:list term) : term =
  let unk = pack_ln Tv_Unknown in
  pack_ln (Tv_Abs (pack_binder ({ppname = as_ppname "x"; qual = BQ_Explicit; attrs; sort = unk})) unk)
let positive : term = pack_ln (Tv_FVar (pack_fv ["FStar"; "Pervasives"; "strictly_positive"]))
let positivity_same () : Lemma (lam [positive] == lam [positive]) =
  _ by (norm [delta; primops; iota; zeta]; trefl ())
[@@expect_failure [228]]
let positivity () : Lemma (lam [] == lam [positive]) =
  _ by (norm [delta; primops; iota; zeta]; trefl ())

(* Universe names and their positions *)
let u1 : term = `(Type u#a)
let u2 : term = `(Type u#b)
[@@expect_failure [19]]
let univ_name () : Lemma (u1 == u2) = ()
let uname (s:string) (l:int) : term =
  pack_ln (Tv_Type (pack_universe (Uv_Name (pack_ident (s, mk_range "f" l 1 l 1)))))
let univ_built_same () : Lemma (uname "a" 1 == uname "a" 1) =
  _ by (norm [delta; primops; iota; zeta]; trefl ())
[@@expect_failure [228]]
let univ_built () : Lemma (uname "a" 1 == uname "a" 2) =
  _ by (norm [delta; primops; iota; zeta]; trefl ())

(* The simplifier compares the levels of Type *)
let level_same (p:Type u#2 -> prop)
  : Lemma (p (Type u#1 -> Type u#1) ==> p (Type u#1 -> Type u#1)) = ()
[@@expect_failure [19]]
let level (p:Type u#2 -> prop)
  : Lemma (p (Type u#1 -> Type u#1) ==> p (Type u#1 -> Type u#0)) = ()

(* Embedded values *)
let id1 : ident = pack_ident ("a", mk_range "f" 1 1 1 1)
let id2 : ident = pack_ident ("b", mk_range "f" 1 1 1 1)
[@@expect_failure [19]]
let ident_eq () : Lemma (id1 == id2) = assert_norm (id1 == id2)

let i1 = mk_issue_doc "Error" [] None (Some 1) []
let i2 = mk_issue_doc "Error" [] None (Some 2) []
[@@expect_failure [19]]
let issue_eq () : Lemma (i1 == i2) = assert_norm (i1 == i2)

let s0 : sigelt = pack_sigelt (Sg_Val ["A";"x"] [] (pack_ln Tv_Unknown))
let s1 : sigelt = set_sigelt_quals [Private] s0
let s2 : sigelt = set_sigelt_attrs [`0] s0
[@@expect_failure [19]]
let quals_eq () : Lemma (s0 == s1) = assert_norm (s0 == s1)
[@@expect_failure [19]]
let attrs_eq () : Lemma (s0 == s2) = _ by (norm [delta; primops]; smt ())

let nvars (e:env) : nat = List.Tot.length (vars_of_env e)
[@@expect_failure [19]]
let env_eq () : Lemma (exists (e1 e2:env). nvars e1 == 1 /\ nvars e2 == 2 /\ e1 == e2) =
  _ by (let e = top_env () in
        let e' = push_namedv e (pack_namedv {uniq=0; sort=seal (`int); ppname=as_ppname "x"}) in
        FStar.Tactics.V2.Logic.witness (quote e);
        FStar.Tactics.V2.Logic.witness (quote e');
        compute ();
        smt ())
