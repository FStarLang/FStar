module TestImmutableArray
module IA = FStar.ImmutableArray
module L = FStar.List.Tot
open FStar.Tactics.V2
module RB = FStar.Stubs.Reflection.V2.Builtins
module RD = FStar.Stubs.Reflection.V2.Data

let test1 () = IA.of_list [0;1;2]

// Decidable equality
let _ = assert (test1 () = test1 ())

let test_f () = IA.of_list [fun (x:int) -> x]

[@@expect_failure]
let _ = assert (test_f () = test_f ())

let test2 () = assert_norm (IA.index (IA.of_list [0;1;2]) 1 == 1)

let goal_is_true () : Tac unit = 
  match inspect (cur_goal()) with
  | Tv_App hd (arg, _) ->
    (match inspect arg with
     | Tv_App b2t (arg, _) ->
       if is_fvar hd "Prims.squash"
       && is_fvar b2t "Prims.b2t"
       then match inspect arg with
            | Tv_Const C_True -> ()
            | _ -> fail "not fully simplified"
       else fail "unexpected term"
     | _ -> fail "not a b2t")
  | _ -> fail "not a squash"

let test3 () = assert (IA.index (IA.of_list [0;1;2]) 1 = 1)
                   by (norm [primops]; goal_is_true (); trivial())

let test4 () = assert (IA.length (IA.of_list [0;1;2]) = 3)
                   by (norm [primops]; goal_is_true (); trivial ())

let test5 () = assert (IA.length (IA.of_list (List.Tot.Base.append [0;1;2] [0;1;2])) = 6)
                   by (norm [primops;delta_only [`%List.Tot.Base.append];zeta;iota];
                       goal_is_true();
                       trivial())

let test3_nbe () = assert (IA.index (IA.of_list [0]) 0 = 0)
                       by (norm [primops;nbe];
                           goal_is_true();
                           trivial ())

let test4_nbe () = assert (IA.length (IA.of_list [0;1;2]) = 3)
                       by (norm [primops;nbe]; 
                           goal_is_true();
                           trivial ())

let test5_nbe () = assert (IA.length (IA.of_list (List.Tot.Base.append [0;1;2] [0;1;2])) = 6)
                       by (norm [primops;delta_only [`%List.Tot.Base.append];zeta;iota;nbe]; 
                           goal_is_true ();
                           trivial ())

let test_length_correspondence (l:list 'a) = assert (IA.length (IA.of_list l) == L.length l)

let test_index_correspondence (l:list 'a) (i:nat{ i < L.length l }) = assert (IA.index (IA.of_list l) i == L.index l i)

noeq type test_pos =
| Test : test_pos
| Array : IA.t test_pos -> test_pos

(* [IA.of_list] on a list of terms lazily embedded by a reflection primitive
   ([sigelt_attrs]) must keep their quotations: the element of [attrs_arr] is
   the quoted quotation [`(`1)], not [`1]. *)
let quoted_one : term = `(`1)
let attrs_arr : IA.t term =
  let se = RB.pack_sigelt (RD.Sg_Val ["M"; "x"] [] (`unit)) in
  IA.of_list (RB.sigelt_attrs (RB.set_sigelt_attrs [quoted_one] se))

[@@expect_failure [19]]
let test_attrs_unquoted () =
  assert_norm (0 < IA.length attrs_arr /\ IA.index attrs_arr 0 == (`1))

let test_attrs_quoted () =
  assert_norm (0 < IA.length attrs_arr /\ IA.index attrs_arr 0 == quoted_one)

// NBE must read an unreduced [of_list] back with its element type, as the
// non-NBE primop does
let of_list_has_two_args (steps:list norm_step) : Tac unit =
  let t = norm_term steps (`(IA.of_list #int [0;1;2])) in
  guard (L.length (snd (collect_app t)) = 2)

let test_of_list_readback () = assert True by (of_list_has_two_args [primops])
let test_of_list_readback_nbe () = assert True by (of_list_has_two_args [primops; nbe])
