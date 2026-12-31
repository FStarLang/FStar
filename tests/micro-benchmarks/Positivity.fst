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
module Positivity
open FStar.All
 
let option_is_some ([@@@strictly_positive] a:Type) = o:option a { Some? o }

exception EExn of bool

type mlist (a:Type) =
  | MNil : mlist a
  | MCons: a -> nlist a -> mlist a

and nlist (a:Type) =
  | NNil : nlist a
  | NCons: a -> mlist a -> nlist a

(* this is ok since it's an effectful arrow with divergence *)
noeq type t1 =
  | C1: (t1 -> Dv t1) -> t1

(* checking type abbreviations *)

type t2 (a:Type) = nat -> a

type t3 (a:Type) = nat -> t2 a

noeq type t4 =
  | C4: t3 t4 -> t4

noeq
type t =
  | MkT : ref t -> t


(*
 * #868
 *)
let l_868: eqtype = (y: Seq.seq int {Seq.mem 2 y })
type essai_868 = | T of list (l_868 & essai_868)

type t_t12 = unit

noeq type t12 (a:Type) =
  | C121 : t_t12 -> a -> t12 a


assume val t_t14 : Type0

noeq type t14 =
  | C141: t_t14 -> t14


(*
 * Using the strictly_positive attribute on binders
 *)
assume val t_t15 (a:Type0) : Type0

[@@ expect_failure]
noeq
type t_t16 =
  | C161: t_t15 t_t16 -> t_t16

assume val t_t17 ([@@@ strictly_positive] a:Type0) (b:Type0) : Type0


//fails since we don't know if the second binder of t_t17 is positive
[@@ expect_failure [3]]
noeq
type t_t18 =
  | C181: t_t17 t_t18 t_t18 -> t_t18

noeq
type t_t18 =
  | C181: t_t17 t_t18 nat -> t_t18

(*
 * strictly positive attribute is checked properly
 *)

val t_t19 ([@@@ strictly_positive] a:Type0) : Type0

[@@ expect_failure]
let t_t19 a = a -> int

let t_t19 a = list a


(*
 * This type should be rejected since f may be instantiated with an arrow
 *   that could lead to proof of False, as shown below
 *
 *)

[@@ expect_failure [3]]
noeq
type t_t20 (f:Type0 -> Type0) =
  | C201 : f (t_t20 f) -> t_t20 f

#push-options "--__no_positivity"
noeq
type t_t20 (f:Type0 -> Type0) =
  | C201 : f (t_t20 f) -> t_t20 f
#pop-options


let f_false : Type0 -> Type0 = fun a -> (a -> squash False)
let g : f_false (t_t20 f_false) =
   fun x ->
     match x with
     | C201 h -> h x

// Thunk to avoid polluting the SMT context for the rest of the file with False
let r1 (_:unit) : squash False = g (C201 g)


(*
 * If inductive type parameters are marked strictly_positive,
 *   they should be checked properly
 *)

type t_t21 ([@@@ strictly_positive] a:Type0) : Type0 =
  | C211 : a -> t_t21 a

//binder a is not used in a strictly positive position
[@@ expect_failure [3]]
noeq
type t_t22 ([@@@ strictly_positive] a:Type0) : Type0 =
  | C221 : (a -> int) -> t_t22 a

//
//binder b is not used in a strictly positive position
//e.g. if a is instantiated with something like fun t -> (t -> int)
//
[@@ expect_failure [3]]
noeq
type t_t22 (a:Type0 -> Type0) ([@@@ strictly_positive] b:Type0) =
  | C221 : a b -> t_t22 a b

//
//but we can annotate a's binder, and then we are good
//
noeq
type t_t22
  (a:([@@@ strictly_positive] _:Type0 -> Type0))
  ([@@@ strictly_positive] b:Type0) =
  | C221 : a b -> t_t22 a b

//
//instantiating t_t22 with a argument that doesn't satisfy
//  the strictly positive constraint fails

[@@ expect_failure [3]]
type t_t23 (a:Type0) = t_t22 (fun t -> (t -> False)) a

//
//Though a promises to treat its first argument as strictly positive,
//  the argument that we pass to it is negative for t_t24

[@@ expect_failure [3]]
noeq
type t_t24 (a:([@@@ strictly_positive] _:Type0 -> Type0)) =
  | C241 : a (t_t24 a -> False) -> t_t24 a

//
//the classic free monad is not strictly positive
//
[@@ expect_failure [3]]
noeq
type free (f:Type -> Type) (a:Type) : Type =
  | Pure   : a -> free f a
  | Impure : f (free f a) -> free f a

//
//but we can use strictly positive annotation on the
//  parameter of f, and instantiate it with functors that are positive in their argument
//
noeq
type free (f:([@@@ strictly_positive] _:Type -> Type)) (a:Type) : Type =
  | Pure   : a -> free f a
  | Impure : f (free f a) -> free f a

let list ([@@@strictly_positive] a :Type) = list a
//without rebinding list, this fails
type free_inst0 = free list int

[@@ expect_failure [3]]
type free_inst1 = free (fun t -> t -> False) int

[@@expect_failure [3]]
type sdyn =
  | S : nonempty (sdyn → GTot ⊥) → sdyn

[@@expect_failure [3]]
type sdyn =
  | S : (nonempty sdyn ==> False) → sdyn

(* If we don't enforce positivity in refinements,
   things become inconsistent *)

#push-options "--__no_positivity"
type bad =
  | Bad : nonempty (bad → GTot ⊥) → bad
#pop-options

let loop' (s:bad) : GTot ⊥ =
  let Bad sf = s in
  let f = nonempty_elim' sf in
  f s
  
let loop'' : nonempty (bad → GTot ⊥) = nonempty_intro loop'
let loop : nonempty bad = nonempty_intro (Bad loop'')
let ff (_:unit) : nonempty ⊥ = nonempty_intro (loop' (Bad loop''))


irreducible
let f (a:Type) (x:a) : option a = Some x

(* TcTerm also raised a spurious Error 19 on this field type, on a definition
   that is rejected anyway. A match's postcondition is a refinement of its
   result type, so the type carries [Some? (f Type0 neg_match) ==> _ == (Some?.v (f ...) -> bool)]:
   the pattern variable [t] is replaced by a projection of the scrutinee, since
   it may not escape its branch. TcTerm's VC then had to prove
   [(t -> bool) == (Some?.v (f ...) -> bool)] from [f ... == Some t], by
   transporting along [t == Some?.v (f ...)], which the SMT encoding of arrows
   (one constant each, with no congruence) does not allow. Core, which checks
   constructor types, proves it. *)
[@@expect_failure [3]]
noeq
type neg_match =
  | MNM : (match f Type0 neg_match with | Some t -> (t -> bool) | None -> unit) -> neg_match

(* [t] is a field of the scrutinee, which does not reduce: the type must be
   strictly positive in the scrutinee too. *)
[@@expect_failure [3]]
noeq
type neg_scrut =
  | MNS : (match f Type0 (neg_scrut -> False) with | Some t -> t | None -> unit) -> neg_scrut

irreducible
let f_pos ([@@@strictly_positive] a:Type0) : option Type0 = Some a

noeq
type pos_scrut =
  | MPS : (match f_pos pos_scrut with | Some t -> t | None -> unit) -> pos_scrut

type non_uniform (a:Type) =
  | NU : non_uniform (a & a) -> non_uniform a

[@@expect_failure [3]]
type non_uniform_is_not_sp ([@@@strictly_positive]a:Type) =
  | NUNSP : non_uniform_is_not_sp (a & a) -> non_uniform_is_not_sp a


//Accepted by Agda, rejected by Coq
[@@expect_failure [3]]
type reject_non_uniform_use =
  | RNUS : non_uniform reject_non_uniform_use -> reject_non_uniform_use

type mixed_non_uniform (a:Type) (b:Type)  =
  | MNU : mixed_non_uniform a (b & b) -> mixed_non_uniform a b

type accept_safe_mixed_non_uniform_use =
  | RNUS : mixed_non_uniform accept_safe_mixed_non_uniform_use unit -> accept_safe_mixed_non_uniform_use

type mixed_non_uniform_prefix (a:Type) (b:Type)  =
  | MNUP : mixed_non_uniform_prefix (a & a) b -> mixed_non_uniform_prefix a b

[@@expect_failure [3]]
type reject_safe_mixed_non_uniform_prefix_use =
  | RNUSP : mixed_non_uniform_prefix unit reject_safe_mixed_non_uniform_prefix_use -> reject_safe_mixed_non_uniform_prefix_use

type flip (a:Type) (b:Type) =
  | Flip: flip b a -> flip a b

[@@expect_failure[3]]
type fail_use_flip =
  | FUF : flip fail_use_flip bool -> fail_use_flip

type indexing (a:Type) : Type -> Type = 
  | Mkindexing : indexing a a

type raise_t (a:Type u#a) : Type u#(max a b) = | Raise : x:a -> raise_t a

[@@expect_failure [3]]
type reject_indexing_use : Type u#0 =
  | MkRejectIndexingUse: indexing reject_indexing_use reject_indexing_use -> reject_indexing_use
  
[@@expect_failure [3]]
type reject_indexing_use : Type u#1 =
  | MkRejectIndexingUse: a:Type u#0 -> indexing reject_indexing_use (raise_t a) -> reject_indexing_use

assume
val something ([@@@strictly_positive] t:Type) : Type0

noeq
type indexing2 (a:Type) : Type -> Type = 
  | Mkindexing2 : something (indexing2 a a) -> indexing2 a (raise_t unit)

[@@expect_failure [3]]
type reject_indexing_use2 : Type u#0 =
  | MkRejectIndexingUse2: indexing2 reject_indexing_use2 reject_indexing_use2 -> reject_indexing_use2

[@@expect_failure [3]]
noeq
type reject_indexing_use2 : Type u#1 =
  | MkRejectIndexingUse: a:Type u#0 -> indexing2 reject_indexing_use2 (raise_t a) -> reject_indexing_use2

//The refinement of an arrow in the codomain of another arrow is checked too
[@@expect_failure [3]]
noeq
type neg_refined_codomain =
  | MkNegRC : (unit -> g:(unit -> unit){forall (v:neg_refined_codomain). False}) -> neg_refined_codomain

assume
val something_prop ([@@@strictly_positive] t:Type) : prop

noeq
type pos_refined_codomain =
  | MkPosRC : (unit -> g:(unit -> unit){something_prop pos_refined_codomain}) -> pos_refined_codomain

noeq
type non_uniform_refined_codomain (a:Type) =
  | MkNURC : (unit -> g:(unit -> unit){something_prop (non_uniform_refined_codomain (a & a))}) -> non_uniform_refined_codomain a

[@@expect_failure [3]]
noeq
type reject_non_uniform_refined_codomain_use =
  | MkRNURCU : non_uniform_refined_codomain reject_non_uniform_refined_codomain_use -> reject_non_uniform_refined_codomain_use

[@@expect_failure [3]]
noeq
type mut1 =
  | Mut1 : mut2 -> mut1
and mut2 =
  | Mut2 : (mut1 -> mut1) -> mut2

let refine (f:[@@@strictly_positive]Type -> Type)
           (ref: (a:Type -> f a -> bool))
           ([@@@strictly_positive] t:Type)
  = x:f t { ref t x }          

let option ([@@@strictly_positive] a:Type) = option a
let opt ([@@@strictly_positive] a:Type) = refine option (fun t -> Some? #t) a

type i1 (a:Type) : Type -> Type =
  | I1 : i1 a a

//rejected by both Coq and Agda
[@@expect_failure [3]]
type i2 =
  | I2 : i1 i2 i2 -> i2

type foo (a:Type -> Type) : Type =
  | MkFoo : foo a

//this is accepted by Agda, rejected by Coq
[@@expect_failure [3]]
type bar : Type -> Type =
  | MkBar : bar (foo bar)

let n (a:Type) = x:a{ x == x }
//Accepted by Agda and Coq
type nn = 
 | MkNN : n nn -> nn
 
let m (a:Type) = o:option a { Some? o }
//Accepted by Agda, rejected by Coq
type mm =
  | MkMM: m mm -> mm

open FStar.FunctionalExtensionality
let farrow (a:Type) ([@@@strictly_positive] b:Type) = a ^-> b
let set_fun_t (a:Type) ([@@@strictly_positive] b:Type) (s:a -> bool) = f:(a ^-> option b) { forall (x:a). s x == Some? (f x) }

[@@expect_failure [3]]
let farrow_bad ([@@@strictly_positive]a:Type) ([@@@strictly_positive] b:Type) = a ^-> b

assume
val map (f: 'a -> 'b) : list 'a -> list 'b
assume
val no_repeats (#a:eqtype) (l:list a) : bool

type ptr_typ = 
 | TUInt8 : ptr_typ
 | TStruct : l:list (string & ptr_typ) { no_repeats (map fst l) }  -> ptr_typ

type sp_index (a:Type) : ([@@@strictly_positive] Type -> Type) = 
  | MkSpIndex : sp_index a a

assume
val ptr ([@@@strictly_positive] elt : Type0) : Type0
assume
val offset (#elt:Type) (p:ptr elt) : nat

let array ([@@@strictly_positive] elt : Type0) =
  (p:ptr elt & l:nat { offset p == 0})

[@@expect_failure [3]]
noeq
type t_np (a: Type -> Type) = 
  | T_np : a (t_np (fun _ -> unit)) -> t_np a


noeq
type t_np' (a: [@@@strictly_positive]Type -> Type) = 
  | T_np' : a (t_np' (fun _ -> unit)) -> t_np' a

// let rec fixpoint_pos ([@@@strictly_positive] a:Type) (n:nat) : bool =
//   if n = 0 then false else fixpoint_pos a (n-1)
  

assume
val asn1_id_t : eqtype

assume
val set : eqtype -> Type0

assume
val asn1_id_set : set asn1_id_t

assume
val disjoint (#a:eqtype) (s0 s1: set a) : prop

assume
val union (#a:eqtype) (s0 s1: set a) : set a

type asn1_decorator : Type0 =
  | PLAIN
  | OPTION
  | DEFAULT

let rec asn1_sequence_k_wf' (#[@@@strictly_positive] t:set asn1_id_t -> asn1_decorator -> Type)
                            (li : list (s:set asn1_id_t & d:asn1_decorator & t s d))
                            (s : set asn1_id_t) : prop
  = match li with
    | [] -> True
    | hd :: tl ->
      let (| s', d, _ |) = hd in
      disjoint s s' /\
      (match d with
      | PLAIN -> asn1_sequence_k_wf tl
      | _ -> asn1_sequence_k_wf' tl (union s s'))

and asn1_sequence_k_wf (#[@@@strictly_positive] t:set asn1_id_t -> asn1_decorator -> Type)
                       (li : list (s:set asn1_id_t & d:asn1_decorator & t s d))
                      : prop
= match li with
  | [] -> True
  | hd :: tl ->
    let (|s', d, _|) = hd in 
    match d with
    | PLAIN -> asn1_sequence_k_wf tl
    | OPTION | DEFAULT -> asn1_sequence_k_wf' tl s'

noeq
type asn1_decorated : set asn1_id_t -> asn1_decorator -> Type0 =
  | MkDecorated : f:list (x:set asn1_id_t & y:asn1_decorator & asn1_decorated x y) -> squash (asn1_sequence_k_wf f) -> asn1_decorated asn1_id_set PLAIN

////////////////////////////////////////////////////////////////////////////////
// Adding positivity annotations by subtyping
////////////////////////////////////////////////////////////////////////////////

let a_to_bool (a:Type) : Type = a -> bool
[@@expect_failure]
let a_to_bool_bad ([@@@strictly_positive] a:Type) = a_to_bool a

[@@expect_failure] 
let a_to_bool_bad : ([@@@strictly_positive] a:Type -> Type) = a_to_bool

val pos ([@@@strictly_positive] a : Type0) : Type0
type pos (a:Type0) =
  | MkPos : a -> pos a 

////////////////////////////////////////////////////////////////////////////////
// Unused annotations
////////////////////////////////////////////////////////////////////////////////
[@@expect_failure]
let test_unused_1 ([@@@unused] a:Type) = a

let test_unused_1 ([@@@unused] a:Type) = nat
type use_unused_1 = 
  | MkUseUnused1: test_unused_1 use_unused_1 -> use_unused_1

assume
val test_unused_2 ([@@@unused] a:Type) : eqtype
type use_unused_2 = 
  | MkUseUnused2: test_unused_2 use_unused_2 -> use_unused_2

// It's ok for the type constructor to appear in a arg to itself
// since it appears in an unused position
type use_unused_2' (a:Type) = 
  | MkUseUnused2': use_unused_2' (test_unused_2 (use_unused_2' a)) -> use_unused_2' a


assume
val test_unused_3 ( a:Type) : eqtype
[@@expect_failure]
type use_unused_3 = 
  | MkUseUnused3: test_unused_3 use_unused_3 -> use_unused_3

// The head of the application can be a local name, bound either outside or
// inside of the type being checked
noeq
type use_unused_param (f: (([@@@unused] a:Type) -> Type)) =
  | MkUseUnusedParam: (f (use_unused_param f) -> nat) -> use_unused_param f

noeq
type use_unused_local =
  | MkUseUnusedLocal: (squash (forall (f:(([@@@unused] a:Type0) -> Type0)). f use_unused_local == nat) -> nat) -> use_unused_local

[@@expect_failure]
noeq
type use_not_unused_local =
  | MkUseNotUnusedLocal: (squash (forall (f:(Type0 -> Type0)). f use_not_unused_local == nat) -> nat) -> use_not_unused_local

// or have a type that must be unfolded to find the binder
let unused_fun = (([@@@unused] a:Type0) -> Type0)
assume
val test_unused_4 : unused_fun
noeq
type use_unused_4 =
  | MkUseUnused4: (test_unused_4 use_unused_4 -> nat) -> use_unused_4

// Only the marked argument may mention the type
assume
val test_unused_5 ([@@@unused] a:Type0) (b:Type0) : Type0
noeq
type use_unused_5 =
  | MkUseUnused5: (test_unused_5 use_unused_5 nat -> nat) -> use_unused_5
[@@expect_failure]
noeq
type use_unused_5' =
  | MkUseUnused5': (test_unused_5 nat use_unused_5' -> nat) -> use_unused_5'

// [intro] copies the annotation to the lambda, and only Core checks its body
[@@expect_failure [12]]
let test_unused_tac : ([@@@unused] a:Type0) -> Type0 =
  _ by (let open FStar.Tactics.V2 in
        let a = intro () in exact (`((`#(binding_to_term a)) -> False)))

[@@expect_failure [12]]
let test_unused_tac_refined : (g:(([@@@unused] a:Type0) -> Type0){True}) =
  _ by (let open FStar.Tactics.V2 in
        refine_intro ();
        let a = intro () in exact (`((`#(binding_to_term a)) -> False));
        trivial ())

let test_unused_tac_ok : ([@@@unused] a:Type0) -> Type0 =
  _ by (let open FStar.Tactics.V2 in
        let _ = intro () in exact (`nat))

[@@expect_failure [12]]
let test_strictly_positive_tac : ([@@@strictly_positive] a:Type0) -> Type0 =
  _ by (let open FStar.Tactics.V2 in
        let a = intro () in exact (`((`#(binding_to_term a)) -> False)))

let test_strictly_positive_tac_ok : ([@@@strictly_positive] a:Type0) -> Type0 =
  _ by (let open FStar.Tactics.V2 in
        let a = intro () in exact (`(list (`#(binding_to_term a)))))

// A parameter of an inductive type can be unused
type test_unused_6 ([@@@unused] a:Type0) =
  | MkTestUnused6: nat -> test_unused_6 a
noeq
type use_unused_6 =
  | MkUseUnused6: (test_unused_6 use_unused_6 -> nat) -> use_unused_6

// But not a field or an index, since matching on the constructor recovers them
[@@expect_failure [3]]
noeq
type test_unused_field =
  | MkTestUnusedField: ([@@@unused] a:Type0) -> test_unused_field
[@@expect_failure [3]]
noeq
type test_unused_index : ([@@@unused] a:Type0) -> Type u#1 =
  | MkTestUnusedIndex: a:Type0 -> a -> test_unused_index a
// A use of the parameter in an index of the result type counts too:
// [unused_index a true] has a value exactly when [a] does
[@@expect_failure [3]]
type unused_index ([@@@unused] a:Type0) : bool -> Type0 =
  | MkUnusedIndex : unused_index a (t2b (exists (x:a). True))

type unused_index_ok ([@@@unused] a:Type0) : bool -> Type0 =
  | MkUnusedIndexOk : b:bool -> unused_index_ok a b

[@@expect_failure [3]]
type sp_param_index ([@@@strictly_positive] a:Type0) : Type0 -> Type0 =
  | MkSpParamIndex : sp_param_index a a

type sp_param_index_ok ([@@@strictly_positive] a:Type0) : list a -> Type0 =
  | MkSpParamIndexOk : l:list a -> sp_param_index_ok a l
