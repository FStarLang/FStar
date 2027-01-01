(*
   Copyright 2008-2014 Microsoft Research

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

module FStarC.Syntax.Embeddings

open FStar.Char
include FStarC.Syntax.Embeddings.Base
module Range = FStarC.Range.Type
open FStarC
open FStarC.Effect
open FStarC.Syntax.Syntax
open FStarC.Range
open FStar.VConfig

open FStarC.Class.Show

module BU    = FStarC.Util
module C     = FStarC.Const
module Err   = FStarC.Errors
module Ident = FStarC.Ident
module PC    = FStarC.Parser.Const
module S     = FStarC.Syntax.Syntax
module SS    = FStarC.Syntax.Subst
module U     = FStarC.Syntax.Util

open FStarC.Syntax.Print {}
open FStarC.Syntax.Embeddings.Base

(*********************************************************************

             A NOTE ON FUNCTIONS AND SHADOW TERMS

Shadow terms exist to acomodate strong reduction of plugins.

Suppose we have this function, marked as a plugin to accelerate it
during typechecking:

    [@@plugin]
    let sort (l : list int) : list int = ...

(Plugins are usually tactics, but do not have to be. This discussion
is actually not so relevant for tactics as they do not run in open
contexts.)

Compilation will generate a version that works on _real_ concrete
lists of integers. To call it on a term, as we have to do during
typechecking, we need to wrap it with embeddings:

    sort_term t = embed_intlist (sort (unembed_intlist t))

This turns the term `t` into an actual `list int`, calls the native
sort function, and then reconstructs a term for the resulting list.

After loading the compiled version of that file, `sort_term` is now
loaded as a primitive step in the normalizer (under the name `sort`, of
course), and will be called everytime we find this symbol applied to an
argument. While its argument must have already been reduced (CBV), there
is no guarantee that it is an actual _value_ as we may be in an open
context, e.g. we may be typechecking this formula:

    forall l. sum (sort l) == sum l

or it can be applied to some abstract lid even in a closed
context, or to a Tm_let that we are not currently reducing (e.g. DIV),
etc. So, we may fail (and often do) to unembed the argument term
to obtain a concrete list, hence sort_term is closer to:

    sort_term t = match unembed_intlist t with
                  | None -> None
                  | Some l -> embed_intlist (sort l)

But, instead of stopping reduction with the None, we can instead
use the definition of sort itself, and call the normalizer with
the unfolded definition applied to the symbolic argument. Shadow
terms are term representations of whatever the embedded thing is,
which can be defaulted to when the embedding does not work.

(TODO: what does this do for recursive functions? sounds
  like it would not unfold? Actually, it seems broken:

    [@@plugin]
    let rec mylen (l : list int) : int =
      match l with
      | [] -> 0
      | x::xs -> 1 + mylen xs

    let test (a b c : int) =
      assert (mylen [a;b;c] == mylen [c;b;a]) by begin
        dump "1";
        compute ();
        dump "2";
        trefl ();
        ()
      end

this file works when mylen is not loaded as a plugin, but fails
otherwise since reduction is blocked.)


*********************************************************************)

exception Embedding_failure
exception Unembedding_failure

[@@FStar.Attributes.custard_inline]
let map_shadow (s:shadow_term) (f:term -> ML term) : ML shadow_term =
    Option.map (Thunk.map f) s
let force_shadow (s:shadow_term) = Option.map Thunk.force s

type printer 'a = 'a -> ML string

let unknown_printer (typ:typ) _ =
    Format.fmt1 "unknown %s" (show typ)

let lazy_embed (pa:printer 'a) (et:unit -> ML emb_typ) rng (ta: unit -> ML term) (x:'a) (f:unit -> ML term) : ML term =
    if !Options.debug_embedding
    then Format.print3 "Embedding a %s\n\temb_typ=%s\n\tvalue is %s\n"
                         (show (ta ()))
                         (show (et ()))
                         (pa x);
    if !Options.eager_embedding
    then f()
    else let thunk = Thunk.mk f in
         U.mk_lazy x S.tun (Lazy_embedding (et (), thunk)) (Some rng)

let lazy_unembed (pa:printer 'a) (et: unit -> ML emb_typ) (x:term) (ta: unit -> ML term) (f:term -> ML (option 'a)) : ML (option 'a) =
    let et = et () in
    let x = unmeta_div_results x in
    match x.n with
    | Tm_lazy {blob=b; lkind=Lazy_embedding (et', t)}  ->
      if et <> et'
      || !Options.eager_embedding
      then let res = f (Thunk.force t) in
           let _ = if !Options.debug_embedding
                   then Format.print3 "Unembed cancellation failed\n\t%s <> %s\nvalue is %s\n"
                                (show et)
                                (show et')
                                (match res with None -> "None" | Some x -> "Some " ^ (pa x))
           in
           res
      else let a = Dyn.undyn b in
           let _ = if !Options.debug_embedding
                   then Format.print2 "Unembed cancelled for %s\n\tvalue is %s\n"
                                (show et)
                                  (pa a)
           in
           Some a
    | _ ->
      let aopt = f x in
      let _ = if !Options.debug_embedding
              then Format.print3 "Unembedding:\n\temb_typ=%s\n\tterm is %s\n\tvalue is %s\n"
                               (show et)
                               (show x)
                               (match aopt with None -> "None" | Some a -> "Some " ^ pa a) in
      aopt


let mk_any_emb typ =
    let em = fun t _r _shadow _norm ->
      if !Options.debug_embedding then
        Format.print1 "Embedding abstract: %s\n" (unknown_printer typ t);
      t
    in
    let un = fun t _n ->
      if !Options.debug_embedding then
        Format.print1 "Unembedding abstract: %s\n" (unknown_printer typ t);
      Some t
    in
    mk_emb_full
        em
        un
        (fun () -> typ)
        (unknown_printer typ)
        (fun () -> ET_abstract)

let e_any =
    let em = fun t r _shadow _norm -> { t with pos = r} in
    let un = fun t _n -> Some t in
    mk_emb_full
        em
        un
        (fun () -> S.t_term) // not correct
        show
        (* Not the emb_typ of [term]: [lazy_unembed] would take a list embedded
           with reflection's [e_term] for one of [e_any]. *)
        (fun () -> ET_app ("_any", []))

let e_unit =
    let em (u:unit) rng _shadow _norm : ML term = { U.exp_unit with pos = rng } in
    let un (t0:term) _norm : ML (option unit) =
        let t = U.unascribe t0 in
        match t.n with
        | S.Tm_constant C.Const_unit -> Some ()
        | _ -> None
    in
    mk_emb_full
        em
        un
        (fun () -> S.t_unit)
        (fun _ -> "()")
        (fun () -> ET_app(PC.unit_lid |> Ident.string_of_lid, []))

let e_bool =
    let em (b:bool) rng _shadow _norm : ML term =
        let t = if b then U.exp_true_bool else U.exp_false_bool in
        { t with pos = rng }
    in
    let un (t:term) _norm : ML (option bool) =
        match (SS.compress t).n with
        | Tm_constant(FStarC.Const.Const_bool b) -> Some b
        | _ -> None
    in
    mk_emb_full
        em
        un
        (fun () -> S.t_bool)
        string_of_bool
        (fun () -> ET_app(PC.bool_lid |> Ident.string_of_lid, []))

let e_char =
    let em (c:char) (rng:range) _shadow _norm : ML term =
        let t = U.exp_char c in
        { t with pos = rng }
    in
    let un (t:term) _norm : ML (option char) =
        match (SS.compress t).n with
        | Tm_constant(FStarC.Const.Const_char c) -> Some c
        | _ -> None
    in
    mk_emb_full
        em
        un
        (fun () -> S.t_char)
        BU.string_of_char
        (fun () -> ET_app(PC.char_lid |> Ident.string_of_lid, []))

let e_int =
    let ty = S.t_int in
    let emb_t_int = ET_app(PC.int_lid |> Ident.string_of_lid, []) in
    let em (i:int) (rng:range) _shadow _norm : ML term =
        lazy_embed
            Prims.string_of_int
            (fun () -> emb_t_int)
            rng
            (fun () -> ty)
            i
            (fun () -> U.exp_int i)
    in
    let un (t:term) _norm : ML (option int) =
        lazy_unembed
            Prims.string_of_int
            (fun () -> emb_t_int)
            t
            (fun () -> ty)
            (fun t ->
                match t.n with
                | Tm_constant(FStarC.Const.Const_int (i, _)) -> Some i
                | _ -> None)
    in
    mk_emb_full
        em
        un
        (fun () -> ty)
        show
        (fun () -> emb_t_int)

let e_string =
    let emb_t_string = ET_app(PC.string_lid |> Ident.string_of_lid, []) in
    let em (s:string) (rng:range) _shadow _norm : ML term =
        S.mk (Tm_constant(FStarC.Const.Const_string(s, rng)))
             rng
    in
    let un (t:term) _norm : ML (option string) =
        match (SS.compress t).n with
        | Tm_constant(FStarC.Const.Const_string(s, _)) -> Some s
        | _ -> None
    in
    mk_emb_full
        em
        un
        (fun () -> S.t_string)
        (fun x -> "\"" ^ x ^ "\"")
        (fun () -> emb_t_string)

(* An embedding for reals *as constants*, i.e. into a term Const_real of type
FStar.Real.real. See the note in the interface file: this is deliberately not
an instance, since it would overlap with e_real_literal below. *)
let e_real =
    let ty = S.t_real in
    let emb_t_real = ET_app(PC.real_lid |> Ident.string_of_lid, []) in
    let em (r:Real.real) (rng:range) _shadow _norm : ML term =
      mk (Tm_constant (Const.Const_real r)) rng
    in
    let un (t:term) _norm : ML (option Real.real) =
      match (unmeta_div_results t).n with
      | Tm_constant (Const.Const_real r) -> Some r
      | _ -> None
    in
    mk_emb_full
        em
        un
        (fun () -> ty)
        (fun _ -> "<real>")
        (fun () -> emb_t_real)

(* An embedding for real literals *as literals*, i.e. into a term of type
FStar.RealLiteral.real_literal (a record of a mantissa and an exponent),
instead of a term of type FStar.Real.real as e_real above does. This is
what the reflection API uses for the payload of C_Real.

This is deliberately not an instance, as it would overlap with e_real: both
embed the same (compiler-side) type, but into different F* types. Neither is
an instance; both are always passed explicitly. *)
let e_real_literal =
    let emb_t = ET_app(PC.real_literal_lid |> Ident.string_of_lid, []) in
    let em (r:Real.real) (rng:range) _shadow norm : ML term =
      S.mk_Tm_app (tdataconstr PC.mkreal_literal_lid)
                  [S.as_arg (embed (Real.mantissa r) rng None norm);
                   S.as_arg (embed (Real.exponent r) rng None norm)]
                  rng
    in
    let un (t:term) norm : ML (option Real.real) =
      let hd, args = U.head_and_args_full t in
      match (U.un_uinst hd).n, args with
      | Tm_fvar fv, [(mantissa, _); (exponent, _)] when S.fv_eq_lid fv PC.mkreal_literal_lid ->
        let open FStarC.Class.Monad in
        let! mantissa = try_unembed mantissa norm in
        let! exponent = try_unembed exponent norm in
        (* NB: we reject non-canonical literals rather than canonicalizing
        them, so that unembedding is injective: [em (un t) = t] for every [t]
        this succeeds on. A non-canonical literal is not well-typed at
        FStar.RealLiteral.real_literal anyway. *)
        Real.try_mk mantissa exponent
      | _ -> None
    in
    mk_emb_full
        em
        un
        (fun () -> S.tconst PC.real_literal_lid)
        Real.to_string
        (fun () -> emb_t)

let e_option (ea : embedding 'a) : Tot _ =
    let typ () = S.t_option_of (type_of ea) in
    let emb_t_option_a () =
        ET_app(PC.option_lid |> Ident.string_of_lid, [emb_typ_of 'a ()])
    in
    let printer x = FStarC.Common.string_of_option (printer_of ea) x in
    let em (o:option 'a) (rng:range) shadow norm : ML term =
        lazy_embed
            printer
            emb_t_option_a
            rng
            (fun () -> S.t_option_of (type_of ea))
            o
            (fun () ->
                match o with
                | None ->
                  S.mk_Tm_app (S.mk_Tm_uinst (S.tdataconstr PC.none_lid) [U_zero])
                              [S.iarg (type_of ea)]
                              rng
                | Some a ->
                  let shadow_a = map_shadow shadow (fun t ->
                    let v = Ident.mk_ident ("v", rng) in
                    let some_v = U.mk_field_projector_name_from_ident PC.some_lid v in
                    let some_v_tm = S.fv_to_tm (lid_as_fv some_v None) in
                    S.mk_Tm_app (S.mk_Tm_uinst some_v_tm [U_zero])
                                [S.iarg (type_of ea); S.as_arg t]
                                rng)
                  in
                  S.mk_Tm_app (S.mk_Tm_uinst (S.tdataconstr PC.some_lid) [U_zero])
                              [S.iarg (type_of ea); S.as_arg (embed a rng shadow_a norm)]
                              rng)
    in
    let un (t:term)  norm : ML (option (option 'a)) =
        lazy_unembed
            printer
            emb_t_option_a
            t
            (fun () -> S.t_option_of (type_of ea))
            (fun t ->
                let hd, args = U.head_and_args_full t in
                match (U.un_uinst hd).n, args with
                | Tm_fvar fv, _ when S.fv_eq_lid fv PC.none_lid -> Some None
                | Tm_fvar fv, [_; (a, _)] when S.fv_eq_lid fv PC.some_lid ->
                     Option.bind (try_unembed a norm) (fun a -> Some (Some a))
                | _ -> None)
    in
    mk_emb_full
        em
        un
        typ
        printer
        emb_t_option_a

let e_tuple2 (ea:embedding 'a) (eb:embedding 'b) =
    let typ () = S.t_tuple2_of (type_of ea) (type_of eb) in
    let emb_t_pair () =
        ET_app(PC.lid_tuple2 |> Ident.string_of_lid, [emb_typ_of 'a (); emb_typ_of 'b ()])
    in
    let printer (x, y) =
        Format.fmt2 "(%s, %s)" (printer_of ea x) (printer_of eb y)
    in
    let em (x:('a & 'b)) (rng:range) shadow norm : ML term =
        lazy_embed
            printer
            emb_t_pair
            rng
            typ
            x
            (fun () ->
                let proj i ab =
                    let proj_1 = U.mk_field_projector_name (PC.mk_tuple_data_lid 2 rng) (S.null_bv S.tun) i in
                    let proj_1_tm = S.fv_to_tm (lid_as_fv proj_1 None) in
                    S.mk_Tm_app (S.mk_Tm_uinst proj_1_tm [U_zero])
                                [S.iarg (type_of ea);
                                 S.iarg (type_of eb);
                                 S.as_arg ab] // ab == shadow
                                rng
                in
                let shadow_a = map_shadow shadow (proj 1) in
                let shadow_b = map_shadow shadow (proj 2) in
                S.mk_Tm_app (S.mk_Tm_uinst (S.tdataconstr PC.lid_Mktuple2) [U_zero;U_zero])
                            [S.iarg (type_of ea);
                             S.iarg (type_of eb);
                             S.as_arg (embed (fst x) rng shadow_a norm);
                             S.as_arg (embed (snd x) rng shadow_b norm)]
                            rng)
    in
    let un (t:term)  norm : ML (option ('a & 'b)) =
        lazy_unembed
            printer
            emb_t_pair
            t
            typ
            (fun t ->
                let hd, args = U.head_and_args_full t in
                match (U.un_uinst hd).n, args with
                | Tm_fvar fv, [_; _; (a, _); (b, _)] when S.fv_eq_lid fv PC.lid_Mktuple2 ->
                    let open FStarC.Class.Monad in
                    let! a = try_unembed a norm in
                    let! b = try_unembed b norm in
                    Some (a, b)
                | _ -> None)
    in
    mk_emb_full
        em
        un
        typ
        printer
        emb_t_pair

let e_tuple3 (ea:embedding 'a) (eb:embedding 'b) (ec:embedding 'c) =
    let typ () = S.t_tuple3_of (type_of ea) (type_of eb) (type_of ec) in
    let emb_t_pair () =
        ET_app(PC.lid_tuple3 |> Ident.string_of_lid, [emb_typ_of 'a (); emb_typ_of 'b (); emb_typ_of 'c ()])
    in
    let printer (x, y, z) =
        Format.fmt3 "(%s, %s, %s)" (printer_of ea x) (printer_of eb y) (printer_of ec z)
    in
    let em (tup:('a & 'b & 'c)) (rng:range) shadow norm : ML term =
        let (x1, x2, x3) = tup in
        lazy_embed
            printer
            emb_t_pair
            rng
            typ
            (x1, x2, x3)
            (fun () ->
                let proj i abc =
                    let proj_i = U.mk_field_projector_name (PC.mk_tuple_data_lid 3 rng) (S.null_bv S.tun) i in
                    let proj_i_tm = S.fv_to_tm (lid_as_fv proj_i None) in
                    S.mk_Tm_app (S.mk_Tm_uinst proj_i_tm [U_zero])
                                [S.iarg (type_of ea);
                                 S.iarg (type_of eb);
                                 S.iarg (type_of ec);
                                 S.as_arg abc] // abc == shadow
                                rng
                in
                let shadow_a = map_shadow shadow (proj 1) in
                let shadow_b = map_shadow shadow (proj 2) in
                let shadow_c = map_shadow shadow (proj 3) in
                S.mk_Tm_app (S.mk_Tm_uinst (S.tdataconstr PC.lid_Mktuple3) [U_zero;U_zero;U_zero])
                            [S.iarg (type_of ea);
                             S.iarg (type_of eb);
                             S.iarg (type_of ec);
                             S.as_arg (embed x1 rng shadow_a norm);
                             S.as_arg (embed x2 rng shadow_b norm);
                             S.as_arg (embed x3 rng shadow_c norm)]
                            rng)
    in
    let un (t:term) norm : ML (option ('a & 'b & 'c)) =
        lazy_unembed
            printer
            emb_t_pair
            t
            typ
            (fun t ->
                let hd, args = U.head_and_args_full t in
                match (U.un_uinst hd).n, args with
                | Tm_fvar fv, [_; _; _; (a, _); (b, _); (c, _)] when S.fv_eq_lid fv PC.lid_Mktuple3 ->
                    let open FStarC.Class.Monad in
                    let! a = try_unembed a norm in
                    let! b = try_unembed b norm in
                    let! c = try_unembed c norm in
                    Some (a, b, c)
                | _ -> None)
    in
    mk_emb_full
        em
        un
        typ
        printer
        emb_t_pair

let e_tuple4 (ea:embedding 'a) (eb:embedding 'b) (ec:embedding 'c) (ed:embedding 'd) =
    let typ () = S.t_tuple4_of (type_of ea) (type_of eb) (type_of ec) (type_of ed) in
    let emb_t_pair () =
        ET_app(PC.lid_tuple4 |> Ident.string_of_lid, [emb_typ_of 'a (); emb_typ_of 'b (); emb_typ_of 'c (); emb_typ_of 'd ()])
    in
    let printer (x, y, z, w) =
        Format.fmt4 "(%s, %s, %s, %s)" (printer_of ea x) (printer_of eb y) (printer_of ec z) (printer_of ed w)
    in
    let em (tup:('a & 'b & 'c & 'd)) (rng:range) shadow norm : ML term =
        let (x1, x2, x3, x4) = tup in
        lazy_embed
            printer
            emb_t_pair
            rng
            typ
            (x1, x2, x3, x4)
            (fun () ->
                let proj i abcd =
                    let proj_i = U.mk_field_projector_name (PC.mk_tuple_data_lid 4 rng) (S.null_bv S.tun) i in
                    let proj_i_tm = S.fv_to_tm (lid_as_fv proj_i None) in
                    S.mk_Tm_app (S.mk_Tm_uinst proj_i_tm [U_zero])
                                [S.iarg (type_of ea);
                                 S.iarg (type_of eb);
                                 S.iarg (type_of ec);
                                 S.iarg (type_of ed);
                                 S.as_arg abcd] // abc == shadow
                                rng
                in
                let shadow_a = map_shadow shadow (proj 1) in
                let shadow_b = map_shadow shadow (proj 2) in
                let shadow_c = map_shadow shadow (proj 3) in
                let shadow_d = map_shadow shadow (proj 4) in
                S.mk_Tm_app (S.mk_Tm_uinst (S.tdataconstr PC.lid_Mktuple4) [U_zero;U_zero;U_zero;U_zero])
                            [S.iarg (type_of ea);
                             S.iarg (type_of eb);
                             S.iarg (type_of ec);
                             S.iarg (type_of ed);
                             S.as_arg (embed x1 rng shadow_a norm);
                             S.as_arg (embed x2 rng shadow_b norm);
                             S.as_arg (embed x3 rng shadow_c norm);
                             S.as_arg (embed x4 rng shadow_d norm)]
                            rng)
    in
    let un (t:term) norm : ML (option ('a & 'b & 'c & 'd)) =
        lazy_unembed
            printer
            emb_t_pair
            t
            typ
            (fun t ->
                let hd, args = U.head_and_args_full t in
                match (U.un_uinst hd).n, args with
                | Tm_fvar fv, [_; _; _; _; (a, _); (b, _); (c, _); (d, _)] when S.fv_eq_lid fv PC.lid_Mktuple4 ->
                    let open FStarC.Class.Monad in
                    let! a = try_unembed a norm in
                    let! b = try_unembed b norm in
                    let! c = try_unembed c norm in
                    let! d = try_unembed d norm in
                    Some (a, b, c, d)
                | _ -> None)
    in
    mk_emb_full
        em
        un
        typ
        printer
        emb_t_pair

let e_tuple5 (ea:embedding 'a) (eb:embedding 'b) (ec:embedding 'c) (ed:embedding 'd) (ee:embedding 'e) =
    let typ () = S.t_tuple5_of (type_of ea) (type_of eb) (type_of ec) (type_of ed) (type_of ee) in
    let emb_t_pair () =
        ET_app(PC.lid_tuple5 |> Ident.string_of_lid, [emb_typ_of 'a (); emb_typ_of 'b (); emb_typ_of 'c (); emb_typ_of 'd (); emb_typ_of 'e ()])
    in
    let printer (x, y, z, w, v) =
        Format.fmt5 "(%s, %s, %s, %s, %s)" (printer_of ea x) (printer_of eb y) (printer_of ec z) (printer_of ed w) (printer_of ee v)
    in
    let em (tup:('a & 'b & 'c & 'd & 'e)) (rng:range) shadow norm : ML term =
        let (x1, x2, x3, x4, x5) = tup in
        lazy_embed
            printer
            emb_t_pair
            rng
            typ
            (x1, x2, x3, x4, x5)
            (fun () ->
                let proj i abcde =
                    let proj_i = U.mk_field_projector_name (PC.mk_tuple_data_lid 5 rng) (S.null_bv S.tun) i in
                    let proj_i_tm = S.fv_to_tm (lid_as_fv proj_i None) in
                    S.mk_Tm_app (S.mk_Tm_uinst proj_i_tm [U_zero])
                                [S.iarg (type_of ea);
                                 S.iarg (type_of eb);
                                 S.iarg (type_of ec);
                                 S.iarg (type_of ed);
                                 S.iarg (type_of ee);
                                 S.as_arg abcde] // abc == shadow
                                rng
                in
                let shadow_a = map_shadow shadow (proj 1) in
                let shadow_b = map_shadow shadow (proj 2) in
                let shadow_c = map_shadow shadow (proj 3) in
                let shadow_d = map_shadow shadow (proj 4) in
                let shadow_e = map_shadow shadow (proj 5) in
                S.mk_Tm_app (S.mk_Tm_uinst (S.tdataconstr PC.lid_Mktuple5) [U_zero;U_zero;U_zero;U_zero;U_zero])
                            [S.iarg (type_of ea);
                             S.iarg (type_of eb);
                             S.iarg (type_of ec);
                             S.iarg (type_of ed);
                             S.iarg (type_of ee);
                             S.as_arg (embed x1 rng shadow_a norm);
                             S.as_arg (embed x2 rng shadow_b norm);
                             S.as_arg (embed x3 rng shadow_c norm);
                             S.as_arg (embed x4 rng shadow_d norm);
                             S.as_arg (embed x5 rng shadow_e norm)]
                            rng)
    in
    let un (t:term) norm : ML (option ('a & 'b & 'c & 'd & 'e)) =
        lazy_unembed
            printer
            emb_t_pair
            t
            typ
            (fun t ->
                let hd, args = U.head_and_args_full t in
                match (U.un_uinst hd).n, args with
                | Tm_fvar fv, [_; _; _; _; _; (a, _); (b, _); (c, _); (d, _); (e, _)] when S.fv_eq_lid fv PC.lid_Mktuple5 ->
                    let open FStarC.Class.Monad in
                    let! a = try_unembed a norm in
                    let! b = try_unembed b norm in
                    let! c = try_unembed c norm in
                    let! d = try_unembed d norm in
                    let! e = try_unembed e norm in
                    Some (a, b, c, d, e)
                | _ -> None)
    in
    mk_emb_full
        em
        un
        typ
        printer
        emb_t_pair

let e_either (ea:embedding 'a) (eb:embedding 'b) =
    let typ () = S.t_either_of (type_of ea) (type_of eb) in
    let emb_t_sum_a_b () =
        ET_app(PC.either_lid |> Ident.string_of_lid, [emb_typ_of 'a (); emb_typ_of 'b ()])
    in
    let printer s =
        match s with
        | Inl a -> Format.fmt1 "Inl %s" (printer_of ea a)
        | Inr b -> Format.fmt1 "Inr %s" (printer_of eb b)
    in
    let em (s:either 'a 'b) (rng:range) shadow norm : ML term =
        lazy_embed
            printer
            emb_t_sum_a_b
            rng
            typ
            s
            (* Eagerly compute which closure we want, but thunk the actual embedding *)
            (match s with
             | Inl a ->
                (fun () ->
                let shadow_a = map_shadow shadow (fun t ->
                  let v = Ident.mk_ident ("v", rng) in
                  let some_v = U.mk_field_projector_name_from_ident PC.inl_lid v in
                  let some_v_tm = S.fv_to_tm (lid_as_fv some_v None) in
                  S.mk_Tm_app (S.mk_Tm_uinst some_v_tm [U_zero])
                              [S.iarg (type_of ea); S.iarg (type_of eb); S.as_arg t]
                              rng)
                in
                S.mk_Tm_app (S.mk_Tm_uinst (S.tdataconstr PC.inl_lid) [U_zero;U_zero])
                            [S.iarg (type_of ea);
                             S.iarg (type_of eb);
                             S.as_arg (embed a rng shadow_a norm)]
                            rng)
             | Inr b ->
                (fun () ->
                let shadow_b = map_shadow shadow (fun t ->
                  let v = Ident.mk_ident ("v", rng) in
                  let some_v = U.mk_field_projector_name_from_ident PC.inr_lid v in
                  let some_v_tm = S.fv_to_tm (lid_as_fv some_v None) in
                  S.mk_Tm_app (S.mk_Tm_uinst some_v_tm [U_zero])
                              [S.iarg (type_of ea); S.iarg (type_of eb); S.as_arg t]
                              rng)
                in
                S.mk_Tm_app (S.mk_Tm_uinst (S.tdataconstr PC.inr_lid) [U_zero;U_zero])
                            [S.iarg (type_of ea);
                             S.iarg (type_of eb);
                             S.as_arg (embed b rng shadow_b norm)]
                            rng)
             )
    in
    let un (t:term) norm : ML (option (either 'a 'b)) =
        lazy_unembed
            printer
            emb_t_sum_a_b
            t
            typ
            (fun t ->
                let hd, args = U.head_and_args_full t in
                match (U.un_uinst hd).n, args with
                | Tm_fvar fv, [_; _; (a, _)] when S.fv_eq_lid fv PC.inl_lid ->
                    Option.bind (try_unembed a norm) (fun a ->
                    Some (Inl a))
                | Tm_fvar fv, [_; _; (b, _)] when S.fv_eq_lid fv PC.inr_lid ->
                    Option.bind (try_unembed b norm) (fun b ->
                    Some (Inr b))
                | _ ->
                    None)
    in
    mk_emb_full
        em
        un
        typ
        printer
        emb_t_sum_a_b

let e_list (ea:embedding 'a) =
    let typ () = S.t_list_of (type_of ea) in
    let emb_t_list_a () =
        ET_app(PC.list_lid |> Ident.string_of_lid, [emb_typ_of 'a ()])
    in
    let printer =
        (fun (l:list 'a) -> "[" ^ (List.map (printer_of ea) l |> String.concat "; ") ^ "]")
    in
    let rec em (l:list 'a) (rng:range) shadow_l norm : ML term =
        lazy_embed
            printer
            emb_t_list_a
            rng
            typ
            l
            (fun () ->
                let t = S.iarg (type_of ea) in
                match l with
                | [] ->
                  S.mk_Tm_app (S.mk_Tm_uinst (S.tdataconstr PC.nil_lid) [U_zero]) //NS: the universe here is bogus
                              [t]
                              rng
                | hd::tl ->
                  let cons =
                      S.mk_Tm_uinst (S.tdataconstr PC.cons_lid) [U_zero]
                  in
                  let proj f cons_tm =
                    let fid = Ident.mk_ident (f, rng) in
                    let proj = U.mk_field_projector_name_from_ident PC.cons_lid fid in
                    let proj_tm = S.fv_to_tm (lid_as_fv proj None) in
                    S.mk_Tm_app (S.mk_Tm_uinst proj_tm [U_zero])
                                [S.iarg (type_of ea);
                                 S.as_arg cons_tm]
                                rng
                  in
                  let shadow_hd = map_shadow shadow_l (proj "hd") in
                  let shadow_tl = map_shadow shadow_l (proj "tl") in
                  S.mk_Tm_app cons
                              [t;
                               S.as_arg (embed hd rng shadow_hd norm);
                               S.as_arg (em tl rng shadow_tl norm)]
                              rng)
    in
    let rec un (t:term) norm : ML (option (list 'a)) =
        lazy_unembed
            printer
            emb_t_list_a
            t
            typ
            (fun t ->
                let hd, args = U.head_and_args_full t in
                match (U.un_uinst hd).n, args with
                | Tm_fvar fv, _
                    when S.fv_eq_lid fv PC.nil_lid -> Some []

                | Tm_fvar fv, [(_, Q_Implicit); (hd, Q_Explicit); (tl, Q_Explicit)]
                | Tm_fvar fv, [(hd, Q_Explicit); (tl, Q_Explicit)]
                    when S.fv_eq_lid fv PC.cons_lid ->
                    Option.bind (try_unembed hd norm) (fun hd ->
                    Option.bind (un tl norm) (fun tl ->
                    Some (hd :: tl)))
                | _ ->
                    None)
    in
    mk_emb_full
        em
        un
        typ
        printer
        emb_t_list_a

let e_string_list = e_list e_string

(* the steps as terms *)
let steps_Simpl         = tconst PC.steps_simpl
let steps_Weak          = tconst PC.steps_weak
let steps_HNF           = tconst PC.steps_hnf
let steps_Primops       = tconst PC.steps_primops
let steps_Delta         = tconst PC.steps_delta
let steps_Zeta          = tconst PC.steps_zeta
let steps_ZetaFull      = tconst PC.steps_zeta_full
let steps_Iota          = tconst PC.steps_iota
let steps_Reify         = tconst PC.steps_reify
let steps_NormDebug     = tconst PC.steps_norm_debug
let steps_UnfoldOnly    = tconst PC.steps_unfoldonly
let steps_UnfoldOnce    = tconst PC.steps_unfoldonce
let steps_UnfoldFully   = tconst PC.steps_unfoldonly
let steps_UnfoldAttr    = tconst PC.steps_unfoldattr
let steps_UnfoldQual    = tconst PC.steps_unfoldqual
let steps_UnfoldNamespace = tconst PC.steps_unfoldnamespace
let steps_Unascribe     = tconst PC.steps_unascribe
let steps_NBE           = tconst PC.steps_nbe
let steps_Unmeta        = tconst PC.steps_unmeta
let steps_ReduceProjections = tconst PC.steps_reduce_projections
let steps_DelayedImplicits = tconst PC.steps_delayed_implicits

let e_norm_step : embedding NormSteps.norm_step =
  let open FStarC.NormSteps in
    let typ () = S.t_norm_step in
    let emb_t_norm_step () = ET_app (PC.norm_step_lid |> Ident.string_of_lid, []) in
    let printer _ = "norm_step" in
    let em (n:NormSteps.norm_step) (rng:range) _shadow norm : ML term =
        lazy_embed
            printer
            emb_t_norm_step
            rng
            typ
            n
            (fun () ->
                match n with
                | Simpl ->
                    steps_Simpl
                | Weak ->
                    steps_Weak
                | HNF ->
                    steps_HNF
                | Primops ->
                    steps_Primops
                | Delta ->
                    steps_Delta
                | Zeta ->
                    steps_Zeta
                | ZetaFull ->
                    steps_ZetaFull
                | Iota ->
                    steps_Iota
                | Unascribe ->
                    steps_Unascribe
                | NBE ->
                    steps_NBE
                | Unmeta ->
                    steps_Unmeta
                | Reify ->
                    steps_Reify
                | NormDebug ->
                    steps_NormDebug
                | UnfoldOnly l ->
                    S.mk_Tm_app steps_UnfoldOnly [S.as_arg (embed l rng None norm)]
                                rng
                | UnfoldOnce l ->
                    S.mk_Tm_app steps_UnfoldOnce [S.as_arg (embed l rng None norm)]
                                rng
                | UnfoldFully l ->
                    S.mk_Tm_app steps_UnfoldFully [S.as_arg (embed l rng None norm)]
                                rng
                | UnfoldAttr l ->
                    S.mk_Tm_app steps_UnfoldAttr [S.as_arg (embed l rng None norm)]
                                rng
                | UnfoldQual l ->
                    S.mk_Tm_app steps_UnfoldQual [S.as_arg (embed l rng None norm)]
                                rng
                | UnfoldNamespace l ->
                    S.mk_Tm_app steps_UnfoldNamespace [S.as_arg (embed l rng None norm)]
                                rng

                | ReduceProjections ->
                    steps_ReduceProjections
                | DelayedImplicits ->
                    steps_DelayedImplicits

                )
    in
    let un (t:term) norm : ML (option NormSteps.norm_step) =
        lazy_unembed
            printer
            emb_t_norm_step
            t
            typ
            (fun t ->
                let hd, args = U.head_and_args_full t in
                match (U.un_uinst hd).n, args with
                | Tm_fvar fv, [] when S.fv_eq_lid fv PC.steps_simpl ->
                    Some Simpl
                | Tm_fvar fv, [] when S.fv_eq_lid fv PC.steps_weak ->
                    Some Weak
                | Tm_fvar fv, [] when S.fv_eq_lid fv PC.steps_hnf ->
                    Some HNF
                | Tm_fvar fv, [] when S.fv_eq_lid fv PC.steps_primops ->
                    Some Primops
                | Tm_fvar fv, [] when S.fv_eq_lid fv PC.steps_delta ->
                    Some Delta
                | Tm_fvar fv, [] when S.fv_eq_lid fv PC.steps_zeta ->
                    Some Zeta
                | Tm_fvar fv, [] when S.fv_eq_lid fv PC.steps_zeta_full ->
                    Some ZetaFull
                | Tm_fvar fv, [] when S.fv_eq_lid fv PC.steps_iota ->
                    Some Iota
                | Tm_fvar fv, [] when S.fv_eq_lid fv PC.steps_unascribe ->
                    Some Unascribe
                | Tm_fvar fv, [] when S.fv_eq_lid fv PC.steps_nbe ->
                    Some NBE
                | Tm_fvar fv, [] when S.fv_eq_lid fv PC.steps_unmeta ->
                    Some Unmeta
                | Tm_fvar fv, [] when S.fv_eq_lid fv PC.steps_reify ->
                    Some Reify
                | Tm_fvar fv, [] when S.fv_eq_lid fv PC.steps_norm_debug ->
                    Some NormDebug
                | Tm_fvar fv, [(l, _)] when S.fv_eq_lid fv PC.steps_unfoldonly ->
                    Option.bind (try_unembed l norm) (fun ss ->
                    Some <| UnfoldOnly ss)
                | Tm_fvar fv, [(l, _)] when S.fv_eq_lid fv PC.steps_unfoldonce ->
                    Option.bind (try_unembed l norm) (fun ss ->
                    Some <| UnfoldOnce ss)
                | Tm_fvar fv, [(l, _)] when S.fv_eq_lid fv PC.steps_unfoldfully ->
                    Option.bind (try_unembed l norm) (fun ss ->
                    Some <| UnfoldFully ss)
                | Tm_fvar fv, [(l, _)] when S.fv_eq_lid fv PC.steps_unfoldattr ->
                    Option.bind (try_unembed l norm) (fun ss ->
                    Some <| UnfoldAttr ss)
                | Tm_fvar fv, [(l, _)] when S.fv_eq_lid fv PC.steps_unfoldqual ->
                    Option.bind (try_unembed l norm) (fun ss ->
                    Some <| UnfoldQual ss)
                | Tm_fvar fv, [(l, _)] when S.fv_eq_lid fv PC.steps_unfoldnamespace ->
                    Option.bind (try_unembed l norm) (fun ss ->
                    Some <| UnfoldNamespace ss)
                | Tm_fvar fv, [] when S.fv_eq_lid fv PC.steps_reduce_projections ->
                    Some ReduceProjections
                | Tm_fvar fv, [] when S.fv_eq_lid fv PC.steps_delayed_implicits ->
                    Some DelayedImplicits
                | _ -> None)
    in
    mk_emb_full
        em
        un
        typ
        printer
        emb_t_norm_step

let e_vconfig =
    let em (vcfg:vconfig) (rng:Range.t) _shadow norm : ML term =
      (* The order is very important here, even if this is a record. *)
      S.mk_Tm_app (tdataconstr PC.mkvconfig_lid) // TODO: should this be a record constructor? does it matter?
                  [S.as_arg (embed vcfg.initial_fuel                              rng None norm);
                   S.as_arg (embed vcfg.max_fuel                                  rng None norm);
                   S.as_arg (embed vcfg.initial_ifuel                             rng None norm);
                   S.as_arg (embed vcfg.max_ifuel                                 rng None norm);
                   S.as_arg (embed vcfg.no_smt                                    rng None norm);
                   S.as_arg (embed vcfg.quake_lo                                  rng None norm);
                   S.as_arg (embed vcfg.quake_hi                                  rng None norm);
                   S.as_arg (embed vcfg.quake_keep                                rng None norm);
                   S.as_arg (embed vcfg.retry                                     rng None norm);
                   S.as_arg (embed vcfg.smtencoding_elim_box                      rng None norm);
                   S.as_arg (embed vcfg.smtencoding_nl_arith_repr                 rng None norm);
                   S.as_arg (embed vcfg.smtencoding_l_arith_repr                  rng None norm);
                   S.as_arg (embed vcfg.tcnorm                                    rng None norm);
                   S.as_arg (embed vcfg.no_plugins                                rng None norm);
                   S.as_arg (embed vcfg.no_tactics                                rng None norm);
                   S.as_arg (embed vcfg.z3cliopt                                  rng None norm);
                   S.as_arg (embed vcfg.z3smtopt                                  rng None norm);
                   S.as_arg (embed vcfg.z3refresh                                 rng None norm);
                   S.as_arg (embed vcfg.z3rlimit                                  rng None norm);
                   S.as_arg (embed vcfg.z3rlimit_factor                           rng None norm);
                   S.as_arg (embed vcfg.z3seed                                    rng None norm);
                   S.as_arg (embed vcfg.z3version                                 rng None norm);
                   S.as_arg (embed vcfg.trivial_pre_for_unannotated_effectful_fns rng None norm);
                  ]
                  rng
    in
    let un (t:term) norm : ML (option vconfig) =
        let hd, args = U.head_and_args_full t in
        match (U.un_uinst hd).n, args with
        (* Sigh *)
        | Tm_fvar fv, [
            (initial_fuel, _);
            (max_fuel, _);
            (initial_ifuel, _);
            (max_ifuel, _);
            (no_smt, _);
            (quake_lo, _);
            (quake_hi, _);
            (quake_keep, _);
            (retry, _);
            (smtencoding_elim_box, _);
            (smtencoding_nl_arith_repr, _);
            (smtencoding_l_arith_repr, _);
            (tcnorm, _);
            (no_plugins, _);
            (no_tactics, _);
            (z3cliopt, _);
            (z3smtopt, _);
            (z3refresh, _);
            (z3rlimit, _);
            (z3rlimit_factor, _);
            (z3seed, _);
            (z3version, _);
            (trivial_pre_for_unannotated_effectful_fns, _)
            ] when S.fv_eq_lid fv PC.mkvconfig_lid ->
                  let open FStarC.Class.Monad in
                  let! initial_fuel = try_unembed initial_fuel norm in
                  let! max_fuel = try_unembed max_fuel norm in
                  let! initial_ifuel = try_unembed initial_ifuel norm in
                  let! max_ifuel = try_unembed max_ifuel norm in
                  let! no_smt = try_unembed no_smt norm in
                  let! quake_lo = try_unembed quake_lo norm in
                  let! quake_hi = try_unembed quake_hi norm in
                  let! quake_keep = try_unembed quake_keep norm in
                  let! retry = try_unembed retry norm in
                  let! smtencoding_elim_box = try_unembed smtencoding_elim_box norm in
                  let! smtencoding_nl_arith_repr = try_unembed smtencoding_nl_arith_repr norm in
                  let! smtencoding_l_arith_repr = try_unembed smtencoding_l_arith_repr norm in
                  let! tcnorm = try_unembed tcnorm norm in
                  let! no_plugins = try_unembed no_plugins norm in
                  let! no_tactics = try_unembed no_tactics norm in
                  let! z3cliopt = try_unembed z3cliopt norm in
                  let! z3smtopt = try_unembed z3smtopt norm in
                  let! z3refresh = try_unembed z3refresh norm in
                  let! z3rlimit = try_unembed z3rlimit norm in
                  let! z3rlimit_factor = try_unembed z3rlimit_factor norm in
                  let! z3seed = try_unembed z3seed norm in
                  let! z3version = try_unembed z3version norm in
                  let! trivial_pre_for_unannotated_effectful_fns = try_unembed trivial_pre_for_unannotated_effectful_fns norm in
                  Some ({
                    initial_fuel = initial_fuel;
                    max_fuel = max_fuel;
                    initial_ifuel = initial_ifuel;
                    max_ifuel = max_ifuel;
                    no_smt = no_smt;
                    quake_lo = quake_lo;
                    quake_hi = quake_hi;
                    quake_keep = quake_keep;
                    retry = retry;
                    smtencoding_elim_box = smtencoding_elim_box;
                    smtencoding_nl_arith_repr = smtencoding_nl_arith_repr;
                    smtencoding_l_arith_repr = smtencoding_l_arith_repr;
                    tcnorm = tcnorm;
                    no_plugins = no_plugins;
                    no_tactics = no_tactics;
                    z3cliopt = z3cliopt;
                    z3smtopt = z3smtopt;
                    z3refresh = z3refresh;
                    z3rlimit = z3rlimit;
                    z3rlimit_factor = z3rlimit_factor;
                    z3seed = z3seed;
                    z3version = z3version;
                    trivial_pre_for_unannotated_effectful_fns = trivial_pre_for_unannotated_effectful_fns;
                  })
        | _ ->
          None
    in
    mk_emb_full
        em
        un
        (fun () -> S.t_vconfig)
        (fun _ -> "vconfig")
        (fun () -> ET_app (PC.vconfig_lid |> Ident.string_of_lid, []))

let e_order =
  let open FStarC.Order in
  let ord_Lt_lid = Ident.lid_of_path (["FStar"; "Order"; "Lt"]) Range.dummyRange in
  let ord_Eq_lid = Ident.lid_of_path (["FStar"; "Order"; "Eq"]) Range.dummyRange in
  let ord_Gt_lid = Ident.lid_of_path (["FStar"; "Order"; "Gt"]) Range.dummyRange in
  let ord_Lt = tdataconstr ord_Lt_lid in
  let ord_Eq = tdataconstr ord_Eq_lid in
  let ord_Gt = tdataconstr ord_Gt_lid in
  let ord_Lt_fv = lid_as_fv ord_Lt_lid (Some Data_ctor) in
  let ord_Eq_fv = lid_as_fv ord_Eq_lid (Some Data_ctor) in
  let ord_Gt_fv = lid_as_fv ord_Gt_lid (Some Data_ctor) in
  let embed_order (o:order) rng shadow cb : term =
      let r =
      match o with
      | Lt -> ord_Lt
      | Eq -> ord_Eq
      | Gt -> ord_Gt
      in { r with pos = rng }
  in
  let unembed_order (t:term) cb : ML (option order) =
      let t = U.unascribe t in
      let hd, args = U.head_and_args_full t in
      match (U.un_uinst hd).n, args with
      | Tm_fvar fv, [] when S.fv_eq_lid fv ord_Lt_lid -> Some Lt
      | Tm_fvar fv, [] when S.fv_eq_lid fv ord_Eq_lid -> Some Eq
      | Tm_fvar fv, [] when S.fv_eq_lid fv ord_Gt_lid -> Some Gt
      | _ ->
          None
  in
  mk_emb embed_order unembed_order (lid_as_fv PC.order_lid None)

let or_else (f: option 'a) (g:unit -> 'a) =
    match f with
    | Some x -> x
    | None -> g ()

let e_arrow (ea:embedding 'a) (eb:embedding 'b) : Tot (embedding ('a -> 'b)) =
    let typ () =
        U.arrow_ln [S.mk_binder (S.null_bv (type_of ea))]
                   (S.mk_Total (type_of eb))
    in
    let emb_t_arr_a_b () = ET_fun(emb_typ_of 'a (), emb_typ_of 'b ()) in
    let printer (f:'a -> 'b) = "<fun>" in
    let em (f:('a -> 'b)) rng shadow_f (norm:norm_cb) : ML term =
        // let f_wrapped (x:term) =
        //     let shadow_app = map_shadow shadow_f (fun f ->
        //         S.mk_Tm_app f [S.as_arg x] None rng)
        //     in
        //     or_else
        //     (BU.map_opt (unembed ea x true norm) (fun x ->
        //         embed eb (f x) rng shadow_app norm))
        //     (fun () ->
        //         match force_shadow shadow_app with
        //         | None -> raise Embedding_failure
        //         | Some app -> norm (BU.Inr app))
        // in
        lazy_embed
            printer
            emb_t_arr_a_b
            rng
            typ
            f //f_wrapped
            (fun () ->
                match force_shadow shadow_f with
                | None -> raise Embedding_failure //TODO: dodgy
                | Some repr_f ->
                  if !Options.debug_embedding then
                  Format.print2 "e_arrow forced back to term using shadow %s; repr=%s\n"
                                   (show repr_f)
                                   (BU.stack_dump());
                  let res = norm (Inr repr_f) in
                  if !Options.debug_embedding then
                  Format.print3 "e_arrow forced back to term using shadow %s; repr=%s\n\t%s\n"
                                   (show repr_f)
                                   (show res)
                                   (BU.stack_dump());
                  res)
    in
    let un (f:term) (norm:norm_cb) : ML (option ('a -> 'b)) =
        lazy_unembed
            printer
            emb_t_arr_a_b
            f
            typ
            (fun f ->
                let f_wrapped (a:'a) : ML 'b =
                    if !Options.debug_embedding then
                    Format.print2 "Calling back into normalizer for %s\n%s\n"
                              (show f)
                              (BU.stack_dump());
                    let a_tm = embed a f.pos None norm in
                    let b_tm = norm (Inr (S.mk_Tm_app f [S.as_arg a_tm] f.pos)) in
                    match unembed b_tm norm with
                    | None -> raise Unembedding_failure
                    | Some b -> b
                in
                Some (coerce_eq () f_wrapped))
    in
    mk_emb_full
        em
        un
        typ
        printer
        emb_t_arr_a_b

let e_sealed (ea : embedding 'a) : Tot (embedding (Sealed.sealed 'a)) =
    let typ () = S.t_sealed_of (type_of ea) in
    let emb_ty_a () =
        ET_app(PC.sealed_lid |> Ident.string_of_lid, [emb_typ_of 'a ()])
    in
    let printer x = "(seal " ^ printer_of ea (Sealed.unseal x) ^ ")" in
    let em (a:Sealed.sealed 'a) (rng:range) shadow norm : ML term =
      let shadow_a =
        (* TODO: this application below is in TAC.. OK? *)
        map_shadow shadow (fun t ->
          let unseal = U.fvar_const PC.unseal_lid in
          S.mk_Tm_app (S.mk_Tm_uinst unseal [U_zero])
                      [S.iarg (type_of ea); S.as_arg t]
                      rng)
      in
      S.mk_Tm_app (S.mk_Tm_uinst (U.fvar_const PC.seal_lid) [U_zero])
                  [S.iarg (type_of ea); S.as_arg (embed (Sealed.unseal a) rng shadow_a norm)]
                  rng
    in
    let un (t:term) norm : ML (option (Sealed.sealed 'a)) =
      let hd, args = U.head_and_args_full t in
      match (U.un_uinst hd).n, args with
      | Tm_fvar fv, [_; (a, _)] when S.fv_eq_lid fv PC.seal_lid ->
           // Just relay it
           Class.Monad.fmap Sealed.seal <| try_unembed a norm
      | _ ->
           None
    in
    mk_emb_full
        em
        un
        typ
        printer
        emb_ty_a

(*
 * Embed a range as a FStar.Range.range. Ranges are no longer sealed, so this is
 * the single embedding for the (unsealed) range type.
 *)
instance e_range : embedding Range.t =
    let em (r:range) (rng:range) _shadow _norm : ML term =
        S.mk (Tm_constant (C.Const_range r)) rng
    in
    let un (t:term) _norm : ML (option range) =
        match (SS.compress t).n with
        | Tm_constant (C.Const_range r) -> Some r
        | _ -> None
    in
    mk_emb_full
        em
        un
        (fun () -> S.t_range)
        show
        (fun () -> ET_app (PC.range_lid |> Ident.string_of_lid, []))

let e_issue : embedding Err.issue = e_lazy Lazy_issue (S.fvar PC.issue_lid None)
let e_document : embedding Pprint.document = e_lazy Lazy_doc (S.fvar PC.document_lid None)

 /////////////////////////////////////////////////////////////////////
 //Registering top-level functions
 /////////////////////////////////////////////////////////////////////

let arrow_as_prim_step_1 (ea:embedding 'a) (eb:embedding 'b)
                         (f:'a -> 'b) (fv_lid:Ident.lid) norm
   : universes -> args -> ML (option term) =
    let rng = Ident.range_of_lid fv_lid in
    let f_wrapped _us args =
        //arity mismatches are handled by the caller
        let [(x, _)] = args in
        let shadow_app =
            Some (Thunk.mk (fun () -> S.mk_Tm_app (norm (Inl fv_lid)) args rng))
        in
        match
            try_unembed x norm |> Option.map (fun x ->
            embed (f x) rng shadow_app norm)
        with
        // NB: this always returns a Some
        | Some x -> Some x
        | None -> force_shadow shadow_app
    in
    f_wrapped

let arrow_as_prim_step_2 (ea:embedding 'a) (eb:embedding 'b) (ec:embedding 'c)
                         (f:'a -> 'b -> 'c) fv_lid norm
   : universes -> args -> ML (option term) =
    let rng = Ident.range_of_lid fv_lid in
    let f_wrapped _us args =
        //arity mismatches are handled by the caller
        let [(x, _); (y, _)] = args in
        let shadow_app =
            Some (Thunk.mk (fun () -> S.mk_Tm_app (norm (Inl fv_lid)) args rng))
        in
        match
            (Option.bind (try_unembed x norm) (fun x ->
             Option.bind (try_unembed y norm) (fun y ->
             Some (embed (f x y) rng shadow_app norm))))
        with
        // NB: this always returns a Some
        | Some x -> Some x
        | None -> force_shadow shadow_app
    in
    f_wrapped

let arrow_as_prim_step_3 (ea:embedding 'a) (eb:embedding 'b)
                         (ec:embedding 'c) (ed:embedding 'd)
                         (f:'a -> 'b -> 'c -> 'd) fv_lid norm
   : universes -> args -> ML (option term) =
    let rng = Ident.range_of_lid fv_lid in
    let f_wrapped _us args =
        //arity mismatches are handled by the caller
        let [(x, _); (y, _); (z, _)] = args in
        let shadow_app =
            Some (Thunk.mk (fun () -> S.mk_Tm_app (norm (Inl fv_lid)) args rng))
        in
        match
            (Option.bind (try_unembed x norm) (fun x ->
             Option.bind (try_unembed y norm) (fun y ->
             Option.bind (try_unembed z norm) (fun z ->
             Some (embed (f x y z) rng shadow_app norm)))))
        with
        // NB: this always returns a Some
        | Some x -> Some x
        | None -> force_shadow shadow_app
    in
    f_wrapped

let debug_wrap (s:string) (f:unit -> ML 'a) : ML 'a =
    if !Options.debug_embedding
    then Format.print1 "++++starting %s\n" s;
    let res = f () in
    if !Options.debug_embedding
    then Format.print1 "------ending %s\n" s;
    res

instance e_abstract_term : embedding abstract_term =
  embed_as e_any (fun x -> Abstract x) (fun x -> match x with Abstract x -> x) None
