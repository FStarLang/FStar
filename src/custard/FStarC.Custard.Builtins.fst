(*
   Copyright 2008-2025 Microsoft Research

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
module FStarC.Custard.Builtins

open FStarC
open FStarC.Effect
open FStarC.List
open FStarC.Const
open FStarC.Syntax.Syntax
open FStarC.Custard.Syntax

module Ident = FStarC.Ident
module HashTable = FStarC.HashTable
module S     = FStarC.Syntax.Syntax
module SS    = FStarC.Syntax.Subst
module U     = FStarC.Syntax.Util
module PC    = FStarC.Parser.Const
module Options = FStarC.Options
module String = FStarC.String
module BU     = FStarC.Util

(* -------------------------------------------------------------------- *)
(* The registry                                                         *)
(* -------------------------------------------------------------------- *)

let table : HashTable.t string rule = HashTable.create 100

let register_rule (l:Ident.lident) (r:rule) : ML unit =
  HashTable.add table (Ident.string_of_lid l) r

(* -------------------------------------------------------------------- *)
(* Machine integers                                                     *)
(* -------------------------------------------------------------------- *)

(* The names, and the mapping from name to operator, deliberately follow
   [FStarC.Extraction.Krml.mk_width] and [mk_op]: karamel is the backend that
   has to give these a C meaning, and a discrepancy would show up as a
   miscompilation rather than as an error. *)
(* Section 119.  Unlike every other width here, [FStar.UInt128] and
   [FStar.Int128] are ordinary F* modules with ordinary F* implementations --
   a record of two [UInt64.t]s and the long-hand arithmetic over it -- so
   doing nothing is already correct, and what the rule buys is the target's
   own instruction rather than the ability to compile at all.

   Hence the gate.  [unsigned __int128] is a GCC/Clang extension rather than
   C11: it does not exist under MSVC or on a 32-bit target.  And neither the
   OCaml backend nor karamel's Rust path has a 128-bit machine integer at
   all.  So off, the F* implementation is what gets compiled -- which is not
   a fallback anyone has to write, it is the behaviour those backends have
   today.  [--custard_int128 false] asks for it on the C path too. *)
(* Section 122.7.  The F# backend qualifies for the same reason the C backend
   does: .NET has had [System.Int128] and [System.UInt128] since 7, they are
   the target's own types rather than a library's, and every operation Custard
   emits on a machine integer exists on them.  The backends that do not
   qualify compile the F* implementation instead, which is not a fallback
   anyone has to write -- it is what they do today. *)
let int128_enabled () : ML bool =
  let b = Options.codegen_name () in
  (b = "C" || b = "Cherry" || b = "FSharp") && Options.custard_int128 ()

let machine_int_of_module (ns : list string) : ML (option (signedness & iwidth)) =
  match ns with
  | ["FStar"; m] ->
    (match m with
     | "UInt8"  -> Some (Unsigned, W8)
     | "UInt16" -> Some (Unsigned, W16)
     | "UInt32" -> Some (Unsigned, W32)
     | "UInt64" -> Some (Unsigned, W64)
     | "Int8"   -> Some (Signed, W8)
     | "Int16"  -> Some (Signed, W16)
     | "Int32"  -> Some (Signed, W32)
     | "Int64"  -> Some (Signed, W64)
     | "UInt128" -> if int128_enabled () then Some (Unsigned, W128) else None
     | "Int128"  -> if int128_enabled () then Some (Signed, W128) else None
     (* [FStar.SizeT.t] is *defined* as [UInt64.t], so without this rule
        Custard would see through it and emit a 64-bit integer even where the
        C backend must emit [size_t]. *)
     | "SizeT"  -> Some (Unsigned, WSizet)
     | _ -> None)
  | _ -> None

(* The same mapping, keyed on the lowercase spelling that [FStar.Int.Cast]'s
   conversion names use ([uint32_to_uint8]).  The 128-bit pair lives in
   [FStar.Int.Cast.Full], which is otherwise the same module. *)
let machine_int_of_name (s:string) : ML (option (signedness & iwidth)) =
  match s with
  | "uint8"  -> Some (Unsigned, W8)
  | "uint16" -> Some (Unsigned, W16)
  | "uint32" -> Some (Unsigned, W32)
  | "uint64" -> Some (Unsigned, W64)
  | "int8"   -> Some (Signed, W8)
  | "int16"  -> Some (Signed, W16)
  | "int32"  -> Some (Signed, W32)
  | "int64"  -> Some (Signed, W64)
  | "uint128" -> if int128_enabled () then Some (Unsigned, W128) else None
  | "int128"  -> if int128_enabled () then Some (Signed, W128) else None
  | _ -> None

(* [Some (op, arity)].  Note [add] and [add_mod] differ: the former is only
   defined when the result fits, so a backend may compile it to an operation
   that is undefined on overflow, whereas the latter must wrap. *)
let int_op (id:string) : option (op & int) =
  match id with
  | "add" | "add_underspec" -> Some (Add, 2)
  | "add_mod"               -> Some (AddW, 2)
  | "sub" | "sub_underspec" -> Some (Sub, 2)
  | "sub_mod"               -> Some (SubW, 2)
  | "mul" | "mul_underspec" -> Some (Mult, 2)
  | "mul_mod"               -> Some (MultW, 2)
  | "div"                   -> Some (Div, 2)
  | "rem"                   -> Some (Mod, 2)
  | "logor"                 -> Some (BOr, 2)
  | "logxor"                -> Some (BXor, 2)
  | "logand"                -> Some (BAnd, 2)
  | "lognot"                -> Some (BNot, 1)
  | "shift_right"           -> Some (BShiftR, 2)
  | "shift_left"            -> Some (BShiftL, 2)
  | "eq"                    -> Some (Eq, 2)
  | "ne"                    -> Some (Neq, 2)
  | "gt"                    -> Some (Gt, 2)
  | "gte"                   -> Some (Gte, 2)
  | "lt"                    -> Some (Lt, 2)
  | "lte"                   -> Some (Lte, 2)
  | _                       -> None

(* Uniq 0 is the unspecialized declaration, which is what a primitive type
   always is; the backends recognize [Prims.bool] by name. *)
let bool_name : name = { ns = ["Prims"]; id = "bool"; spec = None }

(* Section 136.  [Pulse.Lib.Closure.closure t], under [--codegen C]: a
   [custard_closure *] whatever [t] is, so the type has no arguments and the
   C backend recognizes it by name, as it does [Prims.bool]. *)
let closure_name : name = { ns = ["Pulse"; "Lib"; "Closure"]; id = "closure"; spec = None }
let closure_ty : cty = TApp (closure_name, [])

(* [true] is 1 and [false] is 0, which is what C's conversion from [_Bool]
   gives.  The backends recognize the conversion by its operand's type, so an
   operand at any other type (an abbreviation, [TAny]) is first coerced. *)
let bool_cast_rule (sw : signedness & iwidth) : rule =
  Rule_prim (1, fun _ args ->
    match args with
    | [a] ->
      let b = TApp (bool_name, []) in
      let a = if a.ty = b then a else mk (ECoerce (a, b)) b a.eff in
      mk (ECast (a, TInt sw)) (TInt sw) a.eff
    | _ -> failwith "Custard: boolean conversion applied to the wrong arity")

let int_lit (sw : signedness & iwidth) (v:int) : expr =
  mk (EConst (CInt (v, Dec, Some sw))) (TInt sw) E_Pure

(* Section 119.  The operations [FStar.UInt128] and [FStar.Int128] have that
   no narrower width does, built inline out of the vocabulary the width
   already has.

   They need rules and the narrower widths do not for one reason: at 8, 16,
   32 and 64 bits these are *derived* -- [eq_mask] is a [let] in the
   interface, written in terms of [logxor] and [shift_right], so it compiles
   like any other F* definition.  At 128 they are [val]s, and their
   implementations are about the record of two halves, which is precisely the
   representation this rule replaces.  So there is nothing left to compile
   and the operation has to be said here. *)
let i128_op (sw : signedness & iwidth) (o:op) (args:list expr) : ML expr =
  mk (EOp ({ po_op = o; po_ty = Some (PInt sw) }, args)) (TInt sw)
     (List.fold_left (fun a (e:expr) -> join_eff a e.eff) E_Pure args)

(* The shift count is a [UInt32.t], as it is at every width. *)
let i128_shift_count (n:int) : expr =
  mk (EConst (CInt (n, Dec, Some (Unsigned, W32)))) (TInt (Unsigned, W32)) E_Pure

(* [FStar.UInt64]'s [eq_mask] and [gte_mask], transcribed at 128 bits.  Both
   read their arguments several times, so both bind them first: a rule is
   handed expressions, not values, and an argument that allocates would
   otherwise allocate once per occurrence. *)
let i128_masks (sw : signedness & iwidth) (which:string) : ML rule =
  let ty = TInt sw in
  let bind (nm:string) (e:expr) (k:expr) : expr =
    mk (ELet (nm, ty, e, k)) k.ty (join_eff e.eff k.eff) in
  let v (nm:string) : expr = mk (EVar nm) ty E_Pure in
  let op (o:op) (args:list expr) : ML expr = i128_op sw o args in
  let x = v "custard_mask_x" in
  let y = v "custard_mask_y" in
  let one = int_lit sw 1 in
  let top = i128_shift_count 127 in
  let body =
    if which = "eq_mask"
    then
      (* d = x ^ y;  c = ((d | -d) >> 127) - 1 *)
      bind "custard_mask_d" (op BXor [x; y])
        (let d = v "custard_mask_d" in
         let minus_d = op AddW [op BNot [d]; one] in
         op SubW [op BShiftR [op BOr [d; minus_d]; top]; one])
    else
      (* q = (x ^ y) | ((x -%^ y) ^ y);  c = ((x ^ q) >> 127) - 1 *)
      let q = op BOr [op BXor [x; y]; op BXor [op SubW [x; y]; y]] in
      op SubW [op BShiftR [op BXor [x; q]; top]; one] in
  Rule_prim (2, fun _ args ->
    match args with
    | [a; b] -> bind "custard_mask_x" a (bind "custard_mask_y" b body)
    | _ -> failwith "Custard: mask applied to the wrong arity")

(* Section 125.2.  [rotate_left] and [rotate_right], at every width that has
   them.  Neither C nor karamel has a rotate operator -- [op] follows karamel's vocabulary,
   section 5 -- so the rule is the shift pair, and the interesting part is
   the distance.

   Writing it as [a << s | a >> (n - s)] is what the OCaml realization does
   and it is wrong in C: at [s = 0] the second shift is by [n], which is
   undefined.  [(n - s) & (n - 1)] is [0] there and [n - s] everywhere else,
   so the pair is right at every [s] the precondition [v s < n] allows, with
   no branch.  It relies on [n] being a power of two, which every machine
   width is.

   A rotate is about the bit pattern, so at a signed width the right shift
   has to be the logical one and [>>] is not: the rule rotates at the
   unsigned width of the same size and casts back.  The OCaml realization
   does not do this, and its signed rotates smear the sign bit; nothing in
   ulib calls them, which is presumably why nobody noticed.

   [WSizet] is excluded along with [W128], and for a better reason than that
   [FStar.SizeT] declares no rotate: [width_bits] answers 64 for it, which
   --custard_sizet_width 32 makes false, and a rotate is the one place where
   that would be a wrong answer rather than a conservative one.

   Both [a] and [s] are read twice, so both are bound first: a rule is handed
   expressions, not values (compare [i128_masks]). *)
let rotate_rule (sw : signedness & iwidth) (left:bool) : ML rule =
  let n = width_bits (snd sw) in
  let uw = (Unsigned, snd sw) in
  let cnt = (Unsigned, W32) in
  let cnt_ty = TInt cnt in
  let ua = mk (EVar "custard_rot_a") (TInt uw) E_Pure in
  let us = mk (EVar "custard_rot_s") cnt_ty E_Pure in
  let ucount (e:expr) : expr =
    mk (EOp ({ po_op = BAnd; po_ty = Some (PInt cnt) },
             [e; int_lit cnt (n - 1)])) cnt_ty E_Pure in
  let far =
    ucount (mk (EOp ({ po_op = SubW; po_ty = Some (PInt cnt) },
                     [int_lit cnt n; us])) cnt_ty E_Pure) in
  let shift (o:op) (d:expr) : expr =
    mk (EOp ({ po_op = o; po_ty = Some (PInt uw) }, [ua; d])) (TInt uw) E_Pure in
  let near_op, far_op = if left then BShiftL, BShiftR else BShiftR, BShiftL in
  let body =
    mk (EOp ({ po_op = BOr; po_ty = Some (PInt uw) },
             [shift near_op us; shift far_op far])) (TInt uw) E_Pure in
  let result =
    if Unsigned? (fst sw) then body
    else mk (ECast (body, TInt sw)) (TInt sw) body.eff in
  Rule_prim (2, fun _ args ->
    match args with
    | [a; s] ->
      let a = if Unsigned? (fst sw) then a
              else mk (ECast (a, TInt uw)) (TInt uw) a.eff in
      mk (ELet ("custard_rot_a", TInt uw, a,
           mk (ELet ("custard_rot_s", cnt_ty, s, result))
              result.ty (join_eff s.eff result.eff)))
         result.ty (join_eff a.eff (join_eff s.eff result.eff))
    | _ -> failwith "Custard: rotate applied to the wrong arity")

let machine_int_rule (sw : signedness & iwidth) (id:string) : ML (option rule) =
  match int_op id with
  | Some (o, arity) ->
    let po = { po_op = o; po_ty = Some (PInt sw) } in
    (* A comparison returns a bool, everything else stays at the width. *)
    let ret = match o with
              | Eq | Neq | Lt | Lte | Gt | Gte -> TApp (bool_name, [])
              | _ -> TInt sw in
    Some (Rule_prim (arity, fun _ args -> mk (EOp (po, args)) ret E_Pure))
  | None ->
    match id with
    | "t" -> Some (Rule_type (fun _ -> TInt sw))

    | "zero" -> Some (Rule_prim (0, fun _ _ -> int_lit sw 0))
    | "one"  -> Some (Rule_prim (0, fun _ _ -> int_lit sw 1))

    (* [3ul] elaborates to [FStar.UInt32.__uint_to_t 3]; recognising the
       literal here is what keeps a machine constant a constant. *)
    | "uint_to_t" | "int_to_t" | "__uint_to_t" | "__int_to_t" ->
      Some (Rule_prim (1, fun _ args ->
        match args with
        | [{ e = EConst (CInt (v, b, _)) }] ->
          mk (EConst (CInt (v, b, Some sw))) (TInt sw) E_Pure
        | [a] -> mk (ECast (a, TInt sw)) (TInt sw) a.eff
        | _ -> failwith "Custard: machine integer literal rule applied to the wrong arity"))

    (* Realized outside F*: the F* "definitions" of these are [admit ()]. *)
    | "v" | "to_string" | "to_string_hex" | "to_string_hex_pad" | "of_string" ->
      Some (Rule_extern { x_name = None; x_header = None })

    (* [FStar.SizeT]'s conversions.  They are ordinary width changes, and
       saying so keeps them out of the emitted program: the alternative is a
       call into a support library that C does not have. *)
    | "uint16_to_sizet" | "uint32_to_sizet" | "uint64_to_sizet"
    | "of_u32" | "of_u64" when snd sw = WSizet ->
      Some (Rule_prim (1, fun _ args ->
        match args with
        | [a] -> mk (ECast (a, TInt sw)) (TInt sw) a.eff
        | _ -> failwith "Custard: SizeT conversion applied to the wrong arity"))

    | "bool_to_sizet" when snd sw = WSizet -> Some (bool_cast_rule sw)

    | "sizet_to_uint32" | "sizet_to_uint64" when snd sw = WSizet ->
      let target = if id = "sizet_to_uint32" then (Unsigned, W32)
                                             else (Unsigned, W64) in
      Some (Rule_prim (1, fun _ args ->
        match args with
        | [a] -> mk (ECast (a, TInt target)) (TInt target) a.eff
        | _ -> failwith "Custard: SizeT conversion applied to the wrong arity"))

    (* Section 119.  [FStar.UInt128]'s own conversions to and from 64 bits.
       Like [FStar.SizeT]'s above they are width changes and nothing else, and
       saying so is what keeps them out of the emitted program. *)
    | "uint64_to_uint128" when snd sw = W128 ->
      Some (Rule_prim (1, fun _ args ->
        match args with
        | [a] -> mk (ECast (a, TInt sw)) (TInt sw) a.eff
        | _ -> failwith "Custard: 128-bit conversion applied to the wrong arity"))

    | "uint128_to_uint64" when snd sw = W128 ->
      let target = (Unsigned, W64) in
      Some (Rule_prim (1, fun _ args ->
        match args with
        | [a] -> mk (ECast (a, TInt target)) (TInt target) a.eff
        | _ -> failwith "Custard: 128-bit conversion applied to the wrong arity"))

    (* The widening multiplications: both operands are 64 bits (or, for
       [mul32], 64 and 32), and the product is the 128-bit one that cannot
       overflow.  Widening first is what makes that true in C as well --
       [(unsigned __int128)x * y] rather than a 64-bit multiply cast after
       the fact -- so the cast is part of the rule, not a coercion left for
       someone else to insert. *)
    | "mul_wide" | "mul32" when snd sw = W128 ->
      Some (Rule_prim (2, fun _ args ->
        match args with
        | [a; b] ->
          let wide (e:expr) : expr = mk (ECast (e, TInt sw)) (TInt sw) e.eff in
          i128_op sw Mult [wide a; wide b]
        | _ -> failwith "Custard: mul_wide applied to the wrong arity"))

    (* Section 125.3.  [shift_arithmetic_right], at every signed width.  In C a
       right shift of a signed value is the arithmetic one, so this is [>>]
       at a signed width -- the same operator [shift_right] gets, at a type
       that gives it the other meaning.  The same holds of the OCaml backend, whose
       [shift_right] at a signed width is [Stdint.IntN.shift_right] (the
       realization itself defines [shift_arithmetic_right] to be it), and of
       F#, whose [>>>] on a signed integer is arithmetic.

       This used to be restricted to 128 bits on the grounds that the F*
       definition compiled at the narrower ones.  It does not: the definition
       is in terms of bit vectors and [FStar.Int32.t]'s constructor, which is
       erased as a newtype while the type stays realized, so the OCaml does
       not type-check.  tests/machine_integers/TestShift is the case. *)
    | "shift_arithmetic_right" when Signed? (fst sw) ->
      Some (Rule_prim (2, fun _ args ->
        mk (EOp ({ po_op = BShiftR; po_ty = Some (PInt sw) }, args)) (TInt sw)
           (List.fold_left (fun a (e:expr) -> join_eff a e.eff) E_Pure args)))

    (* Likewise the rotates, which have no operator anywhere and expand to a
       shift pair.  The F* definition builds a bit-vector list, so falling
       back to it was never going to produce code anyone wanted even where it
       type-checked.  [FStar.UInt128] declares no rotate. *)
    | "rotate_left" | "rotate_right" when snd sw <> W128 && snd sw <> WSizet ->
      Some (rotate_rule sw (id = "rotate_left"))

    | "eq_mask" | "gte_mask" when snd sw = W128 ->
      Some (i128_masks sw id)

    | _ -> None

(* -------------------------------------------------------------------- *)
(* Floating point                                                       *)
(* -------------------------------------------------------------------- *)

(* Section 38.  [FStar.Float32] and [FStar.Float64] are the source spelling,
   and they look exactly like the machine-integer modules: an opaque [t], an
   arithmetic and comparison vocabulary, and two ways to make a value.  The
   names follow [FStarC.Extraction.Krml] for the same reason the integer ones
   do -- karamel is a backend that has to give these a C meaning, and a
   discrepancy would be a miscompilation rather than an error. *)
(* Section 63.  A library other than [FStar.Float32] opts in with
   [@@custard_float 32] on its abstract type, and its module joins this
   table.  Keyed on the dotted namespace, because what the attribute
   establishes is that *the module* speaks the float vocabulary: the
   attribute is on the type, but [add] and [of_literal] are the names that
   have to be recognized, and they carry no attribute of their own.

   A table rather than a parameter because {!builtin_rule} dispatches on a
   [lident] and has no environment to ask.  {!Extract} fills it in as it
   meets declarations -- see [note_float_module] there -- which is sound
   because the type of a module's [add] mentions its [t], so the type is
   always requested before the operation that returns it. *)
let float_modules : HashTable.t string fwidth = HashTable.create 10
let float_probed  : HashTable.t string bool   = HashTable.create 10

(* {!builtin_rule} dispatches on a [lident] and has no environment, so the
   attribute is read through a callback that {!FStarC.Custard.Extract.init}
   installs over the type-checker environment.  Answering per namespace
   rather than per name keeps this order-independent: it does not matter
   whether [add] or [t] is requested first, because the question asked is
   always "does this module declare a [@@custard_float] type". *)
let float_probe : ref (list string -> ML (option fwidth)) =
  mk_ref (fun _ -> None)

(* {!builtin_rule}'s answers for names not in {!table}, which follow from the
   name's shape, the command line, and the two settings below.  Asked for
   every name extraction meets, often many times over. *)
let shape_rules : HashTable.t string (option rule) = HashTable.create 1000

let set_float_probe (f : list string -> ML (option fwidth)) : ML unit =
  HashTable.clear shape_rules;
  float_probe := f

let float_of_module (ns : list string) : ML (option fwidth) =
  match ns with
  | ["FStar"; "Float32"] -> Some Float32
  | ["FStar"; "Float64"] -> Some Float64
  | _ ->
    let key = String.concat "." ns in
    match HashTable.try_find float_modules key with
    | Some fw -> Some fw
    | None ->
      (* The negative answer is cached too: this runs for every name in
         every module Custard meets, and a miss would otherwise be a
         environment lookup each time. *)
      if Some? (HashTable.try_find float_probed key) then None
      else begin
        HashTable.add float_probed key true;
        match (!float_probe) ns with
        | Some fw -> HashTable.add float_modules key fw; Some fw
        | None -> None
      end

let float_op (id:string) : option (op & int) =
  match id with
  | "add" -> Some (Add, 2)
  | "sub" -> Some (Sub, 2)
  | "mul" -> Some (Mult, 2)
  | "div" -> Some (Div, 2)
  | "lt"  -> Some (Lt, 2)
  | "lte" -> Some (Lte, 2)
  (* IEEE equality is [==], which is what [Eq] means at a width.  [bit_eq] is
     deliberately absent: it distinguishes the two zeros and makes a NaN equal
     to itself, which no comparison operator does, so it stays a call into the
     support library -- the same choice karamel's [mk_op] makes. *)
  | "ieee_eq" -> Some (Eq, 2)
  | _ -> None

(* A float literal is parsed to the exact rational it denotes and printed back
   out, never rounded here: rounding it here and letting the target compiler
   round the result again is how a digit goes missing.  [float_lit_of_string]
   is section 39.2's grammar, the same conservative one
   [FStarC.Extraction.Krml.valid_float_literal] uses, and anything else is
   error 380 rather than a token pasted into C. *)
let float_rule (fw:fwidth) (id:string) : ML (option rule) =
  match float_op id with
  | Some (o, arity) ->
    let po = { po_op = o; po_ty = Some (PFloat fw) } in
    let ret = match o with
              | Eq | Neq | Lt | Lte | Gt | Gte -> TApp (bool_name, [])
              | _ -> TFloat fw in
    Some (Rule_prim (arity, fun _ args -> mk (EOp (po, args)) ret E_Pure))
  | None ->
    match id with
    | "t" -> Some (Rule_type (fun _ -> TFloat fw))

    (* [of_int : Int64.t -> t] is a conversion and not a coercion: it rounds
       above 2^53 at [Float64] and above 2^24 at [Float32].  [ECast] is the
       node for exactly that. *)
    | "of_int" ->
      Some (Rule_prim (1, fun _ args ->
        match args with
        | [a] -> mk (ECast (a, TFloat fw)) (TFloat fw) a.eff
        | _ -> failwith "Custard: FStar.Float.of_int applied to the wrong arity"))

    | "of_literal" ->
      Some (Rule_prim (1, fun _ args ->
        match args with
        | [{ e = EConst (CString v) }] ->
          (match float_lit_of_string v with
           | Some f -> mk (EConst (CFloat (f, fw))) (TFloat fw) E_Pure
           | None ->
             FStarC.Errors.raise_error0 FStarC.Errors.Codes.Error_CustardBadFloatLiteral [
               FStarC.Errors.Msg.text
                 ("Custard: " ^ v ^ " is not a floating-point literal.");
               FStarC.Errors.Msg.text
                 "of_literal's argument becomes a constant in the generated code, so it                  is accepted only as an optional sign, a mantissa with at least                  one digit, and an optional decimal exponent (section 39.2)." ])
        | [_] ->
          FStarC.Errors.raise_error0 FStarC.Errors.Codes.Error_CustardBadFloatLiteral [
            FStarC.Errors.Msg.text
              "Custard: FStar.Float.of_literal was applied to something that is                not a string literal.";
            FStarC.Errors.Msg.text
              "Its argument has to be concrete: it becomes a constant in the                generated code, and there is nothing else it could become." ]
        | _ -> failwith "Custard: FStar.Float.of_literal applied to the wrong arity"))

    (* Section 64.1.  [zero] and [one] are part of the vocabulary, even though
       [FStar.Float32] does not declare them: it *derives* them, as
       [let zero = of_int 0L], so there is no [val] and nothing falls through.
       A library that declares them abstract instead -- which is the natural
       thing to do when the axioms are what you care about -- got an extern
       and a link error, with no diagnostic, because an unrecognized name in a
       float module is deliberately an extern (section 63.2).

       Recognizing them is better than warning about them.  Custard knows what
       zero and one are in an IEEE format, the constants agree with what ulib
       derives, and every float library has the two names.  A library that
       really does want them realized in C can still say so: a rule from a
       definition's own attributes beats the builtin table, so
       [@@custard_extern "MY_ZERO"] wins over this.

       Section 118.  Which means this rule never fires for the two modules
       the paragraph above names: their [zero] inlines away to [of_int 0L]
       long before a name is looked up here, and what survived was a cast.
       The fold in [Simplify] is what gives *them* their spelling, and the
       two paths now agree on it.  This one stays for the library that
       declares the names, which is the case it was written for. *)
    | "zero" | "one" ->
      let s = if id = "zero" then "0" else "1" in
      (match float_lit_of_string s with
       | Some f ->
         Some (Rule_prim (0, fun _ _ -> mk (EConst (CFloat (f, fw))) (TFloat fw) E_Pure))
       | None -> None)

    (* Realized outside F*, as the machine integers' are. *)
    | "bit_eq" | "to_string" | "of_string" ->
      Some (Rule_extern { x_name = None; x_header = None })

    | _ -> None

(* -------------------------------------------------------------------- *)
(* FStar.Int.Cast                                                       *)
(* -------------------------------------------------------------------- *)

(* A width conversion is a coercion: [uint32_to_uint8] is specified as
   [v x % pow2 8] and [int32_to_int8] as [v x @% pow2 8], which is exactly
   what a C cast does.  Compiling the F* definitions instead would be correct
   but drags in [Prims.pow2] -- a recursive function over unbounded integers --
   and karamel has no rule for [FStar.Int.Cast] either: krmllib ships a header
   full of [extern] declarations and no implementation, precisely because the
   real pipeline reduces these to casts before they reach C.

   The masking that a narrowing conversion needs is therefore the backend's
   job.  C gets it for free; the OCaml backend, where every width is a
   different type, reduces the operand modulo the target width
   inline (see [PrintOCaml]). *)
let int_cast_rule (id:string) : ML (option rule) =
  match String.split ['_'] id with
  | [src; "to"; dst] ->
    (match machine_int_of_name src, machine_int_of_name dst with
     | _, Some sw when src = "bool" -> Some (bool_cast_rule sw)
     | Some _, Some sw ->
       Some (Rule_prim (1, fun _ args ->
         match args with
         | [a] -> mk (ECast (a, TInt sw)) (TInt sw) a.eff
         | _ -> failwith "Custard: integer conversion applied to the wrong arity"))
     | _ -> None)
  | _ -> None

(* -------------------------------------------------------------------- *)
(* Prims                                                                *)
(* -------------------------------------------------------------------- *)

(* The boolean connectives.  Without these they would be emitted as calls to
   [Prims_op_Amp_Amp], which has no realization in C.  The comparison and
   arithmetic operators of [Prims] are deliberately *not* here: they act on
   unbounded integers, which no C backend can represent, so leaving them as
   ordinary calls keeps the failure at link time and legible. *)
(* [FStar.Pervasives.false_elim] is [Prims.magic] and [Prims.admit] in a third
   spelling: it typechecks only because the caller has [False] in scope, there
   is no value of the result type to produce, and its own definition is
   [let rec false_elim #_ _ = false_elim ()] -- a non-terminating loop standing
   in for a value that cannot exist.

   Extracting that definition literally is what #4494 is about at the other
   end of the pipeline.  Custard is not vulnerable the way the legacy backend
   is -- an unfolding that does not terminate hits --custard_norm_budget and
   becomes error 365 -- but it did emit the loop, which is worse than useless
   in two different ways.  On OCaml the residue is an infinite loop where a
   [failwith] belongs, so a program that reaches provably-unreachable code
   hangs instead of saying so.  On C it is not emitted at all: the result type
   is a type variable, so it is a hard 368, and with type monomorphization on
   it becomes a 368 about [Prims.int] instead -- an unrepresentable *return*
   type for a function that never returns.

   [TAny] stands where a value of any type is wanted, so the C backend stops
   caring what the result type was.  Unlike [magic] and [admit] below, the
   [squash False] argument is a proof, so this is an [EUnreachable] and the
   branch that leads to it may be pruned. *)
let pervasives_rule (id:string) : ML (option rule) =
  match id with
  | "false_elim" ->
    Some (Rule_prim (1, fun _ _ ->
            mk (EUnreachable "FStar.Pervasives.false_elim") TAny E_Impure))
  | _ -> None

let prims_rule (id:string) : ML (option rule) =
  let bool_op (o:op) (arity:int) : ML (option rule) =
    let po = { po_op = o; po_ty = None } in
    Some (Rule_prim (arity, fun _ args ->
            mk (EOp (po, args)) (TApp (bool_name, [])) E_Pure)) in
  match id with
  | "op_Amp_Amp" -> bool_op And 2
  | "op_Bar_Bar" -> bool_op Or 2
  | "not"        -> bool_op Not 1
  (* Decidable equality is an operator, not a call: leaving it as an external
     gives C a [void *] signature that no eqtype fits.  The type argument is
     deliberately ignored, exactly as [FStarC.Extraction.Krml.mk_bool_op] does
     -- the operands' own types say what is being compared. *)
  | "op_Equals"       -> bool_op Eq 2
  | "op_Less_Greater" -> bool_op Neq 2
  (* [Prims.exn] is the one extensible variant: it has no constructors of its
     own, so there is no layout to derive and nothing to instantiate.  Only
     OCaml has a representation for it (section 8.5). *)
  | "exn" -> Some (Rule_type (fun _ -> TExn))
  (* [magic] and [admit] are placeholders: they typecheck without anyone
     having proved anything (FStarLang/FStar#4661).  There is no value of the
     result type to produce, so they abort at run time -- but as an [EAbort],
     not an [EUnreachable]: control may well get here, and pruning the branch
     that leads to it would silently turn [if b then 1ul else admit ()] into
     [1ul].  An [admit] in a *proof* never gets this far; it is erased with
     the proof.  [TAny] is what lets it stand where a value of any type is
     wanted. *)
  | "magic" | "admit" ->
    Some (Rule_prim (1, fun _ _ -> mk (EAbort ("Prims." ^ id)) TAny E_Impure))
  | _ -> None

(* -------------------------------------------------------------------- *)
(* Pulse                                                                *)
(* -------------------------------------------------------------------- *)

(* Section 8.4.  Pulse's references, boxes, vectors, arrays and array pointers
   are all one thing at runtime -- a pointer into a mutable run of values --
   and its [while] is a statement.  Compiling their F* definitions is not an
   option: they are specified against Pulse's separation-logic model, which
   has no runtime meaning at all.

   These rules mirror the translation table of the former ML-to-karamel
   pipeline (Pulse's [ExtractPulse.pulse_translate_expr]), so that Pulse
   programs keep their meaning.  The argument counts differ, though: the ML
   pipeline saw the source arity, whereas by the time a rule runs here the
   erased arguments (the permissions, the ghost sequences, the [small_type]
   dictionaries) are already gone.  *)

let size_lit (n:int) : expr =
  mk (EConst (CInt (n, Dec, Some (Unsigned, WSizet)))) (TInt (Unsigned, WSizet))
     E_Pure

let elt_of (tys : list cty) : cty =
  match tys with
  | t :: _ -> t
  | [] -> TAny

(* [buf_prim n mk_ty o mk_args e]: a rule taking [n] value arguments, of result
   type [mk_ty], building [EOp (o, mk_args ...)] with effect [e]. *)
let buf_prim (n:int) (o:op) (ef:eff)
             (ret : list cty -> list expr -> ML cty)
             (mk_args : list expr -> ML (list expr)) : rule =
  Rule_prim (n, fun tys args ->
    mk (EOp ({ po_op = o; po_ty = None }, mk_args args)) (ret tys args) ef)

let unit_rule (n:int) : rule =
  Rule_prim (n, fun _ _ -> unit_expr)

(* [Reference.free] is a no-op: the allocation it matches was a [BufCreate
   LStack], which the C backend scopes to the enclosing block. *)
let identity_rule (n:int) : rule =
  Rule_prim (n, fun _ args ->
    match args with
    | a :: _ -> a
    | [] -> unit_expr)

(* Section 71.  The element list of a [Pulse.Lib.GlobalArray.mk_static_array],
   read back off the extracted argument.

   A [list] literal extracts to a [Prims.Cons] spine, so the shape is already
   there by the time a rule runs; nothing has to be normalized here that the
   norm budget (section 8.3) has not already done.  Anything else -- a list
   that is a function of a run-time value, or one the normalizer could not
   finish -- returns [None], and the caller reports it rather than falling
   back to building the table at startup. *)
(* What the argument turned out to be, for the error message.  A rule has no
   access to the request chain {!FStarC.Custard.Extract.custard_error} prints,
   so the shape is the only thing here that can name the culprit -- and it is
   usually enough, because the shape that gets here is an application of the
   function that failed to reduce. *)
let describe_shape (x:expr) : ML string =
  match x.e with
  | EQual (n, _) -> "a reference to " ^ string_of_name n
  | EApp ({ e = EQual (n, _) }, _) -> "an application of " ^ string_of_name n
  | EApp _ -> "a function application"
  | EVar v -> "the local variable " ^ v
  | EMatch _ -> "a match"
  | EIf _ -> "a conditional"
  | ECtor (n, _) -> "a " ^ string_of_name n ^ " application"
  | _ -> "not a literal list"

let rec list_literal (x:expr) : ML (option (list expr)) =
  match x.e with
  (* A representation coercion computes nothing, so it may sit between the
     spine and the literal without changing what the literal is. *)
  | ECoerce (e1, _) -> list_literal e1
  | ECtor (n, []) when n.id = "Nil" -> Some []
  | ECtor (n, [hd; tl]) when n.id = "Cons" ->
    (match list_literal tl with
     | Some rest -> Some (hd :: rest)
     | None -> None)
  | _ -> None

(* Section 120.  The text of a [Pulse.Lib.Comment] comment.  [which] names the
   function and [role] the parameter, so that a program with several of them
   gets an error saying which one it is about.

   Two things are refused.  A non-literal, because the string becomes a
   comment in the generated code and a comment has no way to be computed; and
   a literal containing [*/], because that would close the comment early and
   leave its tail to be compiled as code. *)
let comment_text (which:string) (role:string) (x:expr) : ML string =
  let what = "Pulse.Lib.Comment." ^ which ^
             (if role = "" then "" else "'s " ^ role ^ " argument") in
  match x.e with
  | EConst (CString s) ->
    if BU.contains s "*/"
    then
      FStarC.Errors.raise_error0 FStarC.Errors.Codes.Error_CustardBadComment [
        FStarC.Errors.Msg.text
          ("Custard: the text given to " ^ what ^ " contains */, which would \
            end the comment it is emitted into.");
        FStarC.Errors.Msg.text
          ("The text is: " ^ s)]
    else s
  | _ ->
    FStarC.Errors.raise_error0 FStarC.Errors.Codes.Error_CustardBadComment [
      FStarC.Errors.Msg.text
        ("Custard: " ^ what ^ " has to be a string literal, and after \
          reduction this one is " ^ describe_shape x ^ ".");
      FStarC.Errors.Msg.text
        "It becomes a comment in the generated code, so there is nowhere to \
         evaluate it."]

let pulse_rule (ns : list string) (id : string) : ML (option rule) =
  let buf tys (_ : list expr) : ML cty = TBuf (elt_of tys) in
  let rf tys (_ : list expr) : ML cty = TRef (RManual, elt_of tys) in
  let unit_ty (_ : list cty) (_ : list expr) : ML cty = TUnit in
  let bool_ty (_ : list cty) (_ : list expr) : ML cty = TApp (bool_name, []) in
  (* The element type of a buffer we are given rather than creating: the
     first argument's own type already says it. *)
  let elt_of_arg (_ : list cty) (args : list expr) : ML cty =
    match args with
    | { ty = TBuf t } :: _ -> t
    | { ty = TRef (_, t) } :: _ -> t
    | _ -> TAny in
  (* [to_array_mask] and [array_at] view a reference as a one-element run.
     The two are the same pointer in C, but not the same OCaml value, so the
     node has to say which one it is. *)
  let as_buf (_ : list cty) (args : list expr) : ML cty =
    match args with
    | { ty = TRef (_, t) } :: _ -> TBuf t
    | a :: _ -> a.ty
    | _ -> TAny in
  let self (_ : list cty) (args : list expr) : ML cty =
    match args with
    | a :: _ -> a.ty
    | _ -> TAny in
  let c_only = Options.codegen () = Some Options.C in
  (* A pointer into an array: a raw pointer on the backends that have those.
     On OCaml and F# there is no rule for [Pulse.Lib.ArrayPtr], so its
     implementation, an array and an offset, is compiled like any module. *)
  let raw_pointers =
    match Options.codegen () with
    | Some Options.OCaml | Some Options.FSharp -> false
    | _ -> true in
  match ns, id with
  | ["Pulse"; "Lib"; "ArrayPtr"], _ when not raw_pointers -> None
  (* Types.  Every one of them is a pointer. *)
  | ["Pulse"; "Lib"; "Vec"], "vec"
  | ["Pulse"; "Lib"; "Array"; "Core"], "array"
  | ["Pulse"; "Lib"; "ArrayPtr"], "ptr" ->
    Some (Rule_type (fun tys -> TBuf (elt_of tys)))

  (* A reference points at one value, not at a run.  C makes no distinction,
     but OCaml does: this is what gets [t ref] rather than a one-element
     array (section 8.4). *)
  | ["Pulse"; "Lib"; "Reference"], "ref"
  | ["Pulse"; "Lib"; "Box"], "box" ->
    Some (Rule_type (fun tys -> TRef (RManual, elt_of tys)))

  (* A reference is a one-element stack allocation. *)
  | ["Pulse"; "Lib"; "Reference"], "alloc" ->
    Some (buf_prim 1 (BufCreate LStack) E_Impure rf
            (fun args -> args @ [size_lit 1]))
  | ["Pulse"; "Lib"; "Reference"], "alloc_uninit" ->
    Some (Rule_prim (1, fun tys _ ->
      let t = elt_of tys in
      mk (EOp ({ po_op = BufCreate LStack; po_ty = None },
               [mk EAny t E_Pure; size_lit 1]))
         (TRef (RManual, t)) E_Impure))
  | ["Pulse"; "Lib"; "Reference"], "free" -> Some (unit_rule 1)
  | ["Pulse"; "Lib"; "Reference"], "read"
  | ["Pulse"; "Lib"; "Reference"], "op_Bang" ->
    Some (buf_prim 1 BufRead E_Impure elt_of_arg
            (fun args -> args @ [size_lit 0]))
  | ["Pulse"; "Lib"; "Reference"], "write"
  | ["Pulse"; "Lib"; "Reference"], "op_Colon_Equals" ->
    Some (buf_prim 2 BufWrite E_Impure unit_ty
            (fun args -> match args with
                         | [r; v] -> [r; size_lit 0; v]
                         | args -> args))
  | ["Pulse"; "Lib"; "Reference"], "to_array_mask" ->
    Some (buf_prim 1 BufSub E_Pure as_buf (fun args -> args @ [size_lit 0]))
  | ["Pulse"; "Lib"; "Reference"], "array_at"
  | ["Pulse"; "Lib"; "Reference"], "array_at_uninit" ->
    Some (buf_prim 2 BufSub E_Pure as_buf (fun args -> args))

  (* A box is a one-element heap allocation. *)
  | ["Pulse"; "Lib"; "Box"], "alloc" ->
    Some (buf_prim 1 (BufCreate LHeap) E_Impure rf
            (fun args -> args @ [size_lit 1]))
  | ["Pulse"; "Lib"; "Box"], "free" ->
    Some (buf_prim 1 BufFree E_Impure unit_ty (fun args -> args))
  | ["Pulse"; "Lib"; "Box"], "op_Bang" ->
    Some (buf_prim 1 BufRead E_Impure elt_of_arg
            (fun args -> args @ [size_lit 0]))
  | ["Pulse"; "Lib"; "Box"], "op_Colon_Equals" ->
    Some (buf_prim 2 BufWrite E_Impure unit_ty
            (fun args -> match args with
                         | [r; v] -> [r; size_lit 0; v]
                         | args -> args))
  | ["Pulse"; "Lib"; "Box"], "box_to_ref" -> Some (identity_rule 1)

  (* Section 136.  A closure is a primitive of the C backend only: every
     other backend has closures of its own and extracts the library's model,
     in which a closure is its function. *)
  | ["Pulse"; "Lib"; "Closure"], "closure" when c_only ->
    Some (Rule_type (fun _ -> closure_ty))
  | ["Pulse"; "Lib"; "Closure"], "alloc" when c_only ->
    Some (Rule_prim (1, fun _ args ->
      mk (EOp ({ po_op = ClosureNew; po_ty = None }, args)) closure_ty E_Impure))
  (* Pure: the code pointer of a live closure never changes, and the call
     this is the head of has the effect of the boxed function. *)
  | ["Pulse"; "Lib"; "Closure"], "call" when c_only ->
    Some (Rule_prim (1, fun tys args ->
      mk (EOp ({ po_op = ClosureCall; po_ty = None }, args)) (elt_of tys) E_Pure))
  | ["Pulse"; "Lib"; "Closure"], "free" when c_only ->
    Some (buf_prim 1 BufFree E_Impure unit_ty (fun args -> args))

  (* A vector is a heap-allocated run. *)
  | ["Pulse"; "Lib"; "Vec"], "alloc" ->
    Some (buf_prim 2 (BufCreate LHeap) E_Impure buf (fun args -> args))
  | ["Pulse"; "Lib"; "Vec"], "alloc_uninit" ->
    Some (Rule_prim (1, fun tys args ->
      let t = elt_of tys in
      let n = match args with a :: _ -> a | [] -> size_lit 0 in
      mk (EOp ({ po_op = BufCreate LHeap; po_ty = None }, [mk EAny t E_Pure; n]))
         (TBuf t) E_Impure))
  | ["Pulse"; "Lib"; "Vec"], "free" ->
    Some (buf_prim 1 BufFree E_Impure unit_ty (fun args -> args))
  | ["Pulse"; "Lib"; "Vec"], "op_Dot_Lparen_Rparen" ->
    Some (buf_prim 2 BufRead E_Impure elt_of_arg (fun args -> args))
  | ["Pulse"; "Lib"; "Vec"], "op_Dot_Lparen_Rparen_Less_Minus" ->
    Some (buf_prim 3 BufWrite E_Impure unit_ty (fun args -> args))
  | ["Pulse"; "Lib"; "Vec"], "vec_to_array" -> Some (identity_rule 1)

  (* An array is a stack-allocated run. *)
  | ["Pulse"; "Lib"; "Array"; "PtsTo"], "alloc" ->
    Some (buf_prim 2 (BufCreate LStack) E_Impure buf (fun args -> args))
  | ["Pulse"; "Lib"; "Array"; "Core"], "mask_alloc"
  | ["Pulse"; "Lib"; "Array"; "Core"], "mask_alloc_with_vis" ->
    Some (Rule_prim (1, fun tys args ->
      let t = elt_of tys in
      let n = match args with a :: _ -> a | [] -> size_lit 0 in
      mk (EOp ({ po_op = BufCreate LStack; po_ty = None }, [mk EAny t E_Pure; n]))
         (TBuf t) E_Impure))
  | ["Pulse"; "Lib"; "Array"; "Core"], "mask_free" -> Some (unit_rule 1)
  | ["Pulse"; "Lib"; "Array"; "Core"], "mask_read" ->
    Some (buf_prim 2 BufRead E_Impure elt_of_arg (fun args -> args))
  | ["Pulse"; "Lib"; "Array"; "Core"], "mask_write" ->
    Some (buf_prim 3 BufWrite E_Impure unit_ty (fun args -> args))
  | ["Pulse"; "Lib"; "Array"; "Core"], "sub" ->
    Some (buf_prim 2 BufSub E_Pure self (fun args -> args))

  (* An array pointer is a raw pointer. *)
  | ["Pulse"; "Lib"; "ArrayPtr"], "op_Dot_Lparen_Rparen" ->
    Some (buf_prim 2 BufRead E_Impure elt_of_arg (fun args -> args))
  | ["Pulse"; "Lib"; "ArrayPtr"], "op_Dot_Lparen_Rparen_Less_Minus" ->
    Some (buf_prim 3 BufWrite E_Impure unit_ty (fun args -> args))
  | ["Pulse"; "Lib"; "ArrayPtr"], "from_array_range"
  | ["Pulse"; "Lib"; "ArrayPtr"], "split" ->
    Some (buf_prim 2 BufSub E_Pure self (fun args -> args))
  | ["Pulse"; "Lib"; "ArrayPtr"], "as_ref"
  | ["Pulse"; "Lib"; "ArrayPtr"], "from_ref"
  | ["Pulse"; "Lib"; "ArrayPtr"], "from_array" ->
    Some (identity_rule 1)
  | ["Pulse"; "Lib"; "ArrayPtr"], "memcpy" ->
    Some (buf_prim 3 BufBlit E_Impure unit_ty (fun args -> args))

  (* Section 71.  A read-only run whose contents are known at compile time:
     in C an object with static storage duration and a braced initializer,
     which costs no startup code and which the linker can put in [.rodata].

     The type is the same [TBuf] every other Pulse pointer is.  What is
     different is *where the value may appear*: a braced initializer is not
     an expression in C, so the C backend takes a [BufLit] in a global's body
     and refuses it anywhere else. *)
  | ["Pulse"; "Lib"; "GlobalArray"], "static_array" ->
    Some (Rule_type (fun tys -> TBuf (elt_of tys)))
  | ["Pulse"; "Lib"; "GlobalArray"], "mk_static_array" ->
    Some (Rule_prim (1, fun tys args ->
      let t = elt_of tys in
      match args with
      | [l] ->
        (match list_literal l with
         | Some elems ->
           mk (EOp ({ po_op = BufLit; po_ty = None }, elems)) (TBuf t) E_Pure
         | None ->
           FStarC.Errors.raise_error0
             FStarC.Errors.Codes.Error_CustardBadStaticArray [
             FStarC.Errors.Msg.text
               ("Custard: the elements of a Pulse.Lib.GlobalArray.static_array \
                 have to be known at compile time, and these are not: after \
                 reduction the argument is " ^ describe_shape l ^ ".");
             FStarC.Errors.Msg.text
               "The whole point of the type is that the run is baked into the \
                program image, so there is nowhere to evaluate this: the \
                argument of mk_static_array has to reduce to a literal list.";
             FStarC.Errors.Msg.text
               "If the contents really are computed, allocate a Pulse.Lib.Vec \
                or a Pulse.Lib.Array and fill it instead.  If they are \
                constant but Custard could not see it, the norm budget may \
                have run out: try raising --custard_norm_budget."])
      | _ ->
        failwith "Custard: mk_static_array applied to the wrong number of \
                  arguments"))
  (* The far end of the same thing: the object is [const], and this is where
     a pointer to it becomes an ordinary Pulse array.  It computes nothing --
     in C it is a cast and in the other two backends it is the identity --
     but it cannot be an [ECast], because [Layout] drops a cast whose source
     and target types agree and these two agree in everything the IR
     models. *)
  | ["Pulse"; "Lib"; "GlobalArray"], "array_of_static_array" ->
    Some (buf_prim 1 BufUnconst E_Pure self (fun args -> args))

  (* Null pointers, shared by all of them. *)
  | ["Pulse"; "Lib"; "Reference"], "null"
  | ["Pulse"; "Lib"; "Box"], "null" ->
    Some (Rule_prim (0, fun tys _ ->
      mk (EOp ({ po_op = BufNull; po_ty = None }, [])) (TRef (RManual, elt_of tys)) E_Pure))
  | ["Pulse"; "Lib"; "Array"; "Core"], "null"
  | ["Pulse"; "Lib"; "ArrayPtr"], "null" ->
    Some (Rule_prim (0, fun tys _ ->
      mk (EOp ({ po_op = BufNull; po_ty = None }, [])) (TBuf (elt_of tys)) E_Pure))
  | ["Pulse"; "Lib"; "Reference"], "is_null"
  | ["Pulse"; "Lib"; "Box"], "is_null"
  | ["Pulse"; "Lib"; "Array"; "Core"], "is_null"
  | ["Pulse"; "Lib"; "ArrayPtr"], "is_null" ->
    Some (buf_prim 1 BufIsNull E_Pure bool_ty (fun args -> args))

  (* [while_] is emitted by Pulse's own elaboration with both halves already
     thunked; a [while] statement is exactly the two thunk bodies. *)
  | ["Pulse"; "Lib"; "Dv"], "while_" ->
    Some (Rule_prim (2, fun _ args ->
      match args with
      | [{ e = EFun (_, cond) }; { e = EFun (_, body) }] ->
        mk (EWhile (cond, body)) TUnit E_Impure
      | _ ->
        (* Pulse's elaboration always thunks both halves, so this cannot
           happen; failing loudly beats emitting a loop that does not loop. *)
        failwith "Custard: Pulse.Lib.Dv.while_ applied to something other than two thunks"))

  (* Pulse proved this branch dead; its argument is the proof. *)
  | ["Pulse"; "Lib"; "Dv"], "unreachable" ->
    Some (Rule_prim (1, fun _ _ ->
      mk (EUnreachable "Pulse.Lib.Dv.unreachable") TAny E_Impure))

  (* [mk_gvar]/[read_gvar] are the two halves of a global initializer.  A
     [gvar p] *is* the value it guards -- the slprop is ghost -- so the type is
     its own first type argument, making the variable a plain global; [mk_gvar
     init] is the initializer run, and [read_gvar x] is [x].  These mirror the
     three rules Pulse's former karamel extension registered. *)
  | ["Pulse"; "Lib"; "GlobalVar"], "gvar" ->
    Some (Rule_type (fun tys -> elt_of tys))
  | ["Pulse"; "Lib"; "GlobalVar"], "mk_gvar" ->
    Some (Rule_prim (1, fun tys args ->
      match args with
      | init :: _ ->
        let ret = match init.ty with
                  | TArrow (_, _, r) -> r
                  | _ -> elt_of tys in
        mk (EApp (init, [unit_expr])) ret E_Impure
      | [] -> unit_expr))
  | ["Pulse"; "Lib"; "GlobalVar"], "read_gvar" -> Some (identity_rule 1)

  (* Section 120.  [Pulse.Lib.Comment], the Pulse counterpart of
     [LowStar.Comment].  Both take their text as a [string] parameter that the
     author is required to supply as a literal, and both mean nothing at run
     time: what they are for is the comment in the generated C.

     The [*/] check is in {!comment_text} rather than in a backend because
     this is the last point at which the string is still known to be the
     literal the author wrote.  A comment carrying one would end early and the
     rest of it would be compiled as code. *)
  | ["Pulse"; "Lib"; "Comment"], "comment_gen" ->
    Some (Rule_prim (3, fun _ args ->
      match args with
      | [before; body; after] ->
        let b = comment_text "comment_gen" "before" before in
        let a = comment_text "comment_gen" "after" after in
        (* The operand's own effect, not [E_Impure]: a comment computes
           nothing, and claiming otherwise would pin a pure value in place
           and cost it a variable of its own.  What keeps the node from
           being deleted along with the value is {!is_droppable}, which
           refuses to drop a comment whatever its effect. *)
        mk (EOp ({ po_op = Commented (b, a); po_ty = None }, [body]))
           body.ty body.eff
      | _ ->
        failwith "Custard: Pulse.Lib.Comment.comment_gen applied to other \
                  than three arguments"))

  | ["Pulse"; "Lib"; "Comment"], "comment" ->
    Some (Rule_prim (1, fun _ args ->
      match args with
      | [s] ->
        let t = comment_text "comment" "" s in
        mk (EOp ({ po_op = Commented (t, ""); po_ty = None }, [unit_expr]))
           TUnit E_Impure
      | _ ->
        failwith "Custard: Pulse.Lib.Comment.comment applied to other than \
                  one argument"))

  | _ -> None

(* -------------------------------------------------------------------- *)
(* Garbage-collected references                                         *)
(* -------------------------------------------------------------------- *)

(* [FStar.All] is the ulib reference API and [FStarC.Effect] the compiler's
   own; they are the same API under two names, and neither has a [free],
   because both are realized by OCaml's [ref].  So a reference here is a
   [TRef (RGc, t)] holding a *heap* cell: the OCaml backend prints [TRef] as
   [t ref] and [BufCreate] into one as [ref x], which is exactly right.  The
   C and karamel backends have no collector, so they reject an [RGc]
   reference rather than emit a [malloc] that nothing frees; Cherry counts
   it (cherry.md, "References").

   [read]/[write] index at 0 for the same reason [Pulse.Lib.Reference] does:
   the IR has one memory-access node, and a reference is the one-element case
   of it. *)
(* Section 8.5.  [raise] is a control-flow node rather than a call, because a
   backend has to know that nothing after it runs.  [try_with] arrives as two
   functions -- F* has no [try] syntax, so the source always spells it
   [try_with (fun () -> e) (fun e -> h)] -- and becomes an [ETry] whose
   branches are the handler's own, so that an exception the handler does not
   match propagates instead of failing its match. *)
let exn_var : string = "_cexn"

let exn_rule (id:string) : ML (option rule) =
  (* Pulse's [while_] does the same: a thunk that is syntactically a lambda is
     the body it wraps, and calling it would only make the backend undo that.
     The binder cannot simply be dropped: [fun () -> e] elaborates to a lambda
     whose body matches its binder against [()], so the body may well mention
     it.  Binding it to [()] is what a call would have done, and the
     simplifier deletes the binding when it turns out to be unused. *)
  let force (f:expr) : ML expr =
    match f.e with
    | EFun ([b], body) -> mk (ELet (b.b_name, TUnit, unit_expr, body)) body.ty body.eff
    | _ -> mk (EApp (f, [unit_expr])) TAny E_Impure in
  match id with
  | "raise" ->
    (* At the type F* instantiated it at: a lambda whose body is a [raise]
       takes its result type from it. *)
    Some (Rule_prim (1, fun tys args ->
      let t = (match tys with [t] -> t | _ -> TAny) in
      match args with
      | [e] -> mk (ERaise e) t E_Impure
      | _ -> failwith "Custard: raise applied to the wrong number of arguments"))
  | "try_with" ->
    Some (Rule_prim (2, fun _ args ->
      match args with
      | [f; h] ->
        let body = force f in
        (* A handler that is syntactically [fun e -> match e with | ...]
           becomes the [ETry]'s own branches, and an exception none of them
           matches propagates -- which is what [try] means everywhere else and
           what the former ML backend's own [try_with] case did.  Applying the handler instead
           kept the match *inside* a catch-all branch, where a missing pattern
           is a failed match rather than a re-raise: [FStarC.Plugins.dynlink]
           turned every dynlink failure into "Pattern matching failed", and
           [try ... with] in F* source is this shape, since [ToSyntax]
           desugars it to a [function] with no catch-all.

           The branches may still mention the handler's binder, in a guard or
           a body, and splicing them would leave it free -- or captured by
           whatever outer variable has its name.  Such a handler keeps its
           match, under a branch that binds the binder to the exception, with
           a final branch that re-raises it so that an unmatched exception
           still propagates. *)
        let mentions (v:string) (brs:list branch) : ML bool =
          brs |> List.existsb (fun (_, g, e) ->
            occurs v e || (match g with Some g -> occurs v g | None -> false)) in
        let catch_all (brs:list branch) : ML bool =
          brs |> List.existsb (fun (p, g, _) ->
            None? g && (match p with PWild | PVar _ -> true | _ -> false)) in
        let branches =
          match h.e with
          | EFun ([b], body_h) ->
            (match body_h.e with
             | EMatch (scrut, brs) ->
               (match scrut.e with
                | EVar x when x = b.b_name ->
                  if not (mentions x brs) then brs
                  else
                    let brs =
                      if catch_all brs then brs
                      else brs @ [(PWild, None, mk (ERaise scrut) body_h.ty E_Impure)] in
                    [(PVar x, None, { body_h with e = EMatch (scrut, brs); eff = E_Impure })]
                | _ -> [])
             | _ -> [])
          | _ -> [] in
        let branches =
          if Cons? branches then branches
          else let x = mk (EVar exn_var) TExn E_Pure in
               [(PVar exn_var, None, mk (EApp (h, [x])) body.ty E_Impure)] in
        mk (ETry (body, branches)) body.ty E_Impure
      | _ -> failwith "Custard: try_with applied to the wrong number of arguments"))
  (* [failwith] and [exit] are the support module's own: [exit] in particular
     takes an F* [int], which is a [Z.t], and it is the realization that
     narrows it.  Naming no target lets each of [FStar.All], [FStarC.Effect]
     and [FStar.Exn] resolve to its own file. *)
  | "failwith" -> Some (Rule_extern { x_name = None; x_header = None })
  | "exit" -> Some (Rule_extern { x_name = None; x_header = None })
  | _ -> None

(* A garbage-collected reference is a [TRef (RGc, t)] on every backend: OCaml
   and F# print it as their own [ref], Cherry as a counted cell (cherry.md),
   and the C and karamel backends, which have no collector, reject it. *)
let ml_ref_ty (t:cty) : cty = TRef (RGc, t)

let ref_rule (id:string) : ML (option rule) =
  let rf tys (_ : list expr) : ML cty = ml_ref_ty (elt_of tys) in
  let unit_ty (_ : list cty) (_ : list expr) : ML cty = TUnit in
  let elt_of_arg (_ : list cty) (args : list expr) : ML cty =
    match args with
    | { ty = TRef (_, t) } :: _ -> t
    | { ty = TBuf t } :: _ -> t
    | _ -> TAny in
  match id with
  | "ref" -> Some (Rule_type (fun tys -> ml_ref_ty (elt_of tys)))
  | "alloc" | "mk_ref" ->
    Some (buf_prim 1 (BufCreate LHeap) E_Impure rf
            (fun args -> args @ [size_lit 1]))
  | "read" | "op_Bang" ->
    Some (buf_prim 1 BufRead E_Impure elt_of_arg
            (fun args -> args @ [size_lit 0]))
  | "write" | "op_Colon_Equals" ->
    Some (buf_prim 2 BufWrite E_Impure unit_ty
            (fun args -> match args with
                         | [r; v] -> [r; size_lit 0; v]
                         | args -> args))
  | _ -> None

(* -------------------------------------------------------------------- *)
(* Attribute-declared rules                                             *)
(* -------------------------------------------------------------------- *)

(* [@@custard_extern "target"], [@@custard_c_header "h.h"] and
   [@@custard_opaque] let a rule be declared in F* source, which covers the
   common cases (an [assume val] realized by hand) without an OCaml plugin. *)
let string_arg (t:S.term) : ML (option string) =
  match (SS.compress t).n with
  | Tm_constant (Const_string (s, _)) -> Some s
  | _ -> None

let attribute_string (attrs : list S.term) (a : Ident.lident) : ML (option string) =
  match U.get_attribute a attrs with
  | Some ((arg, _) :: _) -> string_arg arg
  | _ -> None

(* Section 63.1.  [@@custard_float 32] carries an integer rather than a
   string, and the accepted values are the IEEE 754 widths [fwidth] has.  A
   width Custard does not implement is an error at the declaration rather than
   a silent fallthrough to "no C representation" at the first use, which is
   several modules away and names the type instead of the attribute.

   Section 66.  bfloat16 is *not* reachable here.  [custard_float]'s contract
   is "IEEE 754 binary floating-point of the given width", and bfloat16 is not
   an IEEE 754 interchange format -- it is binary32 with 16 fraction bits
   dropped.  16 therefore means binary16, and bfloat16 has its own nullary
   attribute, because an integer width has no honest way to say which of the
   two 16-bit formats is meant. *)
let fwidth_of_attributes (attrs : list S.term) : ML (option fwidth) =
  if U.has_attribute attrs PC.custard_bfloat16_attr then Some BFloat16 else
  match U.get_attribute PC.custard_float_attr attrs with
  | Some ((arg, _) :: _) ->
    (match (SS.compress arg).n with
     | Tm_constant (Const_int (16, _)) -> Some Float16
     | Tm_constant (Const_int (32, _)) -> Some Float32
     | Tm_constant (Const_int (64, _)) -> Some Float64
     | Tm_constant (Const_int (n, _)) ->
       FStarC.Errors.raise_error0 FStarC.Errors.Codes.Error_CustardBadFloatWidth [
         FStarC.Errors.Msg.text
           ("Custard: [@@custard_float " ^ string_of_int n ^
            "] is not a floating-point width Custard implements.");
         FStarC.Errors.Msg.text
           "The accepted widths are 16, 32 and 64, which are IEEE-754                  binary16, binary32 and binary64.  bfloat16 is not an IEEE-754                  format and is [@@custard_bfloat16] rather than a width." ]
     | _ ->
       FStarC.Errors.raise_error0 FStarC.Errors.Codes.Error_CustardBadFloatWidth [
         FStarC.Errors.Msg.text
           "Custard: the argument of [@@custard_float] must be an integer                  literal, 16, 32 or 64." ])
  | _ -> None

let rule_of_attributes (attrs : list S.term) : ML (option rule) =
  if U.has_attribute attrs PC.custard_opaque_attr
  then Some Rule_opaque
  (* [has_attribute] only matches a bare fvar, and these carry an argument. *)
  else if Some? (U.get_attribute PC.custard_extern_attr attrs)
  then
    let name = match attribute_string attrs PC.custard_extern_attr with
               | Some "" -> None
               | r -> r in
    Some (Rule_extern { x_name   = name;
                        x_header = attribute_string attrs PC.custard_c_header_attr })
  else None

(* -------------------------------------------------------------------- *)
(* Lookup                                                               *)
(* -------------------------------------------------------------------- *)

(* The modules whose OCaml realization is written by hand rather than
   extracted: every one of these has a file of the same name under [src/ml] or
   [ulib/ml/plugin], and the build excludes it from extraction.  Custard
   links against the same realizations, so a type declared in one of them
   belongs to that file and must not be compiled again -- see {!Rule_realized}.

   The list is the convention, not an attribute on each module: marking fifty
   interfaces one at a time would be a rule about the build expressed in the
   library, and it would still have to be kept in step with the build.  It is
   the set of module names for which [src/ml] or [ulib/ml/plugin] holds a
   file of the same name, plus [FStar.Pervasives], whose hand-written
   [ulib/ml/app/FStar_Pervasives.ml] declares only the types the realizations
   use in their own signatures ([either], [dtuple], ...).  Listing a module that declares no type is harmless:
   the rule has no effect on values. *)
(* Section 8.3.  ulib declares the compiler's reflection and tactic API a
   second time, as the [FStar.Stubs.*] modules: abstract types and [assume
   val]s, standing for definitions the compiler already has.  They are not a
   separate implementation of anything, and a metaprogram that used them under
   their own names would not link against the engine that runs it -- so the
   namespace is rewritten to the one it is a stub for, and the two views become
   one set of names.  The former ML pipeline did the same rewrite,
   conditionally on [--codegen Plugin]; Custard does it unconditionally, because a whole-program compilation of the
   compiler never mentions these modules at all -- the compiler uses the
   [FStarC.*] originals -- so there is no second case to be in.

   [FStar.NormSteps] is the same arrangement without the [Stubs] segment. *)
let no_fstar_stubs (ns : list string) : list string =
  match ns with
  | "FStar" :: "NormSteps" :: rest -> "FStarC" :: "NormSteps" :: rest
  | "FStar" :: "Stubs" :: rest -> "FStarC" :: rest
  | _ -> ns


(* Section 63.2.  A name a float module declares and {!float_op} does not
   recognize becomes an ordinary external, which is deliberate: [bit_eq] and
   [to_string] are meant to be calls into a support library, and a library
   that opts in carries its own axioms besides.  But the fallthrough is
   silent, and its symptom is an undefined symbol at link time, a whole
   pipeline away from the misspelling.  [eq] is the one name worth catching:
   the vocabulary spells IEEE equality [ieee_eq] precisely because [eq] does
   not say *which* equality is meant, which is the same distinction that
   keeps [bit_eq] out of the operator table. *)
let float_vocabulary_hint (l : Ident.lident) : ML (option string) =
  match List.rev (Ident.path_of_lid l) with
  | id :: rev_ns ->
    (match float_of_module (no_fstar_stubs (List.rev rev_ns)) with
     | None -> None
     | Some _ ->
       (match id with
        | "eq" | "equal" | "equals" -> Some "ieee_eq"
        | _ -> None))
  | _ -> None

(* The rewrite says where a stub's definitions *live*; this recognises that
   they are stubs at all.  A stub is a second declaration of something the
   compiler already defines -- [FStar.Stubs.Syntax.Syntax.subst_elt] is the
   compiler's [FStarC.Syntax.Syntax.subst_elt], written out again so that a
   metaprogram can name it -- and compiling the stub's copy would put a second
   definition of that type in the module that already has the first.

   The consequences are drawn in [Extract.unstub_lid], which is where a
   request for a stub is answered with the compiler's own declaration.  The
   argument is the namespace *before* {!no_fstar_stubs}, since afterwards
   there is nothing left to recognise. *)
let is_stub_module (ns : list string) : bool =
  match ns with
  | "FStar" :: "Stubs" :: _ -> true
  | _ -> false

(* A handful of stubs do not live where {!no_fstar_stubs} says they do.  An
   exception is the clearest case: [FStar.Stubs.Tactics.Common.Stop] is how a
   metaprogram names the exception the tactic engine raises to abort, and the
   engine's own name for it is [FStarC.Errors.Stop] -- a different module, not
   just a different namespace.  Exception identity in OCaml is by declaration,
   so getting this wrong is not a naming inconvenience: the plugin declares a
   second [Stop], raises that one, and the compiler's handler does not catch
   it.  The failure is a Pulse tactic reporting
   [Custard_FStarC_Tactics_Common.FStarC_Tactics_Common_Stop] as an error
   message.  [UEnv.new_mlpath_of_lident] carries the same entry.

   [FStar.Stubs.Reflection.Types] has no compiler module at all: its abstract
   types are the compiler's syntax, which [FStarC_Reflection_Types.ml] says
   with OCaml abbreviations.  Without these entries a backend that does not
   compile that file (Cherry) has nothing to lay the types out with. *)
let stub_aliases : list (string & string) = [
  "FStar.Stubs.Tactics.Common.Stop", "FStarC.Errors.Stop";
  "FStar.Stubs.Tactics.Types.goal_type", "FStarC.Tactics.Types.goal_type_snapshot";
  "FStar.Stubs.Reflection.Types.namedv", "FStarC.Syntax.Syntax.bv";
  "FStar.Stubs.Reflection.Types.bv", "FStarC.Syntax.Syntax.bv";
  "FStar.Stubs.Reflection.Types.binder", "FStarC.Syntax.Syntax.binder";
  "FStar.Stubs.Reflection.Types.term", "FStarC.Syntax.Syntax.term";
  "FStar.Stubs.Reflection.Types.env", "FStarC.TypeChecker.Env.env";
  "FStar.Stubs.Reflection.Types.fv", "FStarC.Syntax.Syntax.fv";
  "FStar.Stubs.Reflection.Types.comp", "FStarC.Syntax.Syntax.comp";
  "FStar.Stubs.Reflection.Types.sigelt", "FStarC.Syntax.Syntax.sigelt";
  "FStar.Stubs.Reflection.Types.ctx_uvar_and_subst", "FStarC.Syntax.Syntax.ctx_uvar_and_subst";
  "FStar.Stubs.Reflection.Types.letbinding", "FStarC.Syntax.Syntax.letbinding";
  "FStar.Stubs.Reflection.Types.ident", "FStarC.Ident.ident";
  "FStar.Stubs.Reflection.Types.universe_uvar", "FStarC.Syntax.Syntax.universe_uvar";
  "FStar.Stubs.Reflection.Types.universe", "FStarC.Syntax.Syntax.universe";
]

(* Issue #4692.  [FStarC.NormSteps] is not a stub but a copy: the compiler
   refers to [FStar.NormSteps], which {!no_fstar_stubs} names
   [FStarC.NormSteps], so the compiler unit exports the type and its values
   under the ulib keys.  A [--with_fstarc] plugin that writes [FStarC.NormSteps]
   asks for the same declarations under the other key, and a miss compiles a
   second, incompatible [norm_step].  {!Extract.unstub_lid} uses this to ask
   with the key the compiler used. *)
let fstarc_mirror_of (ns : list string) : option (list string) =
  match ns with
  | "FStarC" :: "NormSteps" :: rest -> Some ("FStar" :: "NormSteps" :: rest)
  | _ -> None

(* [FStar.Bytes.bytes] is [struct { uint32_t length; const char *data; }] in
   krmllib's [compat.h], which every karamel-generated program includes; the
   direct-to-C backend has to ask for it by name. *)
(* [Lid], [Lid=name], [Lid@header] or [Lid=name@header].  An empty component
   is the same as an absent one, so [Lid=@h] is legal and means "keep the
   mangled name, include [h]". *)
let parse_extern_type (spec:string) : ML (option (string & extern)) =
  let opt (s:string) : option string = if s = "" then None else Some s in
  let lid, rest =
    match String.split ['@'] spec with
    | [a] -> a, None
    | [a; h] -> a, opt h
    | _ -> spec, None in
  let lid, nm =
    match String.split ['='] lid with
    | [a] -> a, None
    | [a; n] -> a, opt n
    | _ -> lid, None in
  if lid = "" then None
  else Some (lid, { x_name = nm; x_header = rest })

(* Deliberately empty.  A type with no F* definition and a representation
   fixed by the target is a fact about the *program being built*, not about
   F*: [FStar.Bytes.bytes] is a struct of a particular shape only because
   some C library says so, and hardcoding one library's answer here would
   make every other program wrong.  Hence [--custard_extern_type], and hence
   nothing built in. *)
let extern_types : list (string & extern) = []

let extern_type_of_lid (l:Ident.lident) : ML (option extern) =
  let s = Ident.string_of_lid l in
  let from_cmdline =
    Options.custard_extern_types () |> List.collect (fun spec ->
      match parse_extern_type spec with
      | Some (k, x) when k = s -> [x]
      | _ -> []) in
  match from_cmdline with
  | x :: _ -> Some x
  | [] -> extern_types |> List.tryPick (fun (k, x) -> if k = s then Some x else None)

(* Section 8.2.  The modules realized by hand that have an F* implementation
   too, so that {!is_interface_only_module} cannot tell.  A module with only an
   interface needs no entry here. *)
let realized_modules : list (list string) = [
  (* No hand-written file: {!dyn_rule} implements every name. *)
  ["FStar"; "Dyn"];
  ["FStar"; "List"];
  ["FStar"; "List"; "Tot"; "Base"];
  ["FStar"; "Pervasives"];
  ["FStar"; "Pervasives"; "Native"];
  (* The machine integers.  [machine_int_rule] above already turns every
     operation the modules *declare* into a builtin, so nothing normally
     reaches their F* definitions; [eq_mask] and [gte_mask] have no rule,
     though, and [FStar.UInt128] calls the 64-bit ones.  They are realized in
     [ulib/ml/app/ints] like the rest of the module (and [FStar.UInt8] in
     [ulib/ml/app/FStar_UInt8.ml], which is why that one was already here), so
     compiling them from source would both duplicate the realization's module
     and lose its constant-time implementation. *)
  ["FStar"; "Int8"];
  ["FStar"; "Int16"];
  ["FStar"; "Int32"];
  ["FStar"; "Int64"];
  ["FStar"; "UInt8"];
  ["FStar"; "UInt16"];
  ["FStar"; "UInt32"];
  ["FStar"; "UInt64"];
  (* Reached under their [FStar.Stubs.*] names; see {!no_fstar_stubs}.  The
     [FStarC] name has no interface of its own on the include path. *)
  ["FStarC"; "Reflection"; "Types"];
  ["FStarC"; "Tactics"; "Unseal"];
  ["Prims"];
  (* Section 128.  Pulse's lock, realized by hand rather than compiled from
     its F* model ([Pulse.Lib.SpinLock-model.fst], a busy-waiting loop over
     [Pulse.Lib.Atomic]).  The realization is [Pulse_Lib_SpinLock.ml] over
     OCaml's [Mutex] and [Pulse_Lib_SpinLock.c] over [pthread_mutex_t]. *)
  ["Pulse"; "Lib"; "SpinLock"];
]

(* Section 20.  karamel's Rust backend recognizes [Pulse.Lib.Slice] by name --
   the type as [TApp ((["Pulse"; "Lib"; "Slice"], "slice"), [t])] and each
   operation as an [ETApp] of its own lid -- and turns them into Rust's own
   slices, which are borrowed views rather than owning structs.  Compiling the
   F* definition instead, which is what Custard did and what is right for C,
   gives karamel a struct that owns its buffer, so [split] deep-copies and
   every write lands in a temporary (section 19.15).

   A module karamel models is realized in exactly the sense of section 8.2 --
   the target language defines it, keep the shape and do not emit it -- with
   one difference: the realization is reached under the F* name, so there is
   nothing to rename.  That is why this feeds [is_realized_module] rather than
   being a rule kind of its own.

   Only under [--codegen KrmlRust].  On the C path the F* definition
   is the implementation, and modelling it away would leave the program with
   no slice at all.

   Which modules karamel models is a fact about karamel, not about F*, so the
   list is data and [--custard_krml_model] can correct it without a rebuild.
   [Pulse.Lib.Slice] is the one karamel has today. *)
let builtin_krml_models : list (list string) = [
  ["Pulse"; "Lib"; "Slice"];
]

(* Section 77.  A type abbreviation the caller wants kept.  Not backend
   specific: naming a monomorphic instance is as meaningful on the OCaml path
   as on the karamel one, and an abbreviation that is emitted is always a
   legal thing for a target to see. *)
let is_no_unfold_lid (l : Ident.lident) : ML bool =
  let s = Ident.string_of_lid l in
  Options.custard_no_unfolds () |> List.existsb (fun m -> m = s)

let is_krml_model (ns : list string) : ML bool =
  Options.codegen () = Some Options.KrmlRust &&
  (builtin_krml_models |> List.existsb (fun m -> m = ns) ||
   Options.custard_krml_models () |> List.existsb (fun m ->
     m = String.concat "." ns))

(* karamel's Rust backend needs a *tuple*, not a struct that happens to have
   two fields: [Pulse.Lib.Slice.split] becomes [split_at], whose result it
   destructures with [retrieve_pair_type], and which fails outright -- a
   crash, not a diagnostic -- on anything but [MiniRust.Tuple [t; t]].

   So on that path [FStar.Pervasives.Native.tupleN] is modelled too.  Custard's
   IR has had [TTuple], [ETuple] and [PTuple] all along and [PrintKrml] prints
   all three; what it has never had is a reason to produce them, because a
   struct is what C wants and the C backends are all there was.

   Only the tuples, not the whole of [FStar.Pervasives.Native]: [option] is in
   the same module and karamel is happy to compile it. *)
let is_krml_model_name (ns : list string) (id : string) : ML bool =
  is_krml_model ns ||
  (Options.codegen () = Some Options.KrmlRust &&
   ns = ["FStar"; "Pervasives"; "Native"] &&
   (FStarC.Util.starts_with id "tuple" ||
    FStarC.Util.starts_with id "Mktuple"))

(* karamel recognizes a handful of F* definitions by name, and it spells those
   names the way F* spelled them before operator mangling was made uniform.
   Custard rewrites them on the way out for the same reason
   [FStarC.Extraction.Krml.krml_compat_name] does, and the two tables must
   agree: karamel lives in another repository and cannot be updated in the
   same commit.  Delete both once it has been taught the current names.

   The Prims operators are never extracted -- karamel supplies them as
   builtins ([Krml.Builtin.prepare]) -- so only references to them are ever
   emitted, but the name a reference carries still has to be the one karamel
   declares.  The [Pulse.Lib.Slice] operators are the ones its Rust backend
   matches on to emit native indexing (section 20). *)
let krml_compat_name (ns : list string) (id : string) : list string & string =
  match ns, id with
  | ["Prims"], "op_Plus"           -> ns, "op_Addition"
  | ["Prims"], "op_Minus"          -> ns, "op_Subtraction"
  | ["Prims"], "op_Tilde_Minus"    -> ns, "op_Minus"
  | ["Prims"], "op_Star"           -> ns, "op_Multiply"
  | ["Prims"], "op_Slash"          -> ns, "op_Division"
  | ["Prims"], "op_Percent"        -> ns, "op_Modulus"
  | ["Prims"], "op_Less"           -> ns, "op_LessThan"
  | ["Prims"], "op_Less_Equals"    -> ns, "op_LessThanOrEqual"
  | ["Prims"], "op_Greater"        -> ns, "op_GreaterThan"
  | ["Prims"], "op_Greater_Equals" -> ns, "op_GreaterThanOrEqual"
  | ["Pulse"; "Lib"; "Slice"], "op_Dot_Lparen_Rparen" ->
    ns, "op_Array_Access"
  | ["Pulse"; "Lib"; "Slice"], "op_Dot_Lparen_Rparen_Less_Minus" ->
    ns, "op_Array_Assignment"
  | _ -> ns, id

(* The operations of [Pulse.Lib.Slice] that karamel's Rust backend rewrites,
   from [AstToMiniRust.translate_expr]'s match on
   [EApp (ETApp (EQualified (["Pulse";"Lib";"Slice"], op), _, _, _), _)].
   Anything else in the module is modelled away with nothing to model it. *)
let builtin_krml_model_ops : list (list string & list string) = [
  ["Pulse"; "Lib"; "Slice"],
  ["from_array"; "op_Array_Access"; "op_Array_Assignment";
   "split"; "subslice"; "copy"; "len"];
]

(* Against the *karamel* spelling, since that is what the table lists and what
   the emitted reference will carry. *)
let is_known_krml_model_op (ns : list string) (id : string) : ML bool =
  match builtin_krml_model_ops |> List.tryFind (fun (m, _) -> m = ns) with
  | None -> true
  | Some (_, ops) ->
    let _, id = krml_compat_name ns id in
    ops |> List.existsb (fun o -> o = id)

(* The dependency graph of the program being extracted, for
   {!is_interface_only_module}.  Set by [Extract.init]. *)
let realized_deps : ref (option FStarC.Parser.Dep.deps) = mk_ref None

let set_deps (d : FStarC.Parser.Dep.deps) : ML unit =
  HashTable.clear shape_rules;
  realized_deps := Some d

(* Section 8.2.  A module with an interface and no implementation is realized
   by hand, as it was for ML extraction: there is no F* code to compile, so
   its values can only come from a hand-written [.ml] (or [.fs]).  So a new
   realized module needs no entry in {!realized_modules} (though the compiler's
   own still need a stage0 that has this rule).

   Only the ML backends.  On the C and karamel backends an interface-only
   module is not realized: its values are externals whatever this says, and
   its types are Custard's to lay out.  A module that is not on the include
   path at all is not interface-only either: nothing is known about it. *)
let is_interface_only_module (ns : list string) : ML bool =
  (Options.codegen () = Some Options.OCaml ||
   Options.codegen () = Some Options.FSharp) &&
  (match !realized_deps with
   | None -> false
   | Some d ->
     let lid = FStarC.Ident.lid_of_path ns FStarC.Range.dummyRange in
     let tgt = Options.codegen_target () in
     FStarC.Parser.Dep.module_has_interface d tgt lid &&
     not (FStarC.Parser.Dep.deps_has_implementation d tgt lid))

(* Cherry realizes modules by hand too (ulib/c/cherry.c), but not every
   interface-only one: Pulse's ([Pulse.Lib.Core], ...) stay externals with no
   header of their own.  So rather than {!is_interface_only_module}, Cherry
   lists its realized interface-only modules. *)
let cherry_realized_modules : list (list string) = [
  ["FStar"; "All"];
  ["FStar"; "Bytes"];
  ["FStar"; "Char"];
  ["FStar"; "Exception"];
  ["FStar"; "IO"];
  ["FStar"; "ImmutableArray"];
  ["FStar"; "ImmutableArray"; "Base"];
  ["FStar"; "Issue"];
  ["FStar"; "Parse"];
  ["FStar"; "Pprint"];
  ["FStar"; "Sealed"];
  ["FStar"; "String"];
  ["FStarC"; "Array"];
  ["FStarC"; "BaseTypes"];
  ["FStarC"; "Effect"];
  ["FStarC"; "Filepath"];
  ["FStarC"; "Format"];
  ["FStarC"; "Getopt"];
  ["FStarC"; "Hash"];
  ["FStarC"; "Int"; "Extra"];
  ["FStarC"; "Json"];
  ["FStarC"; "List"];
  ["FStarC"; "Platform"; "Base"];
  ["FStarC"; "Plugins"; "Base"];
  ["FStarC"; "Pprint"];
  ["FStarC"; "String"];
  ["FStarC"; "StringBuffer"];
  ["FStarC"; "Time"];
  ["FStarC"; "Timing"];
  ["FStarC"; "Util"];
]

let is_tuple_name (n : name) : bool =
  n.ns = ["FStar"; "Pervasives"; "Native"] && FStarC.Util.starts_with n.id "tuple"

(* The [tupleN] types and their constructors, on a backend that links no
   hand-written OCaml: nothing outside the program fixes their representation,
   so they are laid out like any other type (section 8.2). *)
let is_unrealized_tuple (ns : list string) (id : string) : ML bool =
  Options.codegen () <> Some Options.OCaml &&
  ns = ["FStar"; "Pervasives"; "Native"] &&
  (FStarC.Util.starts_with id "tuple" || FStarC.Util.starts_with id "Mktuple")

let keeps_tuple_ctor (n : name) : ML bool =
  is_tuple_name n &&
  (match Options.codegen () with
   | Some Options.C | Some Options.KrmlC -> false
   | _ -> true)

let is_realized_module (ns : list string) : ML bool =
  realized_modules |> List.existsb (fun m -> m = ns)
  || is_krml_model ns
  || is_interface_only_module ns
  || (Options.custard_cherry () &&
      cherry_realized_modules |> List.existsb (fun m -> m = ns))


(* A realization *replaces* the F* module, values included: where there is a
   hand-written [.ml] the F* definitions are a model, and a model that
   disagrees with the realization is exactly the sort of thing extraction
   must not silently pick between.  [FStar.Dyn] is the case that makes it
   concrete -- [dyn] is [unit -> Dv value_type_bundle] in F* and [TAny] under
   {!dyn_rule}, so [undyn]'s body forces a thunk that is not one -- but the
   rule is not about that one module: if a realization does not implement the
   whole interface, that is a bug in the realization, and the OCaml linker
   says so.

   The exceptions are the modules whose realization defines no representation
   of its own, so that there is nothing for it to replace.  [FStar.Pervasives]
   has no hand-written file at all and is listed above only so that the
   [either] and [dtuple] types the realizations name in their signatures are
   pinned.  [FStar.Pervasives.Native] does have one, but it is transparent --
   [type ('a,'b) tuple2 = 'a * 'b], and every value a projection out of it --
   and these are types Custard represents natively, so its [fst] and [snd] are
   ordinary F* code over a representation both sides already agree on.
   Compiling them is also what keeps [tuple2] monomorphizable: an external's
   signature freezes the types in it (section 5.0), and a frozen [tuple2] has
   no C representation at all. *)
let type_only_realized_modules : list (list string) = [
  ["FStar"; "Pervasives"];
  ["FStar"; "Pervasives"; "Native"];
]

let is_type_only_realized_module (ns : list string) : ML bool =
  type_only_realized_modules |> List.existsb (fun m -> m = ns)

(* Realized modules whose OCaml realization is only an optimization of the F*
   source, which is complete.  Cherry has no OCaml to link, so it compiles them
   from source rather than leaving the C runtime to reimplement them.
   The sources for Cherry of [FStar.Pprint] and [FStar.String] are their own
   implementations, [FStar.Pprint-c.cherry.fst] and
   [FStar.String-c.cherry.fst], which target selection picks. *)
let cherry_source_modules : list (list string) = [
  (* [FStar.Issue-c.cherry.fst], with the compiler's issue type. *)
  ["FStar"; "Issue"];
  ["FStar"; "List"];
  ["FStar"; "List"; "Tot"; "Base"];
  ["FStar"; "Option"];
  ["FStar"; "Pprint"];
  ["FStar"; "String"];
  ["FStarC"; "Array"];
  ["FStarC"; "BaseTypes"];
  ["FStarC"; "Filepath"];
  ["FStarC"; "Format"];
  ["FStarC"; "Getopt"];
  ["FStarC"; "Hash"];
  ["FStarC"; "Int"; "Extra"];
  ["FStarC"; "Json"];
  ["FStarC"; "List"];
  ["FStarC"; "Platform"; "Base"];
  ["FStarC"; "Plugins"; "Base"];
  ["FStarC"; "Pprint"];
  ["FStarC"; "SmallInt"];
  ["FStarC"; "String"];
  ["FStarC"; "StringBuffer"];
  (* [FStar.Stubs.Tactics.Unseal], whose interface defines [unseal]. *)
  ["FStarC"; "Tactics"; "Unseal"];
  ["FStarC"; "Time"];
  ["FStarC"; "Timing"];
  ["FStarC"; "Util"];
]

let is_cherry_source_module (ns : list string) : ML bool =
  cherry_source_modules |> List.existsb (fun m -> m = ns)

(* Section 128.2.  A realization is hand-written *OCaml* (section 8.2), so a
   realized module's types keep their F* shape on the C backends: [Prims.list]
   and [FStar.Pervasives.Native.option] are in realized modules, and a C program
   that could not see their layout could not be compiled at all.

   This table names the modules whose realization is hand-written C as well.
   There the layout is the realization's, not F*'s: [Pulse.Lib.SpinLock.lock]
   is a [ref bool] in F* and a [pthread_mutex_t *] in [Pulse_Lib_SpinLock.h],
   and emitting the F* struct would give the linker two incompatible
   definitions of one C type -- the second of which no compiler would see.
   So on a C backend the type becomes an external declared by that header,
   which is the same treatment [@@custard_extern] gives (section 8.1, kind 4),
   and the module's values carry the header too, so that the header's own
   prototypes are the only ones.

   The header's name follows the realization convention the OCaml side already
   uses: the mangled module name, [Pulse_Lib_SpinLock.h]. *)
let c_realized_modules : list (list string) = [
  ["Pulse"; "Lib"; "SpinLock"];
]

let c_realization_header (ns : list string) : ML (option string) =
  if c_realized_modules |> List.existsb (fun m -> m = ns)
  then Some (String.concat "_" ns ^ ".h")
  else None

(* The hardcoded rules: the registry populated by {!register_rule}, then the
   families matched by the shape of the name. *)
(* Section 3.2c: [FStar.Custard.dyn] is a call-site marker, not a
   computation.  It exists to survive the normalization that computes a
   specialization key -- which is why it is [irreducible] -- and carries no
   run-time meaning of its own, so it compiles to its argument. *)
let custard_rule (id:string) : ML (option rule) =
  match id with
  | "dyn" -> Some (Rule_prim (1, fun _ args ->
                     match args with
                     | [e] -> e
                     | _ -> failwith "FStar.Custard.dyn applied to the wrong number of arguments"))
  | _ -> None

(* Section 71.  Names whose value arguments are *compile-time data* rather
   than run-time values, and which are therefore reduced before the rule for
   them runs.

   This is not the same judgement as [@@normalize_for_extraction], which is a
   statement by the programmer about one definition.  Here it follows from the
   type: the contents of a [Pulse.Lib.GlobalArray.static_array] are in the
   program image by construction, so an argument that has not reduced to a
   literal is not a slow compile but a program with no meaning, and reducing
   it is not a heuristic.

   Reduction is still bounded by --custard_norm_budget, so a table built by a
   function that does not terminate is reported rather than hung on. *)
let normalizes_arguments (l : Ident.lident) : ML bool =
  Ident.string_of_lid l = "Pulse.Lib.GlobalArray.mk_static_array"

(* [FStar.List.Tot.Base]'s two erasing refinement coercions.  They strip or
   add a
   refinement on the elements of a list and are the identity on the
   representation, which is exactly what every realization of the module says:
   [let list_unref _ l = l] in OCaml, the same in F#, and nothing at all in C.

   They need a rule rather than [Rule_realized] because of the [_].  The
   OCaml realization was written for the former ML backend, which kept the
   erased [#p:(a -> prop)] as a dummy parameter; Custard erases it, so a call through
   the realization is one argument short and the realization's own definition
   reads it as the list.  Saying "identity" here settles it for both, and for
   the backends that have no realization to call.

   [list_refb] is not here: its predicate returns [bool] rather than [prop], so
   it is computation, Custard keeps it, and the call through the realization
   has the two arguments the realization expects. *)
let list_coercion_rule (id:string) : ML (option rule) =
  match id with
  | "list_unref" | "list_ref" ->
    Some (Rule_prim (1, fun _ args ->
      match args with
      | [a] -> a
      | _ -> failwith ("Custard: " ^ id ^ " applied to the wrong arity")))
  | _ -> None

(* Under Cherry (cherry.md, "Arrays") an immutable array is a counted cell
   updated in place when unique.  Its type keeps its own name,
   [FStar.ImmutableArray.Base.t], and its operations are [IArr] nodes. *)
let iarray_name : name = { ns = ["FStar"; "ImmutableArray"; "Base"]; id = "t"; spec = None }

let iarray_rule (id:string) : ML (option rule) =
  let prims (id:string) (ts:list cty) : cty = TApp ({ ns = ["Prims"]; id = id; spec = None }, ts) in
  let arr tys (_ : list expr) : ML cty = TApp (iarray_name, [elt_of tys]) in
  let prim (n:int) (ret : list cty -> list expr -> ML cty) : option rule =
    Some (buf_prim n (IArr id) E_Pure ret (fun args -> args)) in
  match id with
  | "t" -> Some (Rule_type (fun tys -> TApp (iarray_name, [elt_of tys])))
  | "of_list" -> prim 1 arr
  | "upd" -> prim 3 arr
  | "push" -> prim 2 arr
  | "make" -> prim 2 arr
  | "to_list" -> prim 1 (fun tys _ -> prims "list" [elt_of tys])
  | "length" -> prim 1 (fun _ _ -> prims "int" [])
  | "index" -> prim 2 (fun tys _ -> elt_of tys)
  | _ -> None

(* [FStar.Dyn.dyn] is [TAny] on every backend: [Obj.t] on OCaml, [obj] on
   F#.  There [mkdyn] and [undyn] are coercions ([Obj.magic], [box]/[unbox]).
   [FStar.Dyn] stays in {!realized_modules} so that its F* model is never
   compiled.  Under Cherry
   (cherry.md, "The any type") a [TAny] is a value with the type information
   that releases it, so [mkdyn] and [undyn] are [Dyn] nodes at the value's
   type. *)

let dyn_rule (id:string) : ML (option rule) =
  let prim (f:string) (ret : cty -> cty) : option rule =
    Some (Rule_prim (1, fun tys args ->
      let t = ret (elt_of tys) in
      if Options.custard_cherry ()
      then mk (EOp ({ po_op = Dyn f; po_ty = None }, args)) t E_Pure
      else match args with
           | [a] -> mk (ECoerce (a, t)) t a.eff
           | _ -> failwith "FStar.Dyn applied to the wrong number of arguments")) in
  match id with
  | "dyn" -> Some (Rule_type (fun _ -> TAny))
  | "mkdyn" -> prim "mk" (fun _ -> TAny)
  | "undyn" -> prim "get" (fun t -> t)
  | _ -> None

(* [FStar.Sealed] is realized by [FStar_Sealed.ml], where a [sealed a] is the
   [a] itself and every operation is the identity or an application.  Cherry
   has no OCaml to link, and the type is [assume]d, so there is no F* source
   to compile either: the rules say the same thing as the realization. *)
let sealed_rule (id:string) : ML (option rule) =
  let ty (ts:list cty) (i:int) : ML cty =
    if List.length ts > i then List.nth ts i else TAny in
  match id with
  | "sealed" -> Some (Rule_type (fun ts -> ty ts 0))
  | "seal" | "unseal" ->
    Some (Rule_prim (1, fun _ args ->
      match args with
      | [x] -> x
      | _ -> failwith "FStar.Sealed applied to the wrong number of arguments"))
  | "map_seal" | "bind_seal" ->
    Some (Rule_prim (2, fun ts args ->
      match args with
      | [x; f] -> mk (EApp (f, [x])) (ty ts 1) E_Impure
      | _ -> failwith "FStar.Sealed applied to the wrong number of arguments"))
  | _ -> None

let shape_rule (l:Ident.lident) : ML (option rule) =
  let path = Ident.path_of_lid l in
  match List.rev path with
  | id :: rev_ns ->
    let ns = no_fstar_stubs (List.rev rev_ns) in
    (match machine_int_of_module ns with
     | Some sw -> machine_int_rule sw id
     | None ->
       match float_of_module ns with
       | Some fw -> float_rule fw id
       | None ->
       if ns = ["Prims"] then prims_rule id
       (* [FStar.Pervasives] is also a *realized* module, so this has to
          fall through rather than shadow: [pervasives_rule] claims one
          name, and everything else in the module -- [Mkdtuple3] and
          friends -- still has to reach [is_realized_module] below. *)
       else if ns = ["FStar"; "Pervasives"] && Some? (pervasives_rule id)
       then pervasives_rule id
       (* Section 119.  [FStar.Int.Cast.Full] is [FStar.Int.Cast] with
          the conversions that mention 128 bits; the names are spelled
          the same way and [int_cast_rule] reads them the same way. *)
       else if ns = ["FStar"; "Int"; "Cast"] ||
               ns = ["FStar"; "Int"; "Cast"; "Full"]
       then int_cast_rule id
       else if ns = ["FStar"; "All"] || ns = ["FStarC"; "Effect"]
       then (match ref_rule id with
             | Some r -> Some r
             | None ->
               (match exn_rule id with
                | Some r -> Some r
                | None -> pulse_rule ns id))
       else if ns = ["FStar"; "Custard"] then custard_rule id
       else if ns = ["FStar"; "Exn"] then exn_rule id
       else if ns = ["FStar"; "List"; "Tot"; "Base"] &&
               Some? (list_coercion_rule id)
       then list_coercion_rule id
       else if Options.custard_cherry () &&
               (ns = ["FStar"; "ImmutableArray"; "Base"] ||
                ns = ["FStar"; "ImmutableArray"]) &&
               Some? (iarray_rule id)
       then iarray_rule id
       else if ns = ["FStar"; "Dyn"] && Some? (dyn_rule id)
       then dyn_rule id
       else if Options.custard_cherry () && ns = ["FStar"; "Sealed"] &&
               Some? (sealed_rule id)
       then sealed_rule id
       (* A rule for one name beats the module-wide [Rule_realized], as
          for every family above. *)
       else if Some? (pulse_rule ns id) then pulse_rule ns id
       else if is_realized_module ns &&
               not (is_unrealized_tuple ns id) &&
               not (Options.custard_cherry () && is_cherry_source_module ns)
       then Some Rule_realized
       else None)
  | [] -> None

let builtin_rule (l:Ident.lident) : ML rule =
  let key = Ident.string_of_lid l in
  let r =
    match HashTable.try_find table key with
    | Some r -> Some r
    | None ->
      match HashTable.try_find shape_rules key with
      | Some r -> r
      | None -> let r = shape_rule l in HashTable.add shape_rules key r; r
  in
  match r with
  | Some r -> r
  | None -> raise No_custard_rule

(* Extensions are chained in the same style as the karamel extension points of
   [FStarC.Extraction.Krml] (see [register_pre_translate_type] there): each
   registered function may decline by raising [No_custard_rule], in which case
   the rest of the chain is tried. *)
let ref_lookup_rule : ref rule_lookup_t = mk_ref builtin_rule

let register_pre_rule (f : rule_lookup_t) : ML unit =
  let before : rule_lookup_t = !ref_lookup_rule in
  ref_lookup_rule := (fun l -> try f l with No_custard_rule -> before l)

let register_post_rule (f : rule_lookup_t) : ML unit =
  let before : rule_lookup_t = !ref_lookup_rule in
  ref_lookup_rule := (fun l -> try before l with No_custard_rule -> f l)

let lookup_rule (l:Ident.lident) : ML (option rule) =
  try Some (!ref_lookup_rule l) with No_custard_rule -> None

(* -------------------------------------------------------------------- *)
(* Section 36.  What a rule can add to the program                      *)
(* -------------------------------------------------------------------- *)

let plugin_roots : ref (list Ident.lident) = mk_ref []

let register_root (l:Ident.lident) : ML unit =
  plugin_roots := !plugin_roots @ [l]

let registered_roots () : ML (list Ident.lident) = !plugin_roots

let lifted : ref (list decl) = mk_ref []

let lift_named (id:string) (fs:list flag) (e:expr) : ML expr =
  let n = { ns = []; id = id; spec = None } in
  let bs, body =
    match e.e with
    (* Section 49.4.  A zero-binder [EFun] is not a function -- it is a
       roundabout way of writing its own body -- and lifting one produces a
       [DLet] with no binders, which is a top-level *variable*.  That loses
       the function-ness silently, and with it the point of the flags: a
       [Prologue "__global__"] on a global variable is not a kernel, it is a
       C compiler error at best.  So it is refused with the same message as
       any other non-lambda, which is what it is. *)
    | EFun (b :: bs, body) -> b :: bs, body
    | _ ->
      FStarC.Errors.raise_error0 FStarC.Errors.Codes.Error_CustardBadLift [
        FStarC.Errors.Msg.text
          ("Custard: lift_named was given something other than a lambda for `"
           ^ id ^ "'.");
        FStarC.Errors.Msg.text
          "Only a lambda has parameters and a body to lift; anything else is \
already a value and can be referred to where it stands.";
        FStarC.Errors.Msg.text
          "A lambda with an empty binder list counts as `anything else': it \
is its own body, and lifting it would make a top-level variable rather than \
a function.  Give it a parameter -- a unit one if it needs none." ] in
  let ret = match e.ty with
            | TArrow _ -> List.fold_left (fun t (_:binder) ->
                            match t with TArrow (_, _, r) -> r | _ -> t)
                            e.ty bs
            | t -> t in
  if !lifted |> List.existsb (fun d -> (name_of_decl d).id = id) then
    FStarC.Errors.raise_error0 FStarC.Errors.Codes.Error_CustardBadLift [
      FStarC.Errors.Msg.text
        ("Custard: lift_named was asked for the name `" ^ id ^ "' twice.");
      FStarC.Errors.Msg.text
        "A lifted name is emitted verbatim, so two of them are one symbol. \
Derive a distinct name from whatever distinguishes the two lifts." ];
  lifted := !lifted @
    [DLet { dl_name    = n;
            dl_typars  = [];
            dl_binders = bs;
            dl_ret     = ret;
            dl_eff     = body.eff;
            dl_body    = body;
            (* [Root], because the reference this returns is the only one and
               it lives in a term the caller has not finished building.  The
               rule's own declaration reaches it once that term is emitted,
               but the extraction loop collects roots before it can know
               that. *)
            dl_flags   = Root :: fs }];
  mk (EQual (n, [])) e.ty e.eff

let take_lifted () : ML (list decl) =
  let ds = !lifted in
  lifted := [];
  ds

let cur_decl : ref (option name) = mk_ref None

let current_decl () : ML (option name) = !cur_decl

let set_current_decl (n:option name) : ML unit = cur_decl := n
