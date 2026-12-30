(*
   Copyright 2008-2026 Microsoft Research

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

(** The Custard IR.

    Custard is a whole-program, demand-driven, monomorphizing extraction
    pipeline.  See doc/ref/custard.md for the design; this module defines the
    intermediate representation described in section 2 of that document.

    The IR is similar to the ML extraction IR (FStarC.Extraction.ML.Syntax) but
    kept separate so that the two can evolve independently.  The salient
    differences:

      - there is no [MLTY_Erased]: erasure is a property computed by the
        representation analysis, and erased things are deleted rather than
        replaced by [unit];
      - discriminators are IR nodes ([EDiscrim]), not generated functions;
      - a coercion node ([ECoerce]) stands for all of [Obj.magic],
        [Ghost.reveal]/[hide] and representation changes, and is kept
        distinct from the machine-integer conversion ([ECast]) even though
        both are spelled as a cast in C: only the former is a no-op;
      - there are no function-local recursive let-bindings: they are lifted to
        the top level, which breaks the cycle between the declaration and term
        types.
*)
module FStarC.Custard.Syntax

open FStarC
open FStarC.Effect
open FStarC.List
open FStarC.Ident
open FStarC.Const
open FStarC.BaseTypes

open FStarC.Class.Show
open FStarC.Class.PP

(** {1 Names} *)

(** A name in the IR refers to one *specialization* of one source definition.
    [spec] is [None] for a definition that was not specialized at all, and
    otherwise the suffix distinguishing this specialization from its siblings
    -- a human-readable reminder of what it was for ("string", "3"), made
    unique by the extractor.  *Every* specialization has one, including the
    only one: a bare name would then mean two different things depending on
    how many siblings happened to exist, which is exactly the sort of thing
    that makes generated code hard to read. *)
type name = {
  ns:   list string;
  id:   string;
  spec: option string;
}

val mangled_name : name -> ML string
val string_of_name : name -> ML string

(** {1 Local names} *)

(** A local name is the source [ppname] plus a uniquifying suffix, because two
    distinct F* [bv]s routinely share a [ppname].  The separator is a character
    no F* identifier and no target-language identifier can contain, so the two
    halves can always be told apart again -- which is what lets
    {!FStarC.Custard.Rename} hand the source spelling back at the very end of
    the pipeline, and what makes a name that escaped it obvious on sight. *)
val uniq : string -> int -> ML string

(** The part of a local name before the uniquifying suffix. *)
val base_name : string -> ML string

(** {1 Effects} *)

(** The effect lattice, ordered [E_Ghost < E_Pure < E_Impure].  We deliberately
    do not subdivide [E_Impure]: Custard's only effect-directed question is
    whether a term may be dropped, duplicated or reordered, and all impure
    effects answer it the same way. *)
type eff =
  | E_Ghost
  | E_Pure
  | E_Impure

(** [join e1 e2] is the least upper bound. *)
val join_eff : eff -> eff -> eff

(** [is_pure e] holds when a term with effect [e] may be freely dropped,
    duplicated and reordered. *)
val is_pure : eff -> bool

(** {1 Types} *)

(** Section 119.  The integer widths the IR can name.  Deliberately *not*
    [FStarC.Const.width]: that type enumerates the widths F* has literal
    syntax for -- [0uy], [0ul], [0sz] -- and 128 is not one of them, so
    adding a case there would add a constructor to a reflection type that
    no F* program can ever produce.  What the IR needs is a width the
    *target* has, which is a different question with a different answer.

    [WSizet] is [size_t], whose width is the target's business; it is a
    constructor rather than a width because that is exactly what C says. *)
type iwidth =
  | W8
  | W16
  | W32
  | W64
  | W128
  (** Section 119.  [FStar.UInt128] and [FStar.Int128], compiled to C's
      [unsigned __int128]/[__int128].  Only the C backend has these: the
      type is a GCC/Clang extension rather than C11, neither OCaml nor
      karamel's Rust path has a 128-bit machine integer, and where it is
      unavailable the F* implementation is still there to fall back on. *)
  | WSizet

(** The [FStarC.Const.width] a machine-integer literal was written at, as an
    IR width.  Total, because every width F* can write is one the IR has. *)
val iwidth_of_width : width -> iwidth

(** How many bits a width has.  [WSizet] answers 64, which is a statement
    about the targets this compiler supports rather than about C: the
    question is only ever asked by a rule that needs a rotate distance or a
    representable-range test, and on every target Custard emits for,
    [size_t] is 64 bits. *)
val width_bits : iwidth -> int

(** The floating-point formats, section 38.  Named after the source modules
    [FStar.Float32] and [FStar.Float64], and matching karamel's [width] so
    that the krml backend can hand them straight over. *)
type fwidth =
  | Float32
  | Float64
  (** Sections 66 and 98.  The two 16-bit formats.  Unlike the wider two these
      have no portable C spelling: [_Float16] is C23 and its availability
      varies by target, [__bf16] more so.  So the type and the operations are
      the *consumer's*, named by Custard and supplied by the program -- which
      on a target that has the formats in hardware is where they were going to
      come from anyway.  Which is also why they are separate constructors
      rather than a width field: at these two, an operator is a call. *)
  | Float16
  (** IEEE 754 binary16. *)
  | BFloat16
  (** bfloat16: binary32's exponent range with 8 fraction bits.  *Not* an
      IEEE 754 interchange format, which is why it is not reachable through
      [@@custard_float] -- see [@@custard_bfloat16]. *)

(** {1 Constants} *)

(** A floating-point literal, section 39.  IEEE 754 is sign-and-magnitude and
    so is this: [-0.0] and [0.0] are different floats, and
    [FStar.Float64.bit_eq] can tell them apart, but they are the same *real
    number* and [FStarC.Real.real] is canonical, so a sign folded into the
    magnitude would be a sign lost.

    Section 125.5: the special values are their own cases rather than
    magnitudes, because [FStarC.Real.real] is a rational and neither of them
    is one.  A NaN has no sign here -- IEEE 754 gives it one, but no operation
    F\* exposes can observe it, and a literal that could be written two ways
    and compared equal neither way is worse than one that cannot. *)
type float_lit =
  | FLNum of bool & Real.real
  (** A finite literal: its sign, and its magnitude as the exact rational
      [mantissa * 10^exponent], which is never negative. *)
  | FLNan
  (** A quiet NaN. *)
  | FLInf of bool
  (** An infinity, and its sign. *)

type constant =
  | CUnit
  | CBool   of bool
  | CInt    of int & int_base & option (signedness & iwidth)
  (** An integer literal, section 39: the mathematical integer it denotes,
      and the base it was written in.  The base has no bearing on the value
      and is carried for the reader of the generated code, who wrote [0xff]
      and should not be shown 255. *)
  | CFloat  of float_lit & fwidth
  | CChar   of char
  | CString of string

(** Who frees what a [TRef] points at. *)
type ref_kind =
  | RManual
  (** The program, explicitly: a Pulse reference, whose permissions say when
      it is freed and by whom. *)
  | RGc
  (** The runtime: an ML reference, garbage-collected on OCaml and F#,
      reference-counted under Cherry, and rejected by the C and karamel
      backends. *)

type cty =
  | TVar   of string
  | TInt   of signedness & iwidth
  (** A machine integer.  Installed by a builtin rule (section 8): the source
      [FStar.UInt32.t] is a record wrapping a refined [nat], which Custard must
      not look inside. *)
  | TFloat of fwidth
  (** An IEEE 754 binary float, [float] or [double] in C (section 38).  As
      with [TInt] the source type is opaque -- [FStar.Float64.t] is a [new
      val t : Type0] -- and a builtin rule installs this in its place. *)
  | TArrow of cty & eff & cty
  | TApp   of name & list cty
  | TConst of constant
  (** Section 69.  A *value* argument of an applied external type: the [16]s
      of [wmma::fragment<matrix_a, 16, 16, 16, half, row_major>], the [N] of
      [std::bitset<N>].

      Legal only as an argument of a [TApp] whose head is an external type
      with a template target, and every backend that meets one anywhere else
      refuses.  This is a deliberately narrow node: it is not a type, it
      denotes nothing, and it exists because C++'s type language has
      non-type parameters and F*'s target-independent [cty] otherwise has
      nowhere to put one. *)
  | TBuf   of cty
  (** A pointer to a mutable, contiguous run of values: Pulse's [array], [vec]
      and [ptr] (section 8.4).  One node for all of them is what lets the C
      backend emit a real pointer instead of a call into a runtime. *)
  | TInline of cty
  (** Only meaningful on a constructor field: the field's contents are stored
      in the constructor itself rather than behind a pointer to them, so its
      record type's fields take the place of it (section 5.7).  [Extract] puts
      it there, [Simplify.inline_fields] takes every one of them away again;
      no later pass and no backend ever sees one. *)
  | TRef   of ref_kind & cty
  (** A pointer to a single mutable value: Pulse's [ref] and [box]
      ([RManual]), or an ML reference from [FStar.All] or [FStarC.Effect]
      ([RGc]).  C makes no distinction between a [TRef (RManual, _)] and a
      [TBuf] -- both are [t*], and the buffer operations apply to either --
      but OCaml does, and a [t ref] is both the honest translation and a far
      better one than a one-element array (section 8.4). *)
  | TExn
  (** [Prims.exn], the one extensible variant.  It has no parameters and no
      layout to derive: its constructors arrive one at a time, as [DExn]
      declarations (section 8.5).  Only OCaml has a representation for it. *)
  | TTuple of list cty
  | TUnit
  (** The sole inhabited erased value.  Erased *types* have no
      representation at all and are deleted; [TUnit] is only for the residual
      positions where a value must exist. *)
  | TAny
  (** Representation unknown; the analogue of the ML extraction's [MLTY_Top].
      Because the program is whole and monomorphic, this should be rare, and
      each occurrence is worth reporting. *)


(** {1 External type templates (section 69)} *)

(** One piece of an external type's target spelling.  [TP_arg i] stands for
    the type's [i]th source binder, counting from zero and counting *all* of
    them, which is the numbering the author of the [assume val] sees. *)
type tmpl_piece =
  | TP_lit of string
  | TP_arg of int

(** Split a [@@custard_extern] target into literal text and placeholders.
    [{0}] and friends are the placeholders; [{{] is a literal brace; a [{]
    that does not begin either is literal too, since C++ has no use for one
    and a target string is not a format the author asked to be parsed.

    A string with no placeholder yields a single [TP_lit], which is how the
    unparameterized spelling stays exactly what it was. *)
val template_of_string : string -> ML (list tmpl_piece)

(** Does this target mention any argument?  The whole of the difference
    between an external type whose arguments are dropped (which is what one
    with a fixed C spelling wants) and one that is a template. *)
val is_template : list tmpl_piece -> ML bool

(** The IR's own name for a floating-point width: [f32], [f64], [f16],
    [bf16].  Used in diagnostics and in monomorphization keys. *)
val fwidth_to_string : fwidth -> string

(** The literal as it is spelled in generated code, e.g. ["-1.5"], ["314e-7"].
    Always parseable back by [float_lit_of_string], and always denoting the
    same number: section 39.2. *)
val float_lit_to_string : float_lit -> string

(** Parse the argument of [FStar.Float64.of_literal].  [None] if it is not a
    decimal floating-point literal -- an optional sign, a mantissa with at
    least one digit and at most one point, and an optional decimal exponent
    -- and not one of the special spellings [nan], [inf] and [infinity], the
    last two with an optional sign.  Sections 39.2 and 125.5. *)
val float_lit_of_string : string -> option float_lit

(** Section 118.  The integer [n] as a literal of format [fw], or [None] when
    [fw] cannot hold it exactly.  [FStar.Float32.of_int] is a *conversion*: it
    rounds above 2^24, and 2^53 at [Float64], so folding it is only sound for
    an [n] the format represents.  What this is really for -- [0] and [1],
    which is what ulib derives [zero] and [one] from -- is never in question.
*)
val float_lit_of_int : fwidth -> int -> option float_lit

(** The literal as it is spelled in generated code, in the base it was
    written in.  Never carries a suffix or a cast: those are a backend's.

    This is F*'s spelling, which is also OCaml's and Rust's.  It is *not*
    C's: see {!c_int_lit_to_string}. *)
val int_lit_to_string : int -> int_base -> string

(** The same, in a base C can write.  C spells octal with a leading zero
    rather than with [0o], and has no binary literal before C23, so octal is
    respelled and binary falls back to decimal.  Section 43.1.

    Dropping a base costs the reader something the value may not pay for: an
    F* [0o17] emitted as C [0o17] is rejected by every C compiler, and emitted
    as C [17] would be seventeen. *)
val c_int_lit_to_string : int -> int_base -> string

(** Equality of the *values* two constants denote.  Structural equality is not
    that: an integer literal also carries the base it was written in, which is
    for the reader and not part of the number, so [1] and [0x1] are equal here
    and distinct to [=].  Section 39.1. *)
val const_eq : constant -> constant -> bool

(** {1 Patterns and terms} *)

type pat =
  | PWild
  | PVar   of string
  | PConst of constant
  | PCtor  of name & list pat
  (* A record's fields, named.  The layout analysis gives a
     single-constructor type a record representation, and a match on it has to
     be spelled the way the target language spells one; [PCtor] cannot say it
     because the constructor no longer exists.  The list need not mention every
     field. *)
  | PRecord of name & list (string & pat)
  | PTuple of list pat
  | POr    of list pat
  (* [PAs (p, x)] matches [p] and also binds [x] to the whole value.  Only
     the Cherry pass introduces it, after simplification, to name a cell
     matched by a nested pattern so that the cell can be reused (cherry.md,
     "Heap cell reuse"); only the C printer meets it. *)
  | PAs    of pat & string

type binder = {
  b_name: string;
  b_ty:   cty;
}

(** Where a buffer allocated by [BufCreate] lives, and hence who frees it. *)
type lifetime =
  | LStack
  | LHeap

(** The primitive operators a builtin rule (section 8) may introduce.  The
    names and the grouping deliberately follow karamel's, since that is the
    backend that has to give them a C meaning. *)
type op =
  | Add | AddW | Sub | SubW | Mult | MultW | Div | DivW | Mod
  (** The [W] variants wrap around instead of being undefined on overflow. *)
  | BOr | BAnd | BXor | BShiftL | BShiftR | BNot
  | Eq | Neq | Lt | Lte | Gt | Gte
  | And | Or | Not
  (** The buffer operations (section 8.4).  All of them are impure except
      [BufSub] and [BufNull], which only compute an address. *)
  | BufCreate of lifetime  (** [init; len] *)
  | BufRead                (** [buf; idx] *)
  | BufWrite               (** [buf; idx; v] *)
  | BufSub                 (** [buf; idx] *)
  | BufFree                (** [buf] *)
  | BufNull                (** no arguments; the element type is the node's *)
  | BufIsNull              (** [buf] *)
  | BufBlit                (** [src; dst; len] *)
  (** Section 71.  A run whose contents are known at compile time: the
      arguments are the elements, and the node's type is the [TBuf].

      Unlike every other operation here this one is not a computation.  It is
      an *initializer*, and C accepts a braced one only where an object is
      being declared, so the C backend takes it in a global's body and
      nowhere else (error 393).  The other two backends have a value form for
      it and are unrestricted. *)
  | BufLit                 (** [e_0; ...; e_n-1] *)
  (** Section 71.  The conversion at the far end of a {!BufLit}: the object
      is [const] in C, and this is where a pointer to it becomes a pointer to
      non-[const].

      It cannot be an [ECast] or an [ECoerce], because both of those are
      identities when their source and target types agree and [Layout] drops
      them on exactly that test --- the two pointer types are the same [cty]
      and differ only in a qualifier the IR does not model.  It is an
      operation so that it survives to the printer. *)
  | BufUnconst             (** [buf] *)
  (** Section 120.  [Commented (before, after)] applied to one operand is that
      operand with a comment on either side of it: [Pulse.Lib.Comment]'s
      [comment_gen], and -- with a unit operand and an empty [after] --
      its [comment].

      It is an operation rather than a node of its own because it has to
      survive every pass without any of them having to know what it is, and a
      one-operand [EOp] already does that.  Its effect is [E_Impure]: the
      operand of a [comment_gen] may well be pure, but a pure unit expression
      is deleted, and deleting the comment is the one thing this must not do.
      That also pins it in place, so the comment cannot drift away from what
      it is a comment on.

      The two strings are emitted verbatim.  {!Builtins} is where they are
      checked for a [*/], because that is where they are still known to have
      come from a literal the author wrote. *)
  | Commented of string & string
  (** Cherry (cherry.md).  [RcInc x] and [RcDec x] take one more or drop one
      reference to the value of the variable [x], at [x]'s own type.  Only
      the Cherry pass inserts them, after every other pass has run, and only
      the C printer in Cherry mode accepts them. *)
  | RcInc
  | RcDec
  (** Cherry.  The operations on an ML reference ([TRef (RGc, t)]), which the
      Cherry pass rewrites the buffer operations on one into: [RefNew v]
      allocates a cell holding [v], [RefGet r] returns a counted copy of its
      value, and [RefSet r v] replaces it.  [RefPeek r] reads the value
      without counting it when the cell is this thread's, and a counted copy
      otherwise, which [RefUnpeek r x] then releases: the Cherry pass uses
      them for a read the code around it only borrows. *)
  | RefNew
  | RefGet
  | RefSet
  | RefPeek
  | RefUnpeek
  (** Cherry: heap cell reuse (cherry.md).  [Reset (c, kept) x] takes the
      owned cell [x], built with constructor [c], whose fields the branch
      has read; [kept] says which of them the branch goes on to use.  If
      [x] is unique, the fields not kept are released and [x]'s memory is
      returned as a token; otherwise the kept fields are counted, [x] is
      released, and the token is null.  [Reuse (c, c') (w :: args)] builds
      constructor [c'] in the memory of token [w] (from a cell of
      constructor [c]) if there is one and it fits, and allocates otherwise.
      [ResetFree w] frees a token that no constructor reuses. *)
  | Reset of name & list bool
  | Reuse of name & name
  | ResetFree
  (** Cherry: a record update (cherry.md, "Record updates").
      [Update (c, is) (x :: vs)] takes the owned cell [x], built with
      constructor [c], and the values [vs], and returns a cell of [c] with
      the fields at the positions [is] (ascending) replaced by [vs] and the
      others as in [x]: [x] itself if it is unique, which loses the fields
      it replaces, and otherwise a copy, with its fields counted.  When [c]
      names an unboxed record, [x] is that record, and the result a copy of
      it with the fields at [is] released and replaced. *)
  | Update of name & list int
  (** Cherry: an operation on an immutable array ([FStar.ImmutableArray.Base.t],
      which Cherry represents as a counted cell), named as in that module:
      [of_list], [to_list], [length], [index], [upd] or [push]. *)
  | IArr of string
  (** Cherry: [FStar.Dyn] (cherry.md, "The any type").  [Dyn "mk"] makes a
      [TAny] of its operand, taking it; [Dyn "get"] reads the
      value back out of one at the node's type, borrowing it. *)
  | Dyn of string
  (** Cherry: a Pulse reference or array ([TRef (RManual, t)] or [TBuf t]) holding
      counted values (cherry.md, "References").  Everything stored in one is
      marked shared first.  [PBuf "alloc" [v; n]] allocates on the heap,
      taking [v]: the length goes in a header, so that [PBuf "free" [b]] can
      release the elements.  [PBuf "read" [b; i]] returns a counted copy;
      [PBuf "write" [b; i; v]] takes [v] and releases the value it replaces;
      [PBuf "blit"] is a counting [BufBlit].  A stack allocation stays a
      [BufCreate], with no initializer: [PBuf "init" [b; v; n]] fills it,
      taking [v], and [PBuf "drop" [b; n]] releases it at the end of its
      scope. *)
  | PBuf of string
  (** Cherry: exceptions, as error returns (cherry.md, "Exceptions").  A
      thread-local slot holds the exception being propagated.  [ExnRaise e]
      stores [e] there (taking it); [ExnPending] tests whether the slot is
      full; [ExnTake] empties it, returning the exception; [ExnExit] leaves
      the function with the exception still pending, returning a dummy value
      of the function's type (or, in a global's initializer, reports it as
      uncaught).  Only the Cherry pass inserts them. *)
  | ExnRaise
  | ExnPending
  | ExnTake
  | ExnExit
  (** C: [Pulse.Lib.Closure] (custard.md, section 136).  [ClosureNew f] boxes
      the function [f] with what it captures and is a [custard_closure *];
      [Simplify.lift_lambdas] leaves [f] either a top-level name or a
      partial application of one to the captured variables.
      [ClosureCall c], at the boxed function's own arrow type, is the
      function in the box: it is only meaningful as the head of an
      application to every argument of that arrow.  A closure is freed with
      [BufFree]. *)
  | ClosureNew
  | ClosureCall

(** The machine type a primitive operation works at. *)
type prim_ty =
  | PInt   of signedness & iwidth
  | PFloat of fwidth

(** A primitive operation, together with the machine type it operates at.
    [po_ty = None] means the operands are booleans or mathematical integers,
    i.e. the operation is not width-directed.

    Section 38: this used to be [po_int : option (signedness & width)].  The
    distinction that matters at most sites is still "is there a width here",
    but a few of them -- [And] and [Or] are bitwise at a width, narrow
    integer results need truncating -- mean *integer* specifically, and a
    float must not be swept in with them. *)
type prim_op = {
  po_op:  op;
  po_ty:  option prim_ty;
}

(** Does this operation work at an *integer* width?  [And], [Or] and [Not] are
    the bitwise operators there and the connectives otherwise, and a narrow
    integer result may need truncating; neither question is about floats. *)
val at_int_width : prim_op -> bool


(** Every expression node carries its type and effect: monomorphization means
    both are always known, and the simplification passes need the effect at
    every node to decide what they may move. *)
type expr = {
  e:   expr';
  ty:  cty;
  eff: eff;
}

and expr' =
  | EConst   of constant
  | EVar     of string
  | EQual    of name & list cty
  (** A reference to a top-level declaration, applied to its remaining
      (i.e. not monomorphized away) type arguments. *)
  | ELet     of string & cty & expr & expr
  (** Non-recursive only. *)
  | EApp     of expr & list expr
  | EFun     of list binder & expr
  | EMatch   of expr & list branch
  | EIf      of expr & expr & expr
  | ESeq     of expr & expr
  | ECtor    of name & list expr
  | ETuple   of list expr
  | ERecord  of name & list (string & expr)
  | EProj    of expr & name & string
  | EDiscrim of expr & name
  | ECoerce  of expr & cty
  (** A change of *representation*: [Obj.magic], [Ghost.reveal]/[hide], and
      the boundaries section 5.4 inserts where [TAny] meets a concrete type.
      It computes nothing, so nested coercions fuse and a coercion to the type
      the operand already has is dropped. *)
  | ECast    of expr & cty
  (** A numeric conversion: [FStar.Int.Cast.uint32_to_uint8] and friends
      (section 5.5), and [FStar.Float64.of_int] (section 38).  It is *not* a
      no-op -- narrowing loses bits, a sign change reinterprets them, and an
      integer-to-float conversion rounds -- so it never fuses with anything.
      The target is always a [TInt] or a [TFloat]. *)
  | EAny
  (** An arbitrary value of the node's type: what an uninitialized stack
      allocation is filled with.  Only a rule may introduce it. *)
  | EAbort   of string
  (** Abort at run time; the string says why.  This is what a placeholder
      compiles to -- [Prims.admit], [Prims.magic], a body Custard could not
      extract -- so nothing has been proved about whether control reaches
      it, and no pass may assume that it does not. *)
  | EUnreachable of string
  (** Control provably never reaches here; the string says why.  Only a rule
      may introduce it, and only for a primitive whose precondition F* has
      proved false (Pulse's [unreachable], section 8.3, and
      [FStar.Pervasives.false_elim]).  It aborts like [EAbort] if reached, but
      unlike [EAbort] the passes may delete the branches that lead to it. *)
  | EOp      of prim_op & list expr
  | EWhile   of expr & expr
  | ERaise   of expr
  (** Raise an exception value.  The value is an ordinary [ECtor] of a
      constructor declared by a [DExn] (section 8.5), so nothing here is
      special-cased; only the control flow is. *)
  | ETry     of expr & list branch
  (** [try e with | p -> ...].  The branches match on a [TExn], so they are
      the same [branch] as an [EMatch]'s, and the last one is a catch-all
      rather than exhaustive -- an uncaught exception propagates. *)

and branch = pat & option expr & expr

(** {1 Declarations} *)

type flag =
  | Rec of list name       (** the SCC this declaration belongs to *)
  | Private
  | Root
  (** A root of the extraction, named by [--custard_entry]: it must survive
      dead-code elimination even though nothing in the program calls it. *)
  | Entrypoint
  (** The definition named by [--custard_main], which the generated program
      invokes on startup.  There is at most one. *)
  | NoNewtype
  | Inline
  (** Substitute this definition at its fully applied uses and do not emit it.
      Set for the record projectors and discriminators F* generates, whose
      bodies are a single field access or tag test: emitting them as functions
      turns every field read into a call, which the backends have no way to
      undo. *)
  | Erased
  (** The type has no runtime representation at all (section 5.1).  Set by the
      extractor for types F* considers non-informative; the layout analysis
      propagates it structurally. *)
  | Comment of string
  | Prologue of string
  (** Section 36.3.  Text to emit immediately before this declaration's
      definition in the generated C, and nothing at all in OCaml.  A CUDA
      kernel is an ordinary function with [__global__] in front of it, so for
      a plugin generating device code this flag is the difference between a
      kernel and a host function.  Custard does not read the string. *)
  | Epilogue of string
  (** Text to emit immediately after the definition; the counterpart of
      {!Prologue}. *)
  | ClosurePrologue of string
  (** Section 51.3.  A prologue for everything this declaration *reaches*,
      rather than for the declaration itself.

      {!Prologue} decorates one declaration, and for CUDA that is not enough:
      a [__global__] function may only call [__device__] functions, so
      marking a kernel says nothing about the ordinary C functions its body
      calls, and [nvcc] rejects every one of them.  There is no number of
      per-declaration flags a plugin can set, because the set is the
      transitive callees of a term the plugin has just built.

      So this flag is propagated instead, by *cloning* (section 51.5).
      Every function reachable from this one -- not this one, and not one
      that carries a {!Prologue} of its own, which is another entry with its
      own regime -- is copied once per distinct string, the copy is given the
      string as its {!Prologue} and a name disambiguated by it, and the calls
      inside this declaration and inside the copies are redirected to the
      copies.  The originals are left undecorated for whatever else calls
      them.  In CUDA the string is ["__device__"]; for a CPU target it is a
      [target(...)] attribute, which must never end up on a function some
      caller reaches without checking the CPU first.  Globals are neither
      copied nor decorated.

      Consumed by {!FStarC.Custard.Simplify}.  No backend sees one. *)
  | ClosureGuard of string
  (** Section 51.6.  A C preprocessor condition for this declaration *and*
      for the copies {!ClosurePrologue} makes for it, which
      {!FStarC.Custard.Simplify} turns into a {!Guard} on each.  The
      declaration itself is included because it calls those copies.  Copies
      are made once per (prologue, guard) pair. *)
  | Guard of string
  (** Section 51.6.  The direct-to-C backend wraps this declaration's
      prototype, header declaration and definition in [#if s ... #endif].
      Other backends ignore it. *)
  | IfDef of string
  (** Section 51.6.  On an external of type [bool]: its value is the C
      preprocessor condition [s].  An [if] testing it compiles to
      [#if s / #else / #endif]; no other use is allowed (error 398), and no
      declaration is emitted for it.  Direct-to-C backend only. *)
  | CMacro
  (** Section 68.  A parameterless definition of constant value becomes a C
      preprocessor [#define] rather than a variable.

      karamel's [@@ CMacro ]; recognized under the same F\* attribute and
      given the same spelling, uppercased, because the point is that a
      consumer's existing C compiles unchanged against either pipeline's
      header.

      This is not decoration.  A variable --- even one the header declares
      [extern] --- is not a *constant expression*, so it may not initialize an
      object with static storage duration, may not be a [case] label, and is
      invisible to [#if].  Those are the three ordinary uses of a protocol
      constant, so a header exporting them as variables is a header a caller
      cannot use for the thing the constant is for.

      The body must be a constant expression; error 389 if it is not. *)
  | CIfDef
  (** karamel-only.  An [assume val] of type [bool] whose value is a C
      preprocessor condition: a test of it compiles to [#if] rather than to a
      read of a variable.

      karamel's [@@ CIfDef ], recognized under the same F\* attribute and
      carried through to it unchanged, because the backend that acts on it is
      karamel's and the decision it makes -- which [if] becomes a [#if] -- is
      about the C it prints.

      Like {!CMacro} this is not decoration.  A compile-time flag that
      survives as a variable is a variable the target never defines, so the
      reference is a link error if the declaration is kept and an undeclared
      identifier if it is dropped.  Only the direct-to-C backend has no use
      for it, and ignores it. *)
  | CReference
  (** Section 70.2.  Values of this external type are *handles*: a binding of
      one aliases rather than copies.

      [@@custard_c_reference], on an [@@custard_extern] type.  The case is a
      C++ value object whose F\* model is a handle -- a Tensor Core fragment,
      where F\* holds an [lseq (fragment ...)] and hands each element its own
      permission, so reading an element yields a handle and copying it is
      right in F\* because the permission travels separately.  In C++ the
      fragment is an object, so [auto acc = accFrags[i]; mma_sync(acc, ...)]
      writes a copy that dies at the end of the iteration --- and nothing
      warns, the class being copyable and a reference to a fresh copy being
      well-formed.  Wrong code, no diagnostic.

      The direct-to-C backend emits a local bound from an *lvalue* of such a
      type as [T &x = ...].  Only there: a struct field, a return type and an
      array element are storage rather than a binding, and a value in storage
      is a value.  Warning 391 reports the one remaining place a copy can
      still lose a write, a parameter of a Custard-compiled function.

      The other backends refuse it (error 390's third case), because the
      output would compile and be wrong. *)
  | CInline
  (** Ask the C compiler to inline this definition.  [inline] in the generated
      C, nothing in OCaml.  Custard's own inlining decisions are {!Inline},
      which is a different thing: that one substitutes and emits nothing. *)
  | Deriving of string
  (** Section 130.  Ask the OCaml backend for a [\[@@deriving <s>\]] item
      attribute on this type's definition, so that a ppx generates the
      functions the string names.  [\[@@PpxDerivingYoJson\]] in F\* source is
      [Deriving "yojson"], which is the one spelling the extractor recognizes
      today and the one the ML extractor has always honoured.

      Custard does not read the string and generates nothing itself: what the
      attribute means is a question for the preprocessor that consumes the
      generated [.ml], not for F\*.  Every other backend ignores the flag,
      there being no ppx behind any of them.

      A type with no definition of its own in the generated OCaml carries no
      [\[@@deriving\]]: an abstract or erased one is reported as an
      ineffective attribute (warning 371) rather than emitted as code that
      does not compile, and a [Realized] one is the hand-written module's
      business, since Custard emits no declaration for it at all. *)
  | Realized
  (** The declaration is realized by hand-written OCaml, in the support module
      named by its own namespace (section 8.2): [FStarC.Platform.Base.sys] is
      [FStarC_Platform_Base.sys].  Custard keeps the declaration so that its
      shape -- constructors, fields, arities -- is visible to the passes, but
      does not emit it, and prints every reference to it, to its constructors
      and to its fields with the realization's own unmangled names.  Its
      representation is therefore fixed outside F*: no erasure, no newtype
      collapse and no inline-field expansion may touch it. *)
  | Modelled
  (** karamel supplies this declaration itself on the backend being emitted
      for, and recognizes it by its F* name (section 20).
      [Pulse.Lib.Slice.slice] under [--codegen KrmlRust] is the case
      and today the only one: karamel matches
      [TApp ((["Pulse"; "Lib"; "Slice"], "slice"), [t])] and rewrites it to
      Rust's own borrowed slice, and matches each operation as an [ETApp] of
      its own lid and rewrites it at the *use site*.

      So Custard keeps the declaration for its shape and emits nothing at all
      for it -- not even the abstract declaration an {!Extern} gets, because
      karamel is going to supply its own answer and two would conflict -- and
      the type must additionally stay *polymorphic*, since the shape karamel
      matches is an application and an application with no arguments is not
      one.  {!FStarC.Custard.Monomorphize} freezes it for that reason.

      Deliberately not {!Realized}, though the two say almost the same thing.
      A realization is hand-written OCaml, so on the karamel path a [Realized]
      declaration is still Custard's to emit; a model is the target compiler's
      and never is.  Sharing the flag dropped [FStar.Pervasives.Native.tuple2]
      from the karamel output, which every [split] needs. *)
  | NoUnfold
  (** This type abbreviation stands for itself: neither
      {!FStarC.Custard.Monomorphize.unfold_cty} nor
      {!FStarC.Custard.Layout.resolve} may replace it by its body, and the
      abbreviation is emitted.

      Custard unfolds abbreviations by default and has to: [option sid_t] and
      [option U16.t] are the same type, and a monomorphizer that took the two
      spellings at face value would clone it twice.  But an abbreviation is
      also the only way to give a monomorphic instance of a polymorphic type a
      name of one's own, and on the karamel path that name is the C struct's:
      [CBOR.Pulse.Raw.Slice.byte_slice = Pulse.Lib.Slice.slice uint8] is how
      the CBOR library keeps its byte slice out of the way of a consumer that
      also monomorphizes [slice uint8] and would otherwise emit a second,
      conflicting [typedef] for it.

      Set by [--custard_no_unfold] or [@@custard_no_unfold]; see section 77
      of doc/ref/custard.md. *)
  | Extern of option string & option string
  (** The type is defined outside F*: an abstract [val t : Type0] carrying
      [@@custard_extern] (section 8.1, kind 4).  Custard keeps the declaration
      so that uses of the type have a name to refer to, but emits no
      definition for it; the C backends spell it with the name in the first
      component -- the mangled one when it is [None] -- and, when the second
      is set, include that header.  Its representation is fixed outside F*,
      so no erasure and no newtype collapse may touch it. *)
  | SourceRecord
  (** The source declaration was written as a record, [type t = { a; b }],
      rather than as a one-constructor inductive.  Custard represents both the
      same way and decides which to emit by layout (section 5.5), so the
      distinction only matters for a [Realized] type: there the OCaml shape is
      the hand-written one, and a realization mirrors what the F* source said
      -- [FStarC.Parser.Frontend.code_fragment] is an OCaml record and
      [FStar.Pervasives.dtuple4] an OCaml variant. *)
  | CherryBoxed
  (** [[@@cherry_boxed]]: under Cherry the type is a counted heap cell, as a
      recursive type is (cherry.md, "Boxed types"). *)
  | Existential of string & string
  (** Section 33.4.  The source inductive is an existential package: the
      constructor named first stores a [Type0] field, named second, that a
      later field's type mentions, so the representation depends on the
      contents and there is no C layout for it (section 30.3).

      Nothing reads this flag to make a decision -- the type is rejected
      either way, by whichever of its fields lost its representation first.
      It exists so that the rejection can say *why*.  Error 364 could
      already, because a monomorphized binder has the source type in hand;
      368 could not, because it fires in the backend on an [IR] type from
      which the [Type0] field has already been erased, and so guessed --
      "that is a Custard bug, please report it" -- at the one shape that is
      not one. *)
  | Imported of string & option string
  (** This declaration was compiled by an already-built unit (section 12), the
      one named first.  It is present so that this unit's passes can see its
      shape -- a type's layout, a function's signature -- but it is not emitted
      and its uses print qualified by that unit's namespace.

      The second component is the F* module whose file it was emitted into,
      when the upstream unit split its output (section 12.9): a reference then
      has to name that file rather than the unit, and the declaration may be
      spelled by its plain identifier rather than its mangled one. *)
  | CallArity of list bool
  (** Section 135.  The calling convention of a top-level definition on the
      backends with polymorphic closures, OCaml and F#.  One entry per F\*
      argument position the definition's own parameters consume; [true] marks
      a position that is not passed at runtime (an erased or monomorphized
      argument).  A call passes the arguments in these positions filtered by
      the flags, and every argument past them unfiltered, erased ones as
      [()]: that is how a function value on the heap is called, and the
      definition returns one.  A reference that supplies fewer arguments than
      there are flags, with a dropped one among those missing, is
      eta-expanded into such a value.  Recorded here rather than recomputed
      so that a separately compiled unit (section 12) calls the definition
      the way it was compiled. *)
  | Member of name & string
  (** Section 133.  This declaration is the member named second of the OCaml
      functor instance named first, a [DModule].  It is emitted as nothing;
      a use is spelled as the module's member, and the declaration depends on
      the module so that the module is emitted first and kept alive. *)
  | CherryConv of list bool
  (** Cherry: the [[@@@cherry_owned]] ([Some true]) and
      [[@@@cherry_borrowed]] ([Some false]) attributes on the definition's
      leading parameters, which borrow inference does not change. *)
  | CherryMode of list (option bool)
  (** Cherry (cherry.md, "Calling convention").  For each parameter, whether
      the definition takes it owned; a plain parameter is listed as owned.
      Set on the exported definitions of a unit built with the Cherry
      backend, from its borrow inference, so that a unit linked against it
      calls them the way they were compiled.  A definition imported without
      it is taken to own every parameter. *)
  | CName of string
  (** The exact direct-C spelling requested by a global [rename_let].
      Logical identities and linkage are unchanged.  Kept in compiled units
      so that consumers use the producer's spelling. *)

  | DeclareInCHeader
  (** Emit this external function's prototype in the direct-C header,
      after the types it uses, instead of in the source. *)
  | StaticAssert of string
  (** [[@@custard_c_static_assert]] (section 140): this parameterless
      definition of type [bool] is a compile-time check, not a variable.  The
      C backends emit [_Static_assert(body, "<string>")] in its place and
      nothing else: no storage, no initializer, no name.  The string is the
      F* name of the lemma it was made from. *)

type tydef =
  | TAbbrev  of cty
  | TRecord  of list (string & cty)
  | TVariant of list (name & list (string & cty))
  | TAbstract

type dtype = {
  dt_name:   name;
  dt_params: list string;
  dt_body:   tydef;
  dt_flags:  list flag;
}

type dlet = {
  dl_name:    name;
  dl_typars:  list string;
  dl_binders: list binder;
  dl_ret:     cty;
  dl_eff:     eff;
  dl_body:    expr;
  dl_flags:   list flag;
}

type dexternal = {
  dx_name:  name;
  dx_typars: list string;
  (** The type parameters [dx_ty] is abstract in, as [dl_typars] is for a
      compiled definition.  An external is not printed as a declaration, but a
      call site still has to instantiate its signature: a realization written
      polymorphically -- which they all are -- would otherwise make every
      result [any]. *)
  dx_ty:    cty;
  dx_target: option string;
  (** The symbol's name in the target language, when it is not the one derived
      from [dx_name]; set by [@@custard_extern "..."]. *)
  dx_header: option string;
  (** The C header that declares it, for the direct-to-C backend; set by
      [@@custard_c_header "..."]. *)
  dx_flags: list flag;
}

type dexn = {
  de_name: name;
  de_args: list cty;
  de_flags: list flag;
}

(** Section 133.  An instance of an OCaml functor:
    [module M = F (struct type k = ... let v = ... end)].  The argument's type
    members are given by their definitions and its value members by the
    top-level declarations holding them, so every expression the argument
    contains is an ordinary [DLet] that every pass already knows how to
    process.  OCaml backend only. *)
type dmodule = {
  dm_name:    name;
  dm_functor: string;                (** the functor's OCaml path *)
  dm_types:   list (string & cty);
  dm_values:  list (string & name);
  dm_flags:   list flag;
}

type decl =
  | DType     of dtype
  | DLet      of dlet
  | DExternal of dexternal
  | DExn      of dexn
  | DModule   of dmodule

(** A whole program: topologically sorted, with recursive groups marked by the
    [Rec] flag rather than by a syntactic grouping, so that the extraction loop
    can emit declarations as it discovers them. *)
type program = list decl

(** {1 Layout verdicts} *)

(** A layout is not just a tag: it records *which* source field survives in
    *which* target slot, because every constructor application, projection and
    pattern has to be rewritten accordingly.  Knowing only that
    [type foo = { a: prop; b: bool }] "is a newtype" does not say whether
    [Mkfoo a b] translates to [a] or to [b].

    These live here rather than in {!FStarC.Custard.Layout}, which is what
    derives them, because a *linked* unit's verdicts arrive from its interface
    instead (section 12.2) and both modules have to name them. *)

(** Where a source field ends up in the target representation. *)
type slot =
  | S_erased            (** the field has no runtime representation *)
  | S_at of int         (** the field lives at target position i *)

type ctor_layout = {
  cl_name:   name;
  cl_tag:    option int;          (** [None] when the type has a single ctor *)
  cl_slots:  list slot;           (** one per *source* field, in source order *)
  cl_arity:  int;                 (** number of surviving fields *)
  cl_fields: list (string & cty); (** the surviving fields, in target order *)
}

type newtype_layout = {
  nt_ctor:  name;
  nt_field: string;
  nt_index: int;   (** index of the surviving field in the *source* field list *)
  nt_ty:    cty;   (** the payload type, in terms of the type's parameters *)
}

type layout =
  | L_erased                            (** no runtime representation at all *)
  | L_newtype of newtype_layout         (** exactly one field survives *)
  | L_struct  of list ctor_layout
  | L_abbrev  of cty                    (** a transparent abbreviation *)
  | L_opaque                            (** abstract or externally realized *)

(** How one inlined field is stored.

    [| Bar of a & b] is how F* source spells a two-argument constructor, but
    what it denotes is a constructor with *one* argument pointing at a pair, so
    every [Bar] costs an allocation and an indirection nobody asked for
    (FStarLang/FStar#4382).  An inline field says instead: keep the inner
    record's fields in the constructor itself.  [Extract] marks such a field by
    wrapping its type in [TInline] -- tuples without being asked, anything else
    on [@@@custard_inline_field] -- and the layout analysis decides what to do
    with the marker. *)
noeq
type expansion = {
  ex_ty:    cty;                  (** the field's declared type, [TApp (R, _)] *)
  ex_type:  name;                 (** R *)
  ex_ctor:  option name;          (** R's constructor, when R is still a variant *)
  ex_src:   list (string & cty);  (** R's fields, instantiated *)
  ex_dst:   list (string & cty);  (** what they become in the outer constructor *)
}

(** A plan for one constructor, in field order: each field's name before and
    after, and what it expands to.  A field can be renamed without expanding,
    because expanding its neighbour shifts the positional names along. *)
type fplan = list (string & string & option expansion)

(** Everything a *downstream* unit has to be told about a type: not just its
    declaration but the verdict reached about it, which the downstream unit
    must adopt rather than re-derive.  A verdict is recorded for every type a
    unit reached, including the ones that came out with no runtime
    representation at all -- that is as much a verdict as any other. *)
type type_info = {
  ti_erased: bool;
  ti_layout: layout;
  ti_ctors:  list ctor_layout;
  (** The constructor layouts, recorded separately because [L_newtype],
      [L_erased] and [L_opaque] do not carry them and the rewriter still needs
      them: an application or a pattern of a collapsed type's constructor has
      to be rewritten just the same. *)
  ti_record: bool;
  (** Whether the type is represented as a record rather than as a
      one-constructor variant. *)
  ti_plans:  list (name & fplan);
  (** How each of its constructors stores its inlined fields. *)
}

(** The representation verdicts, keyed on the constructor they are about, for
    every type the program uses -- the ones it compiled and the ones it linked
    against alike.  The layout analysis derives them; the passes that apply
    them look them up here and never decide anything themselves, which is what
    keeps a representation a function of the type. *)
noeq
type verdicts = {
  vd_records: FStarC.HashTable.t string name;
  (** constructor -> the record type it becomes.  Deliberately not the field
      names: [inline_fields] changes those, so the only correct source for
      them is the declaration the rewriter is looking at. *)
  vd_plans:   FStarC.HashTable.t string fplan;
  (** constructor -> how its inlined fields are stored *)
}

(** {1 Helpers} *)

(* Instantiate type variables, e.g. to specialize a polymorphic declaration's
   signature to a particular call site. *)
val subst_cty : list (string & cty) -> cty -> ML cty


val mk : expr' -> cty -> eff -> expr
val unit_expr : expr
val name_of_decl : decl -> name

(** The 40-bit integer {!stable_hash} spells. *)
val stable_hash_int : string -> ML int

(* Ten hex digits that depend only on [s].  For naming a generated helper
   after what it is, so that its name survives edits elsewhere in the
   program.  Not [FStarC.Hash.of_string], which differs between the OCaml and
   the Cherry builds of the compiler: the output must not. *)
val stable_hash : string -> ML string

(** Six digits of {!stable_hash}: what tells apart two names that would
    otherwise be spelled the same.  A number in order of discovery would do
    too, but then one more use of [List.map] renames the ones after it, all
    over the program.  Six are enough for the few that clash; the caller
    still has to check that the name is free. *)
val name_hash : string -> ML string
(** The template pieces of an external declaration's target spelling, if it
    has a target and that target mentions any argument.  The one place that
    decides whether a [TApp] of an external type is a template, so that
    monomorphization and every backend agree about it. *)
val extern_template_of_flags : list flag -> ML (option (list tmpl_piece))

val decl_flags : decl -> list flag
val has_flag : list flag -> flag -> ML bool

(** Every type name a type mentions, as [string_of_name] keys. *)
val type_names_of_cty : cty -> ML (list string)

(** Every type name a declaration's *signature* mentions -- what a caller has
    to be able to name in order to use it.  A declaration's body is not
    consulted: an interface does not export one. *)
val type_names_of_decl : decl -> ML (list string)

(** The unit a declaration was imported from, or [None] if this run compiled
    it.  An imported declaration is never emitted. *)
val imported_unit : decl -> ML (option string)

(** The file an imported declaration lives in, for an upstream unit that split
    its output; [None] for a local declaration or a whole-program upstream. *)
val imported_home : decl -> ML (option string)

(** Section 133.  The functor instance and member name a [Member] flag
    records, if there is one. *)
val member_of : list flag -> ML (option (name & string))

(** {1 Traversal} *)

(** Section 121.  The immediate sub-expressions of a node, in the order they
    are written: the head of an application before its arguments, a
    scrutinee before its branches, a guard before its branch's body.  Binders
    are not children -- [ELet]'s name, [EFun]'s binders and a branch's
    pattern are not expressions -- so a pass that cares about scope has to
    write those cases itself.  That is the point: a pass that treats a
    sub-position specially now has to say so against a default, instead of
    saying it by being one arm out of twenty-two that nothing can be diffed
    against. *)
val children : expr -> ML (list expr)

(** Rebuild a node with [g] applied to each of its immediate
    sub-expressions -- the children of {!children}, in that order -- and
    everything else, including the node's type and effect, left alone.  A
    branch keeps its pattern and has its guard and body mapped.

    This is the identity traversal that twenty-five passes used to spell out
    by hand; a pass now writes only the cases it has an opinion about and
    falls through to [map_children g x].  Adding an IR constructor is
    therefore one edit rather than twenty-five, and the compiler still checks
    exhaustiveness here. *)
val map_children : (expr -> ML expr) -> expr -> ML expr

(** Visit each of {!children} in order, for effect. *)
val iter_children : (expr -> ML unit) -> expr -> ML unit

(** A left fold over {!children}, in order. *)
val fold_children : #a:Type -> (a -> expr -> ML a) -> a -> expr -> ML a

(** Short-circuiting tests over {!children}. *)
val exists_child : (expr -> ML bool) -> expr -> ML bool
val for_all_children : (expr -> ML bool) -> expr -> ML bool

(** Does [v] occur free in the expression?  Custard's variable names come from
    F* bound variables and so already carry a unique index, but this
    deliberately does not track shadowing: an over-count keeps a binding that
    could have been dropped, which is the safe direction. *)
val occurs : string -> expr -> ML bool

(** Section 99.  [is_pure] answers "may this be *moved*"; this answers "may
    this be *deleted*".  Neither implies the other, so this is a union and not
    a weakening: an effect is a property of a node, so a pure call is
    deletable and the structural test cannot see it, while a read is deletable
    and no effect says so.  A read cannot move across a write to the same
    cell, and it can always go when nothing wants its value, because reading a
    cell that Pulse has established is live does nothing observable.  Nothing
    else changes -- an impure call, a write, an allocation, a loop and an
    abort are as undeletable as they are unmovable.

    Not sound for a read that is *itself* the observable event, a volatile or
    atomic one.  Custard has no such node: those reach a program through
    [@@custard_extern], which is an [EApp] and is never droppable. *)
val is_droppable : expr -> ML bool

(** {1 Printing} *)

(** A string with its quotes, backslashes and control characters escaped, so
    that the result is an injective function of its input.  Section 115: a
    specialization key embeds constants, so a string able to write the key's
    own framing could make two distinct argument lists share one key. *)
val escape_string : string -> ML string

(** A type, as {!program_to_string} prints it. *)
val cty_to_string : cty -> ML string
val program_to_doc : program -> ML FStarC.Pprint.document
val program_to_string : program -> ML string

instance val showable_name     : showable name
instance val showable_eff      : showable eff
instance val showable_cty      : showable cty
instance val showable_constant : showable constant
instance val showable_pat      : showable pat
instance val showable_expr     : showable expr
instance val showable_decl     : showable decl

instance val pp_cty  : pretty cty
instance val pp_expr : pretty expr
instance val pp_decl : pretty decl
