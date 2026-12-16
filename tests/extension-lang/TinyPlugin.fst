(* This is a tiny toy language extension for F*.
  It's deliberately different from F* syntax -- we want to be able to test top level module declarations.
  We want to test inter-module dependencies, so we have a simple expression language with qualified identifiers
  and integer literals.

  Grammar:

    DECL ::=
      | "module:" QID
      | "let:" ID ":" EXPR
      | "comment:" ...

    EXPR ::=
      | QID | INTLIT

  It is extracted with --codegen Plugin, so it is a plugin of whichever kind
  the compiler loads: OCaml, or Cherry C.
*)
module TinyPlugin

open FStarC
open FStarC.Effect
module I    = FStarC.Ident
module FPA  = FStarC.Parser.AST
module FPAU = FStarC.Parser.AST.Util
module BU   = FStarC.Util

let take_prefix (prefix: string) (s: string) : ML (option string) =
  if BU.starts_with s prefix
  then Some (BU.substring_from s (String.length prefix))
  else None

let err (str: string) (r: Range.t) : either FPAU.error_message (list FPA.decl) =
  Inl { FPAU.message = []; FPAU.range = r }

let parse_let (contents: string) (r: Range.t) : ML (either FPAU.error_message (list FPA.decl)) =
  match BU.split contents ":" with
  | [id_str; expr_str] ->
    let id = I.mk_ident (id_str, r) in
    let tm =
      match BU.safe_int_of_string expr_str with
      | Some n -> FPA.mk_term (FPA.Const (Const.Const_int (n, Const.Dec))) r FPA.Expr
      | None -> FPA.mk_term (FPA.Var (I.lid_of_str expr_str)) r FPA.Expr
    in
    let pat = FPA.mk_pattern (FPA.PatVar (id, None, [])) r in
    Inr [FPA.mk_decl (FPA.TopLevelLet (FPA.NoLetQualifier, [pat, tm])) r []]
  | _ -> err "bad let" r

let parse_line (contents: string) (r: Range.t) : ML (either FPAU.error_message (list FPA.decl)) =
  match take_prefix "module:" contents with
  | Some mod_name ->
    Inr [FPA.mk_decl (FPA.TopLevelModule (I.lid_of_str mod_name)) r []]
  | None ->
    match take_prefix "let:" contents with
    | Some rest -> parse_let rest r
    | None ->
      match take_prefix "comment:" contents with
      | Some _ -> Inr []
      | None ->
        if contents = "" then Inr []
        else err "bad decl" r

let parse_tiny_decls (contents: string) (r: Range.t) : ML (either FPAU.error_message (list FPA.decl)) =
  let rec go (acc: list FPA.decl) (ls: list string) : ML (either FPAU.error_message (list FPA.decl)) =
    match ls with
    | [] -> Inr acc
    | l :: ls ->
      match parse_line l r with
      | Inl e -> Inl e
      | Inr decls -> go (List.append acc decls) ls
  in
  go [] (BU.split contents "\n")

let parse_tiny : FPAU.extension_lang_parser = FPAU.mk_extension_lang_parser parse_tiny_decls

let _ = FPAU.register_extension_lang_parser "tiny" parse_tiny
