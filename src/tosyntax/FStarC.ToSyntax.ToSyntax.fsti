(*
  Copyright 2008-2014 Nikhil Swamy and Microsoft Research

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
module FStarC.ToSyntax.ToSyntax
open FStarC.Effect

open FStarC
open FStarC.Syntax
open FStarC.Syntax.Syntax
open FStarC.Syntax.Util
open FStarC.Parser
open FStarC.Syntax.DsEnv
open FStarC.Parser.AST
open FStarC.Ident

module S = FStarC.Syntax.Syntax

type extension_tosyntax_decl_t = env -> FStar.Dyn.dyn -> lids:list lident -> Range.t -> ML (list sigelt')
val register_extension_tosyntax (lang_name:string) (cb:extension_tosyntax_decl_t) : ML unit

(* Return a list of wildcard patterns (implicit or explicit as needed)
in order to expand the `..` in `| C .. ->`. *)
val rest_pat_for_lid (env : env) (l : lid) : ML (list pattern)

(* Only called from tactics *)
val desugar_term:            env -> term -> ML S.term

(* Desugar a term, as a top-level definition body if the bool is true.
   Also returns the antiquotations found in it. *)
val desugar_term_maybe_top: bool -> env -> term -> ML (S.term & list (S.bv & S.term))

(* Desugar a computation type, e.g. [Tot t], [ML t] or an effect abbreviation.
   The bool allows promoting a plain type [t] to [Tot t].  Also returns the
   precondition of the computation type. *)
val desugar_comp: Range.t -> bool -> env -> term -> ML (S.comp & S.term)

val desugar_machine_integer: env -> repr:int -> base:FStarC.Const.int_base
                           -> (FStarC.Const.signedness & FStarC.Const.width)
                           -> Range.t -> ML Syntax.term

val parse_attr_with_list : bool -> S.term -> lident -> ML (option (list int & Range.t) & bool)

val get_fail_attr1 : bool -> S.term       -> ML (option (list int & Range.t & bool))
val get_fail_attr  : bool -> list S.term -> ML (option (list int & Range.t & bool))

val ast_modul_to_modul:          AST.modul -> ML (withenv Syntax.modul)
val decls_to_sigelts:            list AST.decl -> ML (withenv sigelts)
val partial_ast_modul_to_modul:  option S.modul -> AST.modul -> ML (withenv Syntax.modul)

val add_partial_modul_to_env: until:Syntax.sigelt
                    -> Syntax.modul
                    -> module_inclusion_info
                    -> ML (withenv unit)
val add_modul_to_env: Syntax.modul
                    -> module_inclusion_info
                    -> ML (withenv unit)
