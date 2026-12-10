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

(** Type monomorphization (section 5.0). *)
module FStarC.Custard.Monomorphize

open FStarC.Effect
open FStarC.Custard.Syntax

(** [run prog] replaces every polymorphic type declaration by one declaration
    per instantiation appearing in [prog], renaming constructors with their
    owner's suffix.  The result has no [dt_params] and no [TVar].

    Only meaningful once rule 4 of section 3.1 has monomorphized the
    *functions* (that is, under [--custard_monomorphize_types]); a surviving
    [TVar] in a function signature has no instantiation to key on and is
    passed through untouched.

    [seeds] are the instantiations linked units made (section 116): key,
    polymorphic declaration, arguments and name.  One found there reuses its
    name, no new one may take that name, and a type that already names such
    a clone -- in an imported signature -- is read as the instantiation it
    stands for.  The second component of the result is every instantiation
    this run made, in the same form, for this run's own unit interface.
    [reserved] are names the linked units gave declarations, which a clone
    here must not take.  [imported] are the linked units' declarations this run refers to: never
    rewritten, but read for the field types of their constructors. *)
val run : seeds:list (string & name & list cty & name) -> reserved:list name -> imported:list decl -> program -> ML (program & list (string & name & list cty & name))

(* Section 5.0.2.  Refuse, on Cherry, a type [run] instantiated at a type
   variable whose layout is not just that of its one field. *)
val check_tvar_clones : list (name & type_info) -> ML unit
