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
module HasEqChain

(* Twenty parameterized inductives, each with fields built from eqtypes and
   from the previous one. Every declaration has a hasEq soundness condition;
   all of them are discharged syntactically, without SMT queries (see
   [TcInductive.optimized_haseq_fast]). *)

type t0 (a:Type) =
  | C0_0 : x:int -> s:string -> l:list int -> o:option a -> p:(bool & nat) -> t0 a
  | C0_1 : x:int -> s:string -> l:list int -> o:option a -> p:(bool & nat) -> t0 a
  | C0_2 : x:int -> s:string -> l:list int -> o:option a -> p:(bool & nat) -> t0 a
  | C0_3 : x:int -> s:string -> l:list int -> o:option a -> p:(bool & nat) -> t0 a
  | C0_4 : x:int -> s:string -> l:list int -> o:option a -> p:(bool & nat) -> t0 a
  | C0_5 : x:int -> s:string -> l:list int -> o:option a -> p:(bool & nat) -> t0 a

type t1 (a:Type) =
  | C1_0 : x:int -> s:string -> l:list (t0 a) -> o:option a -> p:(bool & nat) -> t1 a
  | C1_1 : x:int -> s:string -> l:list (t0 a) -> o:option a -> p:(bool & nat) -> t1 a
  | C1_2 : x:int -> s:string -> l:list (t0 a) -> o:option a -> p:(bool & nat) -> t1 a
  | C1_3 : x:int -> s:string -> l:list (t0 a) -> o:option a -> p:(bool & nat) -> t1 a
  | C1_4 : x:int -> s:string -> l:list (t0 a) -> o:option a -> p:(bool & nat) -> t1 a
  | C1_5 : x:int -> s:string -> l:list (t0 a) -> o:option a -> p:(bool & nat) -> t1 a

type t2 (a:Type) =
  | C2_0 : x:int -> s:string -> l:list (t1 a) -> o:option a -> p:(bool & nat) -> t2 a
  | C2_1 : x:int -> s:string -> l:list (t1 a) -> o:option a -> p:(bool & nat) -> t2 a
  | C2_2 : x:int -> s:string -> l:list (t1 a) -> o:option a -> p:(bool & nat) -> t2 a
  | C2_3 : x:int -> s:string -> l:list (t1 a) -> o:option a -> p:(bool & nat) -> t2 a
  | C2_4 : x:int -> s:string -> l:list (t1 a) -> o:option a -> p:(bool & nat) -> t2 a
  | C2_5 : x:int -> s:string -> l:list (t1 a) -> o:option a -> p:(bool & nat) -> t2 a

type t3 (a:Type) =
  | C3_0 : x:int -> s:string -> l:list (t2 a) -> o:option a -> p:(bool & nat) -> t3 a
  | C3_1 : x:int -> s:string -> l:list (t2 a) -> o:option a -> p:(bool & nat) -> t3 a
  | C3_2 : x:int -> s:string -> l:list (t2 a) -> o:option a -> p:(bool & nat) -> t3 a
  | C3_3 : x:int -> s:string -> l:list (t2 a) -> o:option a -> p:(bool & nat) -> t3 a
  | C3_4 : x:int -> s:string -> l:list (t2 a) -> o:option a -> p:(bool & nat) -> t3 a
  | C3_5 : x:int -> s:string -> l:list (t2 a) -> o:option a -> p:(bool & nat) -> t3 a

type t4 (a:Type) =
  | C4_0 : x:int -> s:string -> l:list (t3 a) -> o:option a -> p:(bool & nat) -> t4 a
  | C4_1 : x:int -> s:string -> l:list (t3 a) -> o:option a -> p:(bool & nat) -> t4 a
  | C4_2 : x:int -> s:string -> l:list (t3 a) -> o:option a -> p:(bool & nat) -> t4 a
  | C4_3 : x:int -> s:string -> l:list (t3 a) -> o:option a -> p:(bool & nat) -> t4 a
  | C4_4 : x:int -> s:string -> l:list (t3 a) -> o:option a -> p:(bool & nat) -> t4 a
  | C4_5 : x:int -> s:string -> l:list (t3 a) -> o:option a -> p:(bool & nat) -> t4 a

type t5 (a:Type) =
  | C5_0 : x:int -> s:string -> l:list (t4 a) -> o:option a -> p:(bool & nat) -> t5 a
  | C5_1 : x:int -> s:string -> l:list (t4 a) -> o:option a -> p:(bool & nat) -> t5 a
  | C5_2 : x:int -> s:string -> l:list (t4 a) -> o:option a -> p:(bool & nat) -> t5 a
  | C5_3 : x:int -> s:string -> l:list (t4 a) -> o:option a -> p:(bool & nat) -> t5 a
  | C5_4 : x:int -> s:string -> l:list (t4 a) -> o:option a -> p:(bool & nat) -> t5 a
  | C5_5 : x:int -> s:string -> l:list (t4 a) -> o:option a -> p:(bool & nat) -> t5 a

type t6 (a:Type) =
  | C6_0 : x:int -> s:string -> l:list (t5 a) -> o:option a -> p:(bool & nat) -> t6 a
  | C6_1 : x:int -> s:string -> l:list (t5 a) -> o:option a -> p:(bool & nat) -> t6 a
  | C6_2 : x:int -> s:string -> l:list (t5 a) -> o:option a -> p:(bool & nat) -> t6 a
  | C6_3 : x:int -> s:string -> l:list (t5 a) -> o:option a -> p:(bool & nat) -> t6 a
  | C6_4 : x:int -> s:string -> l:list (t5 a) -> o:option a -> p:(bool & nat) -> t6 a
  | C6_5 : x:int -> s:string -> l:list (t5 a) -> o:option a -> p:(bool & nat) -> t6 a

type t7 (a:Type) =
  | C7_0 : x:int -> s:string -> l:list (t6 a) -> o:option a -> p:(bool & nat) -> t7 a
  | C7_1 : x:int -> s:string -> l:list (t6 a) -> o:option a -> p:(bool & nat) -> t7 a
  | C7_2 : x:int -> s:string -> l:list (t6 a) -> o:option a -> p:(bool & nat) -> t7 a
  | C7_3 : x:int -> s:string -> l:list (t6 a) -> o:option a -> p:(bool & nat) -> t7 a
  | C7_4 : x:int -> s:string -> l:list (t6 a) -> o:option a -> p:(bool & nat) -> t7 a
  | C7_5 : x:int -> s:string -> l:list (t6 a) -> o:option a -> p:(bool & nat) -> t7 a

type t8 (a:Type) =
  | C8_0 : x:int -> s:string -> l:list (t7 a) -> o:option a -> p:(bool & nat) -> t8 a
  | C8_1 : x:int -> s:string -> l:list (t7 a) -> o:option a -> p:(bool & nat) -> t8 a
  | C8_2 : x:int -> s:string -> l:list (t7 a) -> o:option a -> p:(bool & nat) -> t8 a
  | C8_3 : x:int -> s:string -> l:list (t7 a) -> o:option a -> p:(bool & nat) -> t8 a
  | C8_4 : x:int -> s:string -> l:list (t7 a) -> o:option a -> p:(bool & nat) -> t8 a
  | C8_5 : x:int -> s:string -> l:list (t7 a) -> o:option a -> p:(bool & nat) -> t8 a

type t9 (a:Type) =
  | C9_0 : x:int -> s:string -> l:list (t8 a) -> o:option a -> p:(bool & nat) -> t9 a
  | C9_1 : x:int -> s:string -> l:list (t8 a) -> o:option a -> p:(bool & nat) -> t9 a
  | C9_2 : x:int -> s:string -> l:list (t8 a) -> o:option a -> p:(bool & nat) -> t9 a
  | C9_3 : x:int -> s:string -> l:list (t8 a) -> o:option a -> p:(bool & nat) -> t9 a
  | C9_4 : x:int -> s:string -> l:list (t8 a) -> o:option a -> p:(bool & nat) -> t9 a
  | C9_5 : x:int -> s:string -> l:list (t8 a) -> o:option a -> p:(bool & nat) -> t9 a

type t10 (a:Type) =
  | C10_0 : x:int -> s:string -> l:list (t9 a) -> o:option a -> p:(bool & nat) -> t10 a
  | C10_1 : x:int -> s:string -> l:list (t9 a) -> o:option a -> p:(bool & nat) -> t10 a
  | C10_2 : x:int -> s:string -> l:list (t9 a) -> o:option a -> p:(bool & nat) -> t10 a
  | C10_3 : x:int -> s:string -> l:list (t9 a) -> o:option a -> p:(bool & nat) -> t10 a
  | C10_4 : x:int -> s:string -> l:list (t9 a) -> o:option a -> p:(bool & nat) -> t10 a
  | C10_5 : x:int -> s:string -> l:list (t9 a) -> o:option a -> p:(bool & nat) -> t10 a

type t11 (a:Type) =
  | C11_0 : x:int -> s:string -> l:list (t10 a) -> o:option a -> p:(bool & nat) -> t11 a
  | C11_1 : x:int -> s:string -> l:list (t10 a) -> o:option a -> p:(bool & nat) -> t11 a
  | C11_2 : x:int -> s:string -> l:list (t10 a) -> o:option a -> p:(bool & nat) -> t11 a
  | C11_3 : x:int -> s:string -> l:list (t10 a) -> o:option a -> p:(bool & nat) -> t11 a
  | C11_4 : x:int -> s:string -> l:list (t10 a) -> o:option a -> p:(bool & nat) -> t11 a
  | C11_5 : x:int -> s:string -> l:list (t10 a) -> o:option a -> p:(bool & nat) -> t11 a

type t12 (a:Type) =
  | C12_0 : x:int -> s:string -> l:list (t11 a) -> o:option a -> p:(bool & nat) -> t12 a
  | C12_1 : x:int -> s:string -> l:list (t11 a) -> o:option a -> p:(bool & nat) -> t12 a
  | C12_2 : x:int -> s:string -> l:list (t11 a) -> o:option a -> p:(bool & nat) -> t12 a
  | C12_3 : x:int -> s:string -> l:list (t11 a) -> o:option a -> p:(bool & nat) -> t12 a
  | C12_4 : x:int -> s:string -> l:list (t11 a) -> o:option a -> p:(bool & nat) -> t12 a
  | C12_5 : x:int -> s:string -> l:list (t11 a) -> o:option a -> p:(bool & nat) -> t12 a

type t13 (a:Type) =
  | C13_0 : x:int -> s:string -> l:list (t12 a) -> o:option a -> p:(bool & nat) -> t13 a
  | C13_1 : x:int -> s:string -> l:list (t12 a) -> o:option a -> p:(bool & nat) -> t13 a
  | C13_2 : x:int -> s:string -> l:list (t12 a) -> o:option a -> p:(bool & nat) -> t13 a
  | C13_3 : x:int -> s:string -> l:list (t12 a) -> o:option a -> p:(bool & nat) -> t13 a
  | C13_4 : x:int -> s:string -> l:list (t12 a) -> o:option a -> p:(bool & nat) -> t13 a
  | C13_5 : x:int -> s:string -> l:list (t12 a) -> o:option a -> p:(bool & nat) -> t13 a

type t14 (a:Type) =
  | C14_0 : x:int -> s:string -> l:list (t13 a) -> o:option a -> p:(bool & nat) -> t14 a
  | C14_1 : x:int -> s:string -> l:list (t13 a) -> o:option a -> p:(bool & nat) -> t14 a
  | C14_2 : x:int -> s:string -> l:list (t13 a) -> o:option a -> p:(bool & nat) -> t14 a
  | C14_3 : x:int -> s:string -> l:list (t13 a) -> o:option a -> p:(bool & nat) -> t14 a
  | C14_4 : x:int -> s:string -> l:list (t13 a) -> o:option a -> p:(bool & nat) -> t14 a
  | C14_5 : x:int -> s:string -> l:list (t13 a) -> o:option a -> p:(bool & nat) -> t14 a

type t15 (a:Type) =
  | C15_0 : x:int -> s:string -> l:list (t14 a) -> o:option a -> p:(bool & nat) -> t15 a
  | C15_1 : x:int -> s:string -> l:list (t14 a) -> o:option a -> p:(bool & nat) -> t15 a
  | C15_2 : x:int -> s:string -> l:list (t14 a) -> o:option a -> p:(bool & nat) -> t15 a
  | C15_3 : x:int -> s:string -> l:list (t14 a) -> o:option a -> p:(bool & nat) -> t15 a
  | C15_4 : x:int -> s:string -> l:list (t14 a) -> o:option a -> p:(bool & nat) -> t15 a
  | C15_5 : x:int -> s:string -> l:list (t14 a) -> o:option a -> p:(bool & nat) -> t15 a

type t16 (a:Type) =
  | C16_0 : x:int -> s:string -> l:list (t15 a) -> o:option a -> p:(bool & nat) -> t16 a
  | C16_1 : x:int -> s:string -> l:list (t15 a) -> o:option a -> p:(bool & nat) -> t16 a
  | C16_2 : x:int -> s:string -> l:list (t15 a) -> o:option a -> p:(bool & nat) -> t16 a
  | C16_3 : x:int -> s:string -> l:list (t15 a) -> o:option a -> p:(bool & nat) -> t16 a
  | C16_4 : x:int -> s:string -> l:list (t15 a) -> o:option a -> p:(bool & nat) -> t16 a
  | C16_5 : x:int -> s:string -> l:list (t15 a) -> o:option a -> p:(bool & nat) -> t16 a

type t17 (a:Type) =
  | C17_0 : x:int -> s:string -> l:list (t16 a) -> o:option a -> p:(bool & nat) -> t17 a
  | C17_1 : x:int -> s:string -> l:list (t16 a) -> o:option a -> p:(bool & nat) -> t17 a
  | C17_2 : x:int -> s:string -> l:list (t16 a) -> o:option a -> p:(bool & nat) -> t17 a
  | C17_3 : x:int -> s:string -> l:list (t16 a) -> o:option a -> p:(bool & nat) -> t17 a
  | C17_4 : x:int -> s:string -> l:list (t16 a) -> o:option a -> p:(bool & nat) -> t17 a
  | C17_5 : x:int -> s:string -> l:list (t16 a) -> o:option a -> p:(bool & nat) -> t17 a

type t18 (a:Type) =
  | C18_0 : x:int -> s:string -> l:list (t17 a) -> o:option a -> p:(bool & nat) -> t18 a
  | C18_1 : x:int -> s:string -> l:list (t17 a) -> o:option a -> p:(bool & nat) -> t18 a
  | C18_2 : x:int -> s:string -> l:list (t17 a) -> o:option a -> p:(bool & nat) -> t18 a
  | C18_3 : x:int -> s:string -> l:list (t17 a) -> o:option a -> p:(bool & nat) -> t18 a
  | C18_4 : x:int -> s:string -> l:list (t17 a) -> o:option a -> p:(bool & nat) -> t18 a
  | C18_5 : x:int -> s:string -> l:list (t17 a) -> o:option a -> p:(bool & nat) -> t18 a

type t19 (a:Type) =
  | C19_0 : x:int -> s:string -> l:list (t18 a) -> o:option a -> p:(bool & nat) -> t19 a
  | C19_1 : x:int -> s:string -> l:list (t18 a) -> o:option a -> p:(bool & nat) -> t19 a
  | C19_2 : x:int -> s:string -> l:list (t18 a) -> o:option a -> p:(bool & nat) -> t19 a
  | C19_3 : x:int -> s:string -> l:list (t18 a) -> o:option a -> p:(bool & nat) -> t19 a
  | C19_4 : x:int -> s:string -> l:list (t18 a) -> o:option a -> p:(bool & nat) -> t19 a
  | C19_5 : x:int -> s:string -> l:list (t18 a) -> o:option a -> p:(bool & nat) -> t19 a
