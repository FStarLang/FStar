module FStarC.TypeChecker.TermEqAndSimplify
open FStarC.Effect
open FStarC.TypeChecker.Env
open FStarC.Syntax.Syntax

type eq_result =
    | Equal
    | NotEqual
    | Unknown

val residual_effects_compatible (rc1 rc2 : option residual_comp) : bool
val eq_tm (_:env_t) (t1 t2:term) : ML eq_result
val eq_args (_:env_t) (t1 t2:args) : ML eq_result
val eq_comp (_:env_t) (t1 t2:comp) : ML eq_result
val eq_tm_bool (e:env_t) (t1 t2:term) : ML bool
val simplify (debug:bool) (_:env_t) (_:term) : ML term
