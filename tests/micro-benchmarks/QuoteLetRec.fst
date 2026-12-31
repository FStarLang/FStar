module QuoteLetRec

open FStar.Reflection.V2

[@@expect_failure [19]]
let rec f (n:nat) : r:bool{r == true} = Tv_Var? (inspect_ln (`f))

let rec g (n:nat) : r:bool{r == true} = Tv_FVar? (inspect_ln (`g))
