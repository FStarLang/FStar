module SpecHomeMid
open SpecHomeLo

let double (x:int) : int = x + x
let mid (n:nat) (x:int) : int = iter2 double n x + iter shared n x
