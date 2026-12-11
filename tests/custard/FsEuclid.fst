module FsEuclid

/// FStarLang/FStar#4982.  [/] and [%] on [Prims.int] are Euclidean, and
/// [System.Numerics.BigInteger]'s round toward zero, so the F# support library
/// has to adjust them.  Every check states its own answer, since the F# leg
/// does not diff what the program prints.

open FStar.All

let check (name : string) (actual : int) (expect : int) : ML unit =
  if actual = expect
  then FStar.IO.print_string (name ^ " = " ^ string_of_int actual ^ "\n")
  else failwith (name ^ ": expected " ^ string_of_int expect ^ ", got " ^ string_of_int actual)

let a : int = 17
let b : int = 5
let c : int = -17
let d : int = -5

let wrap (i : int) (n : pos) : r:nat{r < n} = i % n

let main () : ML unit =
  check "17 / 5" (a / b) 3;
  check "17 % 5" (a % b) 2;
  check "-17 / 5" (c / b) (-4);
  check "-17 % 5" (c % b) 3;
  check "17 / -5" (a / d) (-3);
  check "17 % -5" (a % d) 2;
  check "-17 / -5" (c / d) 4;
  check "-17 % -5" (c % d) 3;
  check "-15 / -5" ((c + 2) / d) 3;
  check "-15 % 5" ((c + 2) % b) 0;
  check "wrap (-7) 3" (wrap (-7) 3) 2;
  check "to_uint_t 8 (-1)" (FStar.UInt.to_uint_t 8 (-1)) 255
