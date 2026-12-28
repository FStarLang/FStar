module CherryMatchGroup

(* The branches of a match that test one component against several
   constructors are grouped by constructor, so that the C compiler can make
   the test a jump table.  A value that no branch of its group matches must
   still reach the branches after the groups. *)

open FStar.All

type t = | A | B | C of string | D of t | E

let say (s:string) : ML unit = FStar.IO.print_string (s ^ "\n")

(* The fallback is small: it is repeated in each group. *)
let same (x y:t) : ML bool =
  match x, y with
  | A, A | B, B -> true
  | C s, C r -> s = r
  | D _, D _ | E, E -> true
  | _ -> false

(* The fallback is not small, and the match is returned. *)
let ret (x y:t) (s:string) : ML string =
  match x, y with
  | A, A -> "AA"
  | B, C r -> "BC" ^ r
  | A, C r -> "AC" ^ r
  | D (C r), B -> "DB" ^ r
  | D A, _ -> "DA"
  | _, E -> "_E" ^ s
  | _ -> "other" ^ s

(* The same, with a result that is used by what follows: an arm must not run
   the fallback after itself. *)
let bound (x y:t) (s:string) : ML string =
  let r =
    match x, y with
    | A, A -> "AA" ^ s
    | B, C r -> "BC" ^ r
    | A, C r -> "AC" ^ r
    | D z, B -> (match z, x with
                | A, D A -> "DAB" ^ s
                | C r, D (C _) -> "DCB" ^ r
                | A, _ | C _, _ -> "never"
                | _ -> "D_B" ^ s)
    | _ -> say "fallback"; "other" ^ s in
  r ^ "."

(* Only effects, in a function that returns nothing. *)
let eff (x y:t) (s:string) : ML unit =
  match x, y with
  | A, A -> say ("AA" ^ s)
  | B, B -> say ("BB" ^ s)
  | A, C r -> say ("AC" ^ r)
  | B, E -> ()
  | _ -> say ("other" ^ s); say "."

(* The last branches do nothing. *)
let quiet (x y:t) : ML unit =
  match x, y with
  | A, A -> say "AA"
  | A, B -> say "AB"
  | B, A -> say "BA"
  | _ -> ()

(* No fallback: the last group is not tested, nor its last branch. *)
let both (x y:option string) : ML string =
  match x, y with
  | None, None -> "none"
  | Some a, None -> a
  | None, Some b -> b
  | Some a, Some b -> a ^ b

(* Constants, one written in two bases. *)
let ints (n m:int) : ML string =
  match n, m with
  | 16, 0 -> "16,0"
  | 2, 0 -> "2,0"
  | 0x10, 1 -> "16,1"
  | 5000000000, 1 -> "big,1"
  | _, 1 -> "_,1"
  | _ -> "other"

let rec iter (f:t -> ML unit) (l:list t) : ML unit =
  match l with
  | [] -> ()
  | x :: l -> f x; iter f l

let main () : ML unit =
  let all = [A; B; C "c"; C "d"; D A; D B; D (C "e"); E] in
  iter (fun x -> iter (fun y ->
    say (string_of_bool (same x y) ^ " " ^ ret x y "!");
    say (bound x y "?");
    eff x y "#";
    quiet x y) all) all;
  say (both None None ^ both (Some "a") None ^ both None (Some "b") ^ both (Some "c") (Some "d"));
  iter (fun _ -> ()) all;
  say (ints 16 0 ^ " " ^ ints 2 0 ^ " " ^ ints 16 1 ^ " " ^ ints 2 1 ^ " " ^
       ints 5000000000 1 ^ " " ^ ints 5000000000 0 ^ " " ^ ints 16 2)
