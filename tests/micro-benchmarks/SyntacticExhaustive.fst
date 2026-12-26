module SyntacticExhaustive

(* Exhaustive pattern matches on ML-style datatypes, and top-level ML
   definitions of clearly inhabited types, need no SMT query. *)

open FStar.All

#set-options "--no_smt"

type tree = | Leaf | Node of tree & int & tree
type r = { a : int; b : list int }

let f (x:tree) : ML int =
  match x with
  | Node (Leaf, _, _) -> 1
  | Node (Node _, _, _) -> 2
  | Leaf -> 3

let g (x y:list int) : ML int =
  match x, y with
  | _, [] -> 1
  | [], _ -> 2
  | _ :: _, _ :: _ -> 3

let h (b:bool) (o:option bool) : ML int =
  match b, o with
  | true, _ -> 1
  | false, Some true -> 2
  | _, None -> 3
  | false, Some false -> 4

let k (x:r) : ML int =
  match x with
  | { b = [] } -> 1
  | { b = _ :: _ } -> 2

let top1 : r = let _ = k ({a=1; b=[]}) in {a = 2; b = []}
let top2 : int & list (option r) = (fun () -> (1, [])) ()
let top3 : unit -> ML tree = (fun () -> fun () -> Leaf) ()

[@@expect_failure [298]]
let f' (x:tree) : ML int =
  match x with
  | Node (Leaf, _, _) -> 1
  | Leaf -> 3

[@@expect_failure [298]]
let g' (x y:list int) : ML int =
  match x, y with
  | _, [] -> 1
  | [], _ -> 2
  | _ :: _, [_] -> 3

[@@expect_failure [298]]
let h' (b:bool) (o:option bool) : ML int =
  match b, o with
  | true, _ -> 1
  | false, Some true -> 2
  | _, None -> 3
