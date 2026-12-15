module CherryReuse
module U32 = FStar.UInt32

(* Heap cell reuse: a cell whose last reference a match consumes is rebuilt
   in place.  Each function runs on unique and on shared input; ASan checks
   that neither path frees or reuses a live cell. *)
let rec map_len (l: list string) : list nat =
  match l with [] -> [] | x :: t -> FStar.String.strlen x :: map_len t

let rec rev_onto (l: list string) (acc: list string) : list string =
  match l with [] -> acc | x :: t -> rev_onto t (x :: acc)

(* Only some paths build a cell; the others free the token. *)
let rec filter_short (l: list string) : list string =
  match l with
  | [] -> []
  | x :: t -> if FStar.String.strlen x < 2 then x :: filter_short t else filter_short t

type tree =
  | Leaf
  | One : string -> tree
  | Node : tree -> string -> tree -> tree

(* Reuse across constructors: a [Node] cell holds a [One], and a [One] cell
   is too small for a [Node], so that one allocates. *)
let rec shrink (t: tree) : tree =
  match t with
  | Leaf -> Leaf
  | One s -> Node Leaf s Leaf
  | Node Leaf s Leaf -> One s
  | Node l s r -> Node (shrink r) s (shrink l)

let rec size (t: tree) : nat =
  match t with Leaf -> 0 | One _ -> 1 | Node l _ r -> size l + 1 + size r

let rec cat (t: tree) : string =
  match t with Leaf -> "" | One s -> s | Node l s r -> cat l ^ s ^ cat r

(* A wildcard field is released on the unique path. *)
let rec tails (l: list string) : list string =
  match l with [] -> [] | _ :: t -> "-" :: tails t

(* The matched cell is still needed at the start of the branch, and dies
   only on one arm of a conditional further in (the shape of
   [FStarC.FlatSet.add]); that arm reuses it. *)
let rec add_new (x: string) (l: list string) : list string =
  match l with
  | [] -> [x]
  | y :: t -> let found = x = y in if found then l else y :: add_new x t

(* A nested pattern: both matched cells are rebuilt in place, the inner one
   reset after the outer one keeps it.  Run with each of them shared. *)
let rot (t: tree) : tree =
  match t with
  | Node (Node a x b) y c -> Node a x (Node b y c)
  | _ -> t

(* The inner cell's wildcard field is released on its unique path. *)
let drop_left (t: tree) : tree =
  match t with
  | Node (Node _ x b) y c -> Node b x (Node Leaf y c)
  | _ -> t

let rec join (l: list string) : string = match l with [] -> "" | x :: t -> x ^ join t

let main () : U32.t =
  let l = ["a"; "bb"; "c"; "ddd"] in
  let n1 = map_len l in                        (* l shared: copies *)
  let r = rev_onto l [] in                     (* l shared *)
  let f = filter_short ["x"; "yy"; "z"] in     (* unique: in place *)
  let n2 = map_len (rev_onto ["p"; "qq"] []) in (* unique *)
  let t = Node (One "a") "b" (Node Leaf "c" (One "d")) in
  let t1 = shrink t in                         (* t shared *)
  let t2 = shrink (shrink t1) in               (* unique *)
  let ts = tails ["u"; "v"] in
  let a1 = add_new "e" l in                    (* l shared *)
  let a2 = add_new "q" (add_new "p" ["m"; "n"]) in (* unique *)
  let a3 = add_new "m" a2 in                   (* found: returned as is *)
  let r1 = rot (Node (Node (One "a") "b" Leaf) "c" (One "d")) in (* unique *)
  let t3 = Node (Node (One "a") "b" (One "c")) "d" (One "e") in
  let r2 = rot t3 in                           (* outer shared *)
  let inner = Node (One "f") "g" (One "h") in
  let r3 = rot (Node inner "i" Leaf) in        (* inner shared *)
  let r4 = drop_left (Node (Node (One "x") "j" (One "k")) "l" Leaf) in (* unique *)
  let r5 = drop_left t3 in                     (* outer shared *)
  let ok =
    join l = "abbcddd" && join r = "dddcbba" && join f = "xz" &&
    (match n1 with [1; 2; 1; 3] -> true | _ -> false) &&
    (match n2 with [2; 1] -> true | _ -> false) &&
    size t1 = 4 && cat t1 = "dcba" && size t2 = 4 && cat t = "abcd" &&
    cat t2 = "dcba" && join ts = "--" &&
    join a1 = "abbcddde" && join a2 = "mnpq" && join a3 = "mnpq" &&
    cat r1 = "abcd" && cat r2 = "abcde" && cat t3 = "abcde" &&
    cat r3 = "fghi" && cat inner = "fgh" && size r3 = 4 &&
    cat r4 = "kjl" && cat r5 = "cbde" in
  if ok then 0ul else 1ul
