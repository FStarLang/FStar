(* OCaml port of BenchQSort.fst.  UInt32 values are ints, masked after each
   operation that can leave 32 bits.  OCaml's arrays are mutable, so this
   swaps in place, and the array is allocated at its size and filled. *)

let m32 a = a land 0xFFFFFFFF

let bad_rand seed = m32 (seed * 1664525 + 1013904223)

let mk_random n seed =
  let a = Array.make n 0 in
  let seed = ref seed in
  for i = 0 to n - 1 do
    a.(i) <- !seed lsr 1;
    seed := bad_rand !seed
  done;
  a

let swap (a : int array) i j =
  let vi = a.(i) in
  let vj = a.(j) in
  a.(i) <- vj;
  a.(j) <- vi

let rec partition_aux hi pivot a i j =
  if j < hi then
    if a.(j) < pivot then (swap a i j; partition_aux hi pivot a (i + 1) (j + 1))
    else partition_aux hi pivot a i (j + 1)
  else (swap a i hi; i)

let partition a lo hi =
  let mid = (lo + hi) / 2 in
  if a.(mid) < a.(lo) then swap a lo mid;
  if a.(hi) < a.(lo) then swap a lo hi;
  if a.(mid) < a.(hi) then swap a mid hi;
  partition_aux hi a.(hi) a lo lo

let rec qsort_aux lo hi a =
  if lo < hi then
    let mid = partition a lo hi in
    if mid < hi then (qsort_aux lo mid a; qsort_aux (mid + 1) hi a)

let qsort a = if Array.length a > 0 then qsort_aux 0 (Array.length a - 1) a

let rec sorted a i =
  if i + 1 >= Array.length a then true
  else not (a.(i + 1) < a.(i)) && sorted a (i + 1)

let rec sizes n i seed acc =
  if i >= n then acc
  else
    let a = mk_random i seed in
    qsort a;
    if Array.length a = 0 then sizes n (i + 1) (m32 (seed + 1)) acc
    else if sorted a 0 then
      sizes n (i + 1) (m32 (seed + 1)) (m32 (acc * 31 + a.(Array.length a / 2)))
    else 0

let rec reps r n k acc =
  if r = 0 then acc else reps (r - 1) n (m32 (k + 1)) (m32 (acc * 31 + sizes n 0 k 0))

let () = if reps 150 400 0 0 <> 2538356074 then exit 1
