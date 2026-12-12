module CherryUnitApp
open FStar.All
open FStar.Dyn
module U32 = FStar.UInt32
module L = CherryUnitLib
module M = CherryUnitMid

(* The program linking both CherryUnitLib and CherryUnitMid. *)

let hide (#a:Type) (x:a) : ML a = x

let main () : ML U32.t =
  let e0 = M.msg_len (hide "abcde") in
  let e1 = M.errs_len (hide "ab") in
  let e2 = M.located (hide "xyz") in
  let e3 = try L.fail_list (hide "q") with L.Errs l -> List.length l | e -> raise e in
  let t1 = M.mid_tag (hide 3) in
  let t2 = L.tag_of (hide 4) in
  let i = L.unwrap_int (L.wrap_int (hide 42)) in
  let s = M.unwrap_str (M.wrap_str (hide "hi")) in
  let b = M.unwrap_bool (M.wrap_bool (hide true)) in
  let n = M.count_names (hide "n") in
  let d = M.is_delayed (hide "d") in
  if e0 = 5 && e1 = 3 && e2 = 7 && e3 = 2 && t1 = 7ul && t2 = 7ul && i = 42 &&
     s = "hi" && b && n = 2 && d
  then 0ul else 1ul
