module RBMapForAny

friend FStar.RBMap
friend FStar.Class.Ord.Raw

open FStar.Class.Ord.Raw
module M = FStar.RBMap

let no_match () =
  assert_norm (M.for_any (fun _ _ -> false) (M.singleton 42 ()) == false)

let one_match () =
  assert_norm (M.for_any (fun _ matches -> matches)
    (M.from_list [(2, false); (1, true); (3, false)]) == true)
