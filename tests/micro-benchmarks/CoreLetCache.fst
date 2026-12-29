module CoreLetCache

(* Both [let]s open [x] to the same name: Core's caches must not reuse the
   first body's guard [x == 1] for the second, where [x] is [2]. *)

let id1 (y:int{y == 1}) : unit = ()

[@@expect_failure [19]]
let bad () : unit & unit =
  ((let x : int = 1 in id1 x), (let x : int = 2 in id1 x))

let good () : unit & unit =
  ((let x : int = 1 in id1 x), (let x : int = 1 in id1 x))
