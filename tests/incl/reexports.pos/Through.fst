module Through

open Library
let n : int = Test.y

exception Boom of int
let is_boom (e:exn) = Boom? e
