module IfOperators

let (let*) (b:bool) (k:bool -> int) = k (not b)
let result = if* true then 1 else 2
let _ = assert_norm (result == 2)

let annotated (let?) b = if? b as x returns int then 1 else 2
let nested (let!) b c = if! b then (if c then 1 else 2) else 3
let no_else (let!) b = if! b then ()
