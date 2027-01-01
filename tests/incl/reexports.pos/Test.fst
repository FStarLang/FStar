module Test

open Library

let x = List.length
let y : int = Api.n

open Other

let z : bool = Api.n

open Library
let w : int = Api.n
