module Shadow

module Api = Provider
open Library
let n : int = Api.n
module API = Provider
let b : bool = Api.flag
let again : int = Api.n

open Upper
let mixed : bool = Api.flag
let upper : int = API.n

module Api = Provider
let before : int = Api.flag
let local : bool = let open Library in Api.flag
let after : int = Api.flag
