module SMTNameClash

/// [a'] and [a_] both escape to [SMTNameClash.a_], so [a_] gets a counter
/// suffix ([varops.mk_unique] in [SMTEncoding.Env]). That suffix made it
/// [SMTNameClash.a___104], the name [a___104] already had.

let a___104 : int = 3
let a' : int = 1
let a_ : int = 2

[@@expect_failure [19]]
let wrong () = assert (a___104 + a_ == 4)

let right () = assert (a___104 + a_ == 5)
