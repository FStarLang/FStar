module PrefixOperators

let nested x = ! !x
let single x = !!x
let mixed x = !+ !?x
let indexed x = ! !x.[0]
let negated x = ~ !x
let refs x = ! !{x}
let projected x = ! !{x}.field
let lex x = ! %[x]
