module Escapes

let _ = "\\n"
let _ = '\\'

#set-options "--debug '\"'"
#push-options "--debug '\"'"
#pop-options
#reset-options "--debug '\"'"
