module CBoolTypeOCaml

open FStar.All

(* Section 6.6.  The boolean spelling options are direct-C only: any other
   code generator rejects them rather than ignoring them. *)

let main () : ML FStar.Int32.t = if true then 0l else 1l
