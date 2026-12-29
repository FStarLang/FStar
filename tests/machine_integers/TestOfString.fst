module TestOfString

open FStar.All
open FStar.IO

module U8 = FStar.UInt8

(* U8.of_string must not return a U8.t outside [0, 255] *)
let show (s:string) : ML unit =
  let r = try_with (fun () -> U8.to_string (U8.of_string s))
                   (fun _ -> "rejected") in
  print_string (s ^ ": " ^ r ^ "\n")

let main () =
  show "255";
  show "256";
  show "-1";
  0

let _ = main ()
