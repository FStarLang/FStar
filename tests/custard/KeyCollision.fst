module KeyCollision
open FStar.All
open FStar.IO
open FStar.Reflection.V2

(* Section 115.  A specialization key is a string, and a [string] argument
   marked [@@@monomorphize] puts its *value* into that string -- unescaped.
   So the key of [combine "a" "b\"#1=\"c"] and the key of
   [combine "a\"#1=\"b" "c"] were the same text, the second request hit the
   first one's cache entry, and one of the two calls got the other's
   implementation.  Escaping the constant is what keeps the key injective.

   The two strings below are the same characters split differently, which is
   exactly the collision; if it comes back, both lines print the same. *)
let combine ([@@@monomorphize] a:string) ([@@@monomorphize] b:string)
            (suffix:string) : string =
  a ^ "|" ^ b ^ suffix

(* The same collision through a free variable, whose [ppname] went into the
   key unescaped: both [head_uniq] calls below keyed as [(%p#1 %r#7 %s#5)]. *)
inline_for_extraction let nv (s:string) (i:nat) : term =
  pack_ln (Tv_Var (pack_namedv { uniq = i; sort = FStar.Sealed.seal (`());
                                 ppname = FStar.Sealed.seal s }))
inline_for_extraction let app (a b:term) : term = pack_ln (Tv_App a (b, Q_Explicit))

let head_uniq ([@@@monomorphize] t:term) : int =
  match inspect_ln t with
  | Tv_App hd _ ->
    (match inspect_ln hd with Tv_Var v -> (inspect_namedv v).uniq | _ -> -1)
  | _ -> -1

let main () : ML unit =
  print_string (combine "a" "b\"#1=\"c" "\n");
  print_string (combine "a\"#1=\"b" "c" "\n");
  print_string (string_of_int (head_uniq (app (nv "p" 1) (nv "r#7 %s" 5))) ^ "\n");
  print_string (string_of_int (head_uniq (app (nv "p#1 %r" 7) (nv "s" 5))) ^ "\n")
