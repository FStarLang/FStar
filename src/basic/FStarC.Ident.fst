module FStarC.Ident

open FStarC.Range.Type
open FStarC.Class.Show
open FStarC.Class.HasRange
open FStarC.Class.Deq
open FStarC.Class.Ord
open FStarC.Class.PP
open FStarC.Effect
open FStarC.Range
open FStarC.List
module List = FStarC.List
module Util = FStarC.Util
module GS = FStarC.GenSym

[@@ PpxDerivingYoJson; PpxDerivingShow ]
type ident = {idText:string;
              idRange:range}

(* Copied and dropped everywhere: boxed under Cherry, so that doing so
   counts one reference rather than the ten in its fields. *)
[@@ PpxDerivingYoJson; PpxDerivingShow; FStar.Attributes.cherry_boxed ]
type lident = {ns:ipath; //["FStar"; "Basic"]
               ident:ident;    //"lident"
               nsstr:string; // Cached version of the namespace
               str:string; // Cached version of string_of_lid
               hash:FStarC.Hash.hash_code} // Cached hash of str

let mk_ident (text,range) = {idText=text; idRange=range}

let set_id_range r i = { i with idRange=r }

let reserved_prefix = "uu___"

let gen' s r : ML ident =
    let i = GS.next_id() in
    mk_ident (s ^ show i, r)

let gen r : ML ident = gen' reserved_prefix r

let ident_of_lid l = l.ident

let range_of_id (id:ident) = id.idRange
let id_of_text str = mk_ident(str, dummyRange)
let string_of_id (id:ident) = id.idText
let text_of_path path = Util.concat_l "." path
let path_of_text text = String.split ['.'] text
let path_of_ns ns : ML path = List.map string_of_id ns

(* [str] of the lident for the empty path. No other lident has it, since
   [escape_component] only leaves backslashes before a '.' or a backslash. *)
let empty_path_str = "\\"

let path_of_lid lid : ML path =
    if lid.str = empty_path_str then []
    else List.map string_of_id (lid.ns@[lid.ident])
let ns_of_lid lid = lid.ns
let ids_of_lid lid = lid.ns@[lid.ident]
let lid_of_ns_and_id ns id : ML lident =
    let nsstr =
      match ns with
      | [] -> ""
      | [i] -> i.idText
      | _ -> List.map string_of_id ns |> text_of_path in
    (* Right-nested, so that under Cherry neither append grows its left
       operand in place, which would leave [str] with spare capacity. *)
    let str = if nsstr="" then id.idText else nsstr ^ ("." ^ id.idText) in
    {ns=ns;
     ident=id;
     nsstr=nsstr;
     str=str;
     hash=FStarC.Hash.of_string str}

let id_as_lid (id:ident) : ML lident =
  lid_of_ns_and_id [] id

let lid_of_ids ids : ML lident =
    let ns, id = Util.prefix ids in
    lid_of_ns_and_id ns id
let lid_of_str str : ML lident =
    lid_of_ids (List.map id_of_text (Util.split str "."))
let lid_of_path path pos : ML lident =
    let ids = List.map (fun s -> mk_ident(s, pos)) path in
    lid_of_ids ids

let escape_component (s:string) : ML string =
    String.collect (fun c -> if c = '.' || c = '\\'
                             then "\\" ^ String.make 1 c
                             else String.make 1 c) s

let lid_of_name path pos : ML lident =
    let mk ns id str : ML lident =
      { ns; ident=id; nsstr=text_of_path (List.map (fun i -> escape_component (string_of_id i)) ns);
        str; hash=FStarC.Hash.of_string str } in
    match path with
    | [] -> mk [] (mk_ident ("", pos)) empty_path_str
    | _ ->
      let ns, id = Util.prefix (List.map (fun s -> mk_ident (s, pos)) path) in
      mk ns id (text_of_path (List.map escape_component path))

let text_of_lid lid = lid.str
(* The cached hashes tell most distinct lidents apart without looking at
   the strings. *)
let lid_equals l1 l2 = FStarC.Hash.eq_hash l1.hash l2.hash && l1.str = l2.str
let ident_equals id1 id2 = id1.idText = id2.idText
let range_of_lid (lid:lid) = range_of_id lid.ident
let set_lid_range l r = {l with ident={l.ident with idRange=r}}
let lid_add_suffix l s : ML lident =
    let path = path_of_lid l in
    lid_of_path (path@[s]) (range_of_lid l)

let ml_path_of_lid lid : ML string =
    String.concat "_" <| (path_of_ns lid.ns)@[string_of_id lid.ident]

let string_of_lid lid = lid.str

let qual_id lid id : ML lident =
    set_lid_range (lid_of_ids (lid.ns @ [lid.ident;id])) (range_of_id id)

let nsstr (l:lid) : string = l.nsstr

let hash_of_lid (l:lid) : FStarC.Hash.hash_code = l.hash

instance showable_ident = {
  show = string_of_id;
}
instance showable_lident = {
  show = string_of_lid;
}
let pretty_ident = pretty_from_showable
let pretty_lident = pretty_from_showable
instance hasrange_ident = {
  pos = range_of_id;
  setPos = (fun rng id -> { id with idRange = rng });
}
instance hasrange_lident = {
  pos = (fun lid -> Class.HasRange.pos lid.ident);
  setPos = (fun rng id -> { id with ident = setPos rng id.ident });
}
instance deq_ident = {
  (=?) = ident_equals;
}
instance deq_lident = {
  (=?) = lid_equals;
}

instance ord_ident = {
  super = deq_ident;
  cmp = (fun x y -> cmp (string_of_id x) (string_of_id y));
}

instance ord_lident = {
  super = deq_lident;
  cmp = (fun x y -> cmp (string_of_lid x) (string_of_lid y));
}

instance hashable_lident : FStarC.Class.Hashable.hashable lident = {
  hash = hash_of_lid;
}
