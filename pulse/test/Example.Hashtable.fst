module Example.Hashtable
open Pulse
open Pulse.Lib.HashTable
open Pulse.Class.Hashable
#lang-pulse

let hash_key (x: SizeT.t) : SizeT.t = x

instance hashable_key : hashable SizeT.t = { hash = hash_key }

type data = { left: bool; right: bool }

fn insert_lookup_and_replace ()
{
  let h = alloc #SizeT.t #data 100sz;
  let h, _ = insert h 1sz { left = true; right = false };
  let h, found = lookup h 1sz;
  match found {
    Some i -> {
      let h, _ = replace h i 1sz { left = false; right = true } (magic ());
      dealloc h
    }
    None -> {
      dealloc h
    }
  }
}
