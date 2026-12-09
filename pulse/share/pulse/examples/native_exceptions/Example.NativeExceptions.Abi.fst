module Example.NativeExceptions.Abi
#lang-pulse

(* Runtime regressions for the native calling convention. stt_raises is a
   transparent definition, so F* may unfold it or instantiate a type variable
   at an outcome type; the checker recognizes only the stt_raises head, as the
   computation type C_ST_Exn. Every
   case below verifies, so each must also run as specified: native functions
   return ordinary outcome data, and host exceptions never leave the function
   that raised them. Runtime.test observes each result. *)

open Pulse.Lib.Pervasives
module B = Pulse.Lib.Box
module O = Pulse.Lib.Outcome

// A function that constructs outcome data, given a raising type, is split by
// callers; its constructed Normal value must reach them as a value.
fn constructed_normal_raw ()
  returns v:O.outcome bool int
  ensures O.exit_post (fun (x:int) -> pure (x == 5)) (fun (_:bool) -> pure False) v
{
  O.Normal #bool #int 5
}

let constructed_normal
  : unit -> O.stt_raises bool int emp (fun x -> pure (x == 5)) (fun _ -> pure False)
  = constructed_normal_raw

fn split_constructed ()
  returns x:int
  ensures pure (x == 5)
{
  constructed_normal ()
}

// Likewise a constructed Raised value propagates to a handler.
fn constructed_raised_raw ()
  returns v:O.outcome int unit
  ensures O.exit_post (fun (_:unit) -> pure False) (fun (e:int) -> pure (e == 4)) v
{
  O.Raised #int #unit 4
}

let constructed_raised
  : unit -> O.stt_raises int unit emp (fun _ -> pure False) (fun e -> pure (e == 4))
  = constructed_raised_raw

fn catch_constructed ()
  returns x:int
  ensures pure (x == 4)
{
  try
    returns x:int
    ensures pure (x == 4)
    raises (fun (e:int) -> pure (e == 4))
  { constructed_raised (); 0 }
  catch { e -> { e } }
}

// A native function used where a raw outcome callback is expected.
fn thrower ()
  returns x:int
  ensures pure False
  raises (fun (e:int) -> pure (e == 3))
{
  raise 3
}

fn raw_consumer
  (f: unit -> stt (O.outcome int int) emp
         (fun v -> O.exit_post (fun (_:int) -> pure False) (fun (e:int) -> pure (e == 3)) v))
  returns r:int
  ensures pure (r == 3)
{
  let v = f ();
  match v {
    O.Normal x -> { unreachable () }
    O.Raised e -> { e }
  }
}

fn native_as_raw ()
  returns r:int
  ensures pure (r == 3)
{
  raw_consumer thrower
}

// A raw outcome function used where a native callback is expected.
fn raw_normal ()
  returns v:O.outcome bool int
  ensures O.exit_post (fun (x:int) -> pure (x == 5)) (fun (_:bool) -> pure False) v
{
  O.Normal #bool #int 5
}

fn native_consumer
  (f: unit -> O.stt_raises bool int emp (fun x -> pure (x == 5)) (fun _ -> pure False))
  returns r:int
  ensures pure (r == 5)
{
  f ()
}

fn raw_as_native ()
  returns r:int
  ensures pure (r == 5)
{
  native_consumer raw_normal
}

// A polymorphic intermediary does not split its callback's result: at type
// t = O.outcome int unit, thrower_emp is just a function returning outcome
// data. If the callback's exception unwound through apply, its write would be
// skipped. The caller re-raises the returned Raised value explicitly.
fn apply (#t:Type0) (#post:t -> slprop) (r:B.box int)
  (f: fn (_:unit) returns x:t ensures post x)
  requires B.pts_to r 0
  returns x:t
  ensures B.pts_to r 1 ** post x
{
  let x = f ();
  B.(r := 1);
  x
}

fn thrower_emp ()
  returns x:unit
  ensures pure False
  raises (fun (_:int) -> emp)
{
  raise 3
}

fn polymorphic_intermediary ()
  returns v:int
  ensures pure (v == 1)
{
  let r = B.alloc 0;
  try
    returns u:unit
    ensures B.pts_to r 1
    raises (fun (_:int) -> B.pts_to r 1)
  {
    let o = apply #(O.outcome int unit) r thrower_emp;
    match o {
      O.Normal _ -> { unreachable () }
      O.Raised e -> { raise e }
    }
  }
  catch { _ -> { () } };
  let v = B.(!r);
  B.free r;
  v
}

// Ownership travels with the payload: the handler frees a box raised from a
// callee, so Cherry's sanitizer detects a lost or duplicated payload.
fn raise_box (v:int)
  returns u:unit
  ensures pure False
  raises (fun (b:B.box int) -> B.pts_to b v)
{
  let b = B.alloc v;
  raise b
}

fn owned_payload ()
  returns v:int
  ensures pure (v == 6)
{
  try
    returns v:int
    ensures pure (v == 6)
    raises (fun (b:B.box int) -> B.pts_to b 6)
  { raise_box 6; 0 }
  catch { b -> { let v = B.(!b); B.free b; v } }
}

// Raises from expression positions: the checker hoists each stateful
// subterm, so the raise must still skip everything after it.
fn pick (b:bool)
  returns x:int
  ensures pure (b /\ x == 1)
  raises (fun (e:int) -> pure (not b /\ e == 2))
{
  if b { 1 } else { raise 2 }
}

fn add (x y:int) returns z:int ensures pure (z == x + y) { x + y }

fn hoisted (r:B.box int)
  requires B.pts_to r 0
  returns x:int
  ensures B.pts_to r 0 ** pure (x == 2)
{
  try
    returns x:int
    ensures B.pts_to r 0 ** pure (x == 2)
    raises (fun (e:int) -> B.pts_to r 0 ** pure (e == 2))
  {
    let mut acc = pick true;
    acc := add (pick true) (pick false);
    B.(r := 5);
    !acc
  }
  catch { e -> { e } }
}

divergent fn raise_in_condition (r:B.box int)
  requires B.pts_to r 0
  returns x:int
  ensures B.pts_to r 0 ** pure (x == 2)
{
  try
    returns x:int
    ensures B.pts_to r 0 ** pure (x == 2)
    raises (fun (e:int) -> B.pts_to r 0 ** pure (e == 2))
  {
    while (pick false = 1)
      invariant B.pts_to r 0
    { () };
    B.(r := 5);
    0
  }
  catch { e -> { e } }
}

// A raise in an inner catch clause escapes to the outer try, even when the
// two payload types differ, and the inner protected continuation is skipped.
fn nested_payload_types (r:B.box int)
  requires B.pts_to r 0
  returns x:int
  ensures B.pts_to r 1 ** pure (x == 8)
{
  try
    returns x:int
    ensures B.pts_to r 1 ** pure (x == 8)
    raises (fun (e:int) -> B.pts_to r 1 ** pure (e == 8))
  {
    try
      returns x:int
      ensures B.pts_to r 1 ** pure False
      raises (fun (b:bool) -> B.pts_to r 0 ** pure (b == true))
    { raise true; 0 }
    catch { b -> { B.(r := 1); raise 8 } }
  }
  catch { e -> { e } }
}

// A raise whose payload expression itself raises: the inner raise wins, and
// the outer raise (which would carry 12) never runs.
fn raise_of_raise ()
  returns u:unit
  ensures pure False
  raises (fun (e:int) -> pure (e == 2))
{
  raise (add (pick false) 10)
}

fn catch_raise_of_raise ()
  returns x:int
  ensures pure (x == 2)
{
  try
    returns x:int
    ensures pure (x == 2)
    raises (fun (e:int) -> pure (e == 2))
  { raise_of_raise (); 0 }
  catch { e -> { e } }
}

// A user alias of outcome is ordinary data for both the callee and its
// callers.
type my_outcome = O.outcome int bool

fn aliased ()
  returns v:my_outcome
  ensures pure (v == O.Raised 7)
{
  O.Raised #int #bool 7
}

fn match_aliased ()
  returns x:int
  ensures pure (x == 7)
{
  let v = aliased ();
  match v {
    O.Normal _ -> { unreachable () }
    O.Raised e -> { e }
  }
}

divergent fn test ()
  returns ok:bool
  ensures pure ok
{
  let a = split_constructed ();
  let b = catch_constructed ();
  let c = native_as_raw ();
  let d = raw_as_native ();
  let e = polymorphic_intermediary ();
  let f = owned_payload ();
  let r = B.alloc 0;
  let g = hoisted r;
  let h = raise_in_condition r;
  let i = nested_payload_types r;
  let j = B.(!r);
  let k = catch_raise_of_raise ();
  let l = match_aliased ();
  B.free r;
  (a = 5 && b = 4 && c = 3 && d = 5 && e = 1 && f = 6 &&
   g = 2 && h = 2 && i = 8 && j = 1 && k = 2 && l = 7)
}
