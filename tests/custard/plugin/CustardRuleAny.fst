module CustardRuleAny

(* Section 94.5.  A rule's [EAny] bound by a [let] is a declaration with no
   initializer, as a Pulse cell filled with [EAny] already was.  It used to be
   [T x = (T){0};], which C++ rejects for an aggregate whose first member does
   not convert from [int] -- a CUDA matrix fragment of [__half] under
   [__CUDA_NO_HALF_CONVERSIONS__], as every PyTorch extension build has it.

   Extracted and compiled; not run, since [emit] reads the arbitrary value. *)

module U32 = FStar.UInt32

type pair = { fst : U32.t; snd : U32.t }

assume val any (#a:Type0) (u:unit) : a

let main () : FStar.All.ML unit =
  let p : pair = any () in
  let n : U32.t = any () in
  CustardRuleTest.emit p;
  CustardRuleTest.emit n
