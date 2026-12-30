module CustardPluginTest
open FStar.Tactics.V2
open CustardPlugin

(* [norm [primops]] and nothing else: the definitions are irreducible, so
   the only thing that can reduce them is the native step the loaded plugin
   registered. *)

let _ = assert (CustardPlugin.f 1 == 124)
          by (norm [primops]; trefl ())

let _ = assert (CustardPlugin.flip (CustardPlugin.A 3) == CustardPlugin.C 3 "")
          by (norm [primops]; trefl ())

let _ = assert (CustardPlugin.flip (CustardPlugin.B (3, true)) == CustardPlugin.B (-3, false))
          by (norm [primops]; trefl ())

let _ = assert (CustardPlugin.fr ({ a = 3; b = true }) == ({ a = -3; b = true } <: CustardPlugin.record))
          by (norm [primops]; trefl ())

let _ = assert (CustardPlugin.pid 3 == 3)
          by (norm [primops]; trefl ())

let _ = assert (CustardPlugin.psnd 3 true == true)
          by (norm [primops]; trefl ())

let _ = assert (CustardPlugin.pcount "x" 5 == 12)
          by (norm [primops]; trefl ())

let _ = assert (CustardPlugin.pswap 3 true == (true, 3))
          by (norm [primops]; trefl ())

(* A [@@plugin] in a module nothing else refers to: it registers only because
   CustardPluginAux is a --custard_entry of its own. *)
let _ = assert (CustardPluginAux.aux 3 == 300)
          by (norm [primops]; trefl ())

(* The Tac short-circuit plugins: irreducible, so only the native code can run
   them, and each case pins down which operand decides the result. *)
let _ = assert True by (
  guard (CustardPlugin.sc_right true true (`unit));
  guard (CustardPlugin.sc_right false false (`int));
  guard (not (CustardPlugin.sc_right false false (`unit)));
  guard (not (CustardPlugin.sc_right false true (`int)));
  guard (CustardPlugin.sc_left (`unit) false);
  guard (not (CustardPlugin.sc_left (`unit) true));
  guard (not (CustardPlugin.sc_left (`int) false)))

let _ = assert (CustardPlugin.qual_of_bqual BQ_TcArg == Q_Implicit)
          by (norm [primops]; trefl ())

let _ = assert (CustardPlugin.qual_of_bqual (BQ_Meta (`unit)) == Q_Implicit)
          by (norm [primops]; trefl ())

let _ = assert (CustardPlugin.qual_of_bqual BQ_Equality == Q_Explicit)
          by (norm [primops]; trefl ())

(* Two quotations are only equal if they agree on positions as well, so both
   sides refer to the same ones. *)
let q_unit : term = `unit
let q_int : term = `int

let _ = assert (CustardPlugin.meta_of_term q_unit == BQ_Meta q_unit)
          by (norm [primops; delta_only [`%q_unit]]; trefl ())

let _ = assert (CustardPlugin.decreases_of q_unit q_int == DECREASES (Decreases_wf q_unit q_int))
          by (norm [primops; delta_only [`%q_unit; `%q_int]]; trefl ())
