module Example.NativeExceptions.NoExtract
#lang-pulse

open Pulse.Lib.Pervasives

// pulse.noextract skips installing an extracted implementation, but must not
// bypass the extraction_error marking of a function with a raises clause.
#push-options "--ext pulse.noextract"
fn blocked ()
  returns x:bool
  ensures pure x
  raises (fun (_:bool) -> is_unreachable)
{
  true
}
#pop-options
