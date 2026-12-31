module LocalNamespace
#lang-pulse
open Pulse.Lib.Pervasives

fn local_open ()
{
  open Test;
  Namespace.test ()
}
