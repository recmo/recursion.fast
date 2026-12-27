import MBPDispatch
import RecursionFast.Badge

/- Experimental timing executable. This projection has no certificate. -/
open Packed674.Columns14 RecursionFast

def timingEntry (check : Bool) : Submission :=
  { Packed674.Columns14.submission with V := Lvm6.VTw.VwithS (PrivateEntry.matrixDispatch check) }

def main (args : List String) : IO UInt32 :=
  match args with
  | "--compare" :: rest => RFBadge.main (timingEntry true) rest
  | _ => RFBadge.main (timingEntry false) args
