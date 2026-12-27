import LoweredDispatch
import RecursionFast.Badge

/- Development executable for a per-module native cache.
   LoweredDispatch checks equality with the challenge on every input. -/
open Packed674.Columns14 RecursionFast

def timingEntry : Submission :=
  { Packed674.Columns14.submission with V := Lvm6.VTw.VwithS PrivateEntry.loweredDispatch }

def main (args : List String) : IO UInt32 := RFBadge.main timingEntry args
