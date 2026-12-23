import UnifiedDotDirect
import UnifiedInstance
import UnifiedCodec
import PackedBundle0308
import RecursionFast.Badge

open RecursionFast Lvm Lvm.T Lvm6 Lvm6.V Lvm6.CompactB
open Packed674 Packed674.Unified.Codec
open Packed674.Unified.Terminal Lvm6.Subfield32.Fast
def equation (pi : ByteArray) : OProg Bool :=
  match expand pi with
  | none => .ret false
  | some front =>
    .query q0Q fun a =>
    .query (Lvm.digestBytes a ++ front.extract 0 840) fun st =>
    ((Wire.seed .first).run.run { pi, st, k := packedSize }).bind fun r =>
      match r.1 with
      | none => .ret false
      | some initial =>
        let ns : NS := ⟨840,r.2.pending,r.2.st,[],[],[],0⟩
        driveN front [] schedule ns fun last =>
          if last.off != front.size || !last.buf.isEmpty then .ret false
          else
            let x := hdrView P17B (hdrBytesB front)
            match Grid.observedDirect x front last.acc.reverse with
            | none => .ret false
            | some ((target,dot), rest) =>
              if !rest.isEmpty then .ret false else
              Front.finishFactored target dot {r.2 with st := last.st, pending := last.buf} initial

def main (args : List String) : IO Unit := do
  let [dir] := args | throw <| IO.userError "expected native terminal directory"
  let pi ← IO.FS.readBinFile (dir ++ "/terminal.bin")
  let trace ← IO.FS.readBinFile (dir ++ "/terminal.trace")
  let mut off := 0
  let mut tr := #[]
  while off < trace.size do
    let n := RFBadge.u64At trace off
    off := off + 8
    unless off + n + 32 ≤ trace.size do throw <| IO.userError "short trace"
    tr := tr.push (trace.extract off (off+n), RFBadge.digestAt trace (off+n))
    off := off + n + 32
  unless Wire.pathStart == 21736 do throw <| IO.userError "expected unary opening reader"
  IO.println "Checking terminal layout and cached matrix."
  (← IO.getStdout).flush
  unless liveOk do throw <| IO.userError "layout or matrix rejected"
  IO.println "Checking the unary projection and opening equation."
  (← IO.getStdout).flush
  unless (equation pi).runSeq tr.toList == some true do throw <| IO.userError "terminal equation failed"
  IO.println "Terminal equation matched."
