import UnifiedCodec
import PackedBundle0308
import RecursionFast.Badge

open RecursionFast Lvm Lvm.T Lvm6 Lvm6.V Lvm6.CompactB
open Packed674 Packed674.Unified.Codec

/-- Replay exactly the header, BEEP seed and unary reduction query schedule.
    This checks the wire format only. It does not evaluate the terminal equation. -/
def replayPrefix (pi : ByteArray) : OProg Bool :=
  match expand pi with
  | none => .ret false
  | some front =>
    .query q0Q fun a =>
    .query (Lvm.digestBytes a ++ front.extract 0 840) fun st =>
    ((Wire.seed .first).run.run { pi, st, k := packedSize }).bind fun r =>
      match r.1 with
      | none => .ret false
      | some _ =>
        let ns : NS := ⟨840,r.2.pending,r.2.st,[],[],[],0⟩
        driveN front [] schedule ns fun last =>
          .ret (last.off == front.size && last.buf.isEmpty)

def main (args : List String) : IO Unit := do
  let [dir] := args | throw <| IO.userError "expected native terminal directory"
  let pi ← IO.FS.readBinFile (dir ++ "/terminal.bin")
  let trace ← IO.FS.readBinFile (dir ++ "/terminal.trace")
  let mut off := 0
  let mut tr := #[]
  for _ in [:211] do
    let n := RFBadge.u64At trace off
    off := off + 8
    unless off + n + 32 ≤ trace.size do throw <| IO.userError "short trace"
    tr := tr.push (trace.extract off (off+n), RFBadge.digestAt trace (off+n))
    off := off + n + 32
  unless (replayPrefix pi).runSeq tr.toList == some true do throw <| IO.userError "prefix mismatch"
  for i in [8, 823, 824, 6087, 6208, 6343] do
    let bad := pi.set! i (pi[i]! ^^^ 1)
    if (replayPrefix bad).runSeq tr.toList == some true then throw <| IO.userError s!"mutation at {i}"
  for i in [6205, 6206, 6207] do
    if (expand (pi.set! i 255)).isSome then throw <| IO.userError s!"padding at {i}"
  IO.println "Lean replayed 211 queries and rejected six byte changes and three padding errors."
