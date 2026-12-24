import RecursionFast.Badge
import UnifiedFast

open RecursionFast Packed674.Unified Lvm6 Lvm6.Inner4Ary Lvm6.Inner4Ary.Phases
open Lvm6.Inner4Ary.Whir4Ext (fTyped4Pure ofVF)
open Lvm6.V

-- A standalone check of the node's two-matrix reduction and its folded
-- accumulator. The production transcript includes the preceding phases.
private def typedPhase (h : Packed674.Unified.Header) : OProg Bool :=
  .query ⟨q0Inner4.toArray⟩ fun a =>
    .query (Lvm.digestBytes a ++ transcriptHeader h) fun st =>
      walk4 h.wire shape.levels typedPart2 ⟨headerBytes, ByteArray.empty, st, [], [], []⟩
        fun ns => .ret (decide (ns.off = h.wire.size) &&
          runVF4 (ofVF (VF.bind (fTyped4Pure true (nodeHeader h)) fun result =>
            VF.pure (decide (result.length = 4)))) h.wire ns.acc)

def main (args : List String) : IO Unit := do
  let [dir] := args | throw <| IO.userError "expected typed fixture directory"
  let π ← IO.FS.readBinFile (dir ++ "/typed.bin")
  let some h := Packed674.Unified.parse π | throw <| IO.userError "bad header"
  let file ← IO.FS.readBinFile (dir ++ "/typed.trace")
  let mut off := 0
  let mut events := #[]
  for _ in [:file.size / 40] do
    if off = file.size then break
    let n := RFBadge.u64At file off
    if n > queryCap || off + 40 + n > file.size then throw <| IO.userError "bad query"
    off := off+8
    events := events.push (file.extract off (off+n), RFBadge.digestAt file (off+n))
    off := off+n+32
  unless off == file.size do throw <| IO.userError "trailing bytes"
  let tr := events.toList
  unless (typedPhase h).runSeq tr == some true do throw <| IO.userError "typed reduction failed"
  let bad := { h with wire := π.set! 952 (π.get! 952 ^^^ 1) }
  unless (typedPhase bad).runSeq tr == none do throw <| IO.userError "changed nonce accepted"
  IO.println s!"typed phase accepted, {π.size-headerBytes} bytes, {tr.length-2} queries"
