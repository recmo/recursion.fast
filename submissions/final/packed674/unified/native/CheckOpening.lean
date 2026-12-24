import RecursionFast.Badge
import UnifiedFast
import UnifiedEmit

open RecursionFast Packed674.Unified Lvm6 Lvm6.V Lvm6.Inner4Ary Lvm6.Inner4Ary.Phases
open Lvm6.Inner4Ary.Whir4Ext (ofVF)

-- Only the test fixture uses fixed claims. The production arithmetic
-- decision must reject the skipped reduction messages.
private def slice (high : Bool) (x : Nat) : SliceF :=
  ⟨List.replicate 21 0 ++ [if high then 1 else 0],
    (List.range 64).map fun i => if x.testBit i then 1 else 0⟩

private def count : Item4 → Nat
 | .E n | .K n | .D n => n
 | .G _ => 2
 | _ => 0

private def testProgram : VF Bool :=
  VF.bind commitF fun cs => fun π tr =>
    let t := slice true (128*117+1)
    let s := slice false 1
    let ys := cs ++ List.replicate 12 (pcF (t.pt,Lvm.FE2.ofK (Lvm.FK.ofUInt64 14977))) ++
      List.replicate 36 (pcF (s.pt,1))
    let phases := shape.treePart ++ spongePartD8 12 ++ typedPart2
    VF.bind (batchFJoint [t,s] ys) openingF π (tr.drop (phases.map count).sum)

def main (args : List String) : IO Unit := do
  let [path] := args | throw <| IO.userError "expected fixture path"
  let file ← IO.FS.readBinFile path
  unless file.size = 166408 + 278999 do throw <| IO.userError "incorrect fixture size"
  let pi := file.extract 0 166408
  let mut off := 166408
  let mut queries : Array (ByteArray × Digest) := #[]
  for expected in lengths do
    let n := RFBadge.u64At file off
    unless expected = n do throw <| IO.userError "unexpected query length"
    off := off + 8
    queries := queries.push (file.extract off (off+n), RFBadge.digestAt file (off+n))
    off := off+n+32
  let tr := queries.toList
  unless off = file.size && Lvm6.Inner4Ary.Link4.reassemble4 Emit.plan tr == pi do
    throw <| IO.userError "reassembly failed"
  let walk := verify (replay fun h ev => runVF4 (ofVF testProgram) h.wire ev)
  let vk := readDigestAt pi 72
  for c in [readDigestAt pi 8,readDigestAt pi 40] do
    unless (verify (replay fun _ _ => true) vk c pi).runSeq tr == some true do
      throw <| IO.userError "raw walk failed"
    unless (walk vk c pi).runSeq tr == some true do
      throw <| IO.userError "opening or walk failed"
    unless (verifier vk c pi).runSeq tr == some false do
      throw <| IO.userError "synthetic reductions passed arithmetic"
  IO.println "Both statements passed the shared opening. Synthetic reductions were rejected."
