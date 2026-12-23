import RecursionFast.Badge
import UnifiedFast
import UnifiedEmit

open RecursionFast Packed674.Unified

-- This is the unsigned intermediate argument. Signing and final acceptance
-- are separate checks against the service key and the release dispatch.
def main (args : List String) : IO Unit := do
  let [dir] := args | throw <| IO.userError "expected joint fixture directory"
  let pi ← IO.FS.readBinFile (dir ++ "/joint.bin")
  let file ← IO.FS.readBinFile (dir ++ "/joint.trace")
  unless pi.size = 166408 && file.size = 278999 do throw <| IO.userError "incorrect fixture size"
  let some h := Packed674.Unified.parse pi | throw <| IO.userError "bad intermediate header"
  let mut off := 0
  let mut queries : Array (ByteArray × Digest) := #[]
  for expected in lengths do
    let n := RFBadge.u64At file off
    unless expected = n && off+n+40 ≤ file.size do throw <| IO.userError "unexpected query length"
    off := off+8
    queries := queries.push (file.extract off (off+n), RFBadge.digestAt file (off+n))
    off := off+n+32
  let tr := queries.toList
  unless off = file.size && Lvm6.Inner4Ary.Link4.reassemble4 Emit.plan tr == pi do
    throw <| IO.userError "reassembly failed"
  let alter := fun (i : Nat) => pi.set! i (pi.get! i ^^^ 1)
  let badKey := readDigestAt (alter 72) 72
  for (key, c, wire) in [(h.vk, nodeStmt h.A h.B, pi), (badKey, h.A, pi),
      (h.vk, h.B, alter 8), (h.vk, h.A, alter 920), (h.vk, h.A, alter 952)] do
    if (verifier key c wire).runSeq tr == some true then
      throw <| IO.userError "accepted mutated input or unrelated statement"
  unless (verifier h.vk h.B pi).runSeq (tr.drop 1) == none do
    throw <| IO.userError "accepted truncated trace"
  unless (verify (replay fun _ _ => true) h.vk h.A pi).runSeq tr == some true do
    throw <| IO.userError "raw transcript walk failed"
  IO.println "Reassembly, transcript walk and malformed-input checks passed."
  for c in [h.A,h.B] do
    unless (verifier h.vk c pi).runSeq tr == some true do
      throw <| IO.userError "unified verification failed"
  IO.println s!"Both statements accepted the same {pi.size} bytes and {tr.length} queries."
