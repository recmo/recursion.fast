import Solution
import RecursionFast.Badge

open RecursionFast

/-- Offline diagnostic for the unsigned fixture. This checks V on its exact trace.
    Authentication of a final signed file is a separate badge test. -/
def main (args : List String) : IO Unit := do
  let [dir, stream] := args | throw <| IO.userError "expected sparse fixture and signed stream"
  let some vk := RFBadge.parseHex32 (← IO.FS.readFile (stream ++ "/vk.hex")).trimAscii.toString
    | throw <| IO.userError "invalid key"
  let stmts ← IO.FS.readBinFile (stream ++ "/statements")
  unless stmts.size ≥ 64 && stmts.size % 32 == 0 do throw <| IO.userError "invalid statements"
  let f := RFBadge.digestAt stmts (stmts.size - 32)
  let a := RFBadge.digestAt stmts (stmts.size - 64)
  let pi ← IO.FS.readBinFile (dir ++ "/inplace.bin")
  let bytes ← IO.FS.readBinFile (dir ++ "/terminal.trace")
  let mut off := 0
  let mut entries := #[]
  while off < bytes.size do
    unless off + 8 ≤ bytes.size do throw <| IO.userError "short length"
    let n := RFBadge.u64At bytes off
    off := off + 8
    unless n ≤ queryCap && off + n + 32 ≤ bytes.size do throw <| IO.userError "invalid query"
    entries := entries.push (bytes.extract off (off+n), RFBadge.digestAt bytes (off+n))
    off := off + n + 32
  let S := Challenge.submission
  unless entries.size ≤ S.qV do throw <| IO.userError "too many queries"
  IO.println s!"Replaying {entries.size} queries on {pi.size} physical bytes."
  (← IO.getStdout).flush
  let tr := entries.toList
  for i in [:3] do
    let start ← IO.monoNanosNow
    -- Read again outside the measured interval on later iterations to
    -- avoid sharing a computed result across all three calls.
    let wire ← if i == 0 then pure pi else IO.FS.readBinFile (dir ++ "/inplace.bin")
    let ready ← IO.monoNanosNow
    unless (S.V vk f wire).runSeq tr == some true do throw <| IO.userError "terminal replay failed"
    let stop ← IO.monoNanosNow
    IO.println s!"runSeq {i+1}: {stop-ready} ns (input read {ready-start} ns)"
    (← IO.getStdout).flush
  if (S.V vk a pi).runSeq tr == some true then throw <| IO.userError "accepted parent input"
  if (S.V vk f pi).runSeq tr.dropLast == some true then throw <| IO.userError "accepted short trace"
  IO.println "Accepted F and rejected A and the truncated trace."
