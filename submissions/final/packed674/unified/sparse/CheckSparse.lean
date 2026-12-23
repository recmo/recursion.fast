import RecursionFast.Badge
import PackedBundle0354

open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB
open Packed674 Packed674.Machine Packed674.Machine.Chain

/-- Compare the actual bounded extractor's restored slots and chain targets
with the independently recorded native verifier transcript. -/
def main (args : List String) : IO Unit := do
  let [dir] := args | throw <| IO.userError "expected terminal fixture directory"
  let pi ← IO.FS.readBinFile (dir ++ "/inplace.bin")
  let logical ← IO.FS.readBinFile (dir ++ "/terminal.bin")
  unless sparseRestore pi == logical && sparseCheck pi logical do
    throw <| IO.userError "in-place transport mismatch"
  let file ← IO.FS.readBinFile (dir ++ "/terminal.trace")
  let some front := Front.expand pi | throw <| IO.userError "invalid packed front"
  for i in [6205,6206,6207] do
    if (Front.expand (pi.set! i 255)).isSome then throw <| IO.userError "accepted reserved bits"
  let v := virtual logical front
  let dense := concatBytes ((slots.map (unpack pi)))
  unless front.size = 7224 && dense.size = 18264 && dense == v.extract 0 18264 do
    throw <| IO.userError "dense slot mismatch"
  let mut off := 0
  let mut chain : Array (ByteArray × Digest) := #[]
  for _ in [:file.size / 40] do
    if off = file.size then break
    let n := RFBadge.u64At file off
    unless off+n+40 ≤ file.size do throw <| IO.userError "bad trace length"
    off := off+8
    if n != 16 && n != 69 && n != 261 then
      chain := chain.push (file.extract off (off+n), RFBadge.digestAt file (off+n))
    off := off+n+32
  unless off = file.size && chain.size = 337 && schedule.length = 334 do
    throw <| IO.userError "incorrect chain length"
  for p in [:334] do
    unless Packed674.Machine.Chain.target v p chain[p-1]!.2 == chain[p]!.1 do
      throw <| IO.userError s!"incorrect chain target {p}"
  for k in ([0,1,2] : List (Fin 3)) do
    let seed := chain[seedIndex k]!.1
    let root := rootOffset k
    unless seed.extract (seed.size-40) (seed.size-8) == pi.extract root (root+32) do
      throw <| IO.userError s!"incorrect seed root {k}"
    let sample := sampleOffset k
    unless chain[seedIndex k + 30]!.1.extract 32 128 == pi.extract sample (sample+96) do
      throw <| IO.userError s!"incorrect sample offset {k}"
    unless startAt k = blockIndex k && drawIndex k < chain.size do
      throw <| IO.userError s!"incorrect challenge positions {k}"
  IO.println "Verified 2283 dense slots, 334 chain targets and all three seed roots and sample ranges."
