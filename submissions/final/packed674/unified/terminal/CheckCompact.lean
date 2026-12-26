import SparseVerifier
open Packed674.Machine Packed674.Machine.Chain Lvm6.CompactB
open Packed674.Front

private def requireEq (name : String) (a b : ByteArray) : IO Unit := do
  unless a == b do
    let mut i := 0
    while i < min a.size b.size && a[i]! == b[i]! do i := i+1
    throw <| IO.userError s!"{name} differs at byte {i} (lengths {a.size}, {b.size})"

def main (args : List String) : IO Unit := do
  let [dir] := args | throw <| IO.userError "expected fixture directory"
  let π ← IO.FS.readBinFile (dir ++ "/inplace.bin")
  let expected ← IO.FS.readBinFile (dir ++ "/terminal.bin")
  let trace ← IO.FS.readBinFile (dir ++ "/terminal.trace")
  let wire := sparseRestoreFast π
  unless sparseCheckFast π wire do throw <| IO.userError "invalid sparse proof"
  requireEq "wire" wire expected
  let some f := expand π | throw <| IO.userError "malformed front"
  let tape := concatBytes (slots.map (unpack π))
  let mut pos := 0
  let mut messages := ByteArray.empty
  for i in [0:203] do
    unless pos+40 ≤ trace.size do throw <| IO.userError "short trace"
    let n := extractBitsNat trace (8*pos) 64
    unless pos+40+n ≤ trace.size do throw <| IO.userError "short query"
    let q := trace.extract (pos+8) (pos+8+n)
    if i = 0 then
      requireEq "domain" q ("lvm6/1".toUTF8.push 0)
    else
      requireEq "chain" (q.extract 0 32) (trace.extract (pos-32) pos)
      messages := messages ++ q.extract 32 n
    if i ≥ 197 then
      let scale := i = 202
      unless n = (if scale then 40 else 56) &&
          extractBitsNat trace (8*(pos+24+n)) 64 < (if scale then 1350901668993603 else 2^63) do
        throw <| IO.userError s!"bad batch query {i}"
    pos := pos+40+n
  requireEq "front" (f.extract 0 840 ++ wire.extract packedSize (packedSize+136) ++ f.extract 840 logicalSize) messages
  requireEq "tape" tape (messages ++ wire.extract (packedSize+136) (packedSize+11040))
  unless (expand (π.set! (packedSize-1) 1)).isNone && !(sparseCheckFast (π.extract 0 20319) wire) do
    throw <| IO.userError "accepted noncanonical front or truncated proof"
  IO.println s!"Matched {wire.size} wire bytes, 203 front queries and {tape.size/8} extractor words."
