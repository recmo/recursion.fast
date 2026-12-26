import ColumnSubmission
import ColumnChain

open RecursionFast Packed674 Packed674.Wire Packed674.Columns14.Reader

private def parseTrace (raw : ByteArray) : IO (Array (ByteArray × Digest)) := do
  let mut tr := #[]
  let mut i := 0
  while i < raw.size do
    unless i+40 ≤ raw.size do throw (IO.userError "short query header")
    let n := Layer.little raw i 8
    let j := i+8+n
    unless j+32 ≤ raw.size do throw (IO.userError "short answer")
    tr := tr.push (raw.extract (i+8) j, Vector.ofFn fun k : Fin 32 => raw[j+k.val]!)
    i := j+32
  return tr

private def replay (pi : ByteArray) (base : Nat) (tr : Array (ByteArray × Digest))
    (projection : ByteArray) : Bool := Id.run do
  let some wire := Columns14.Wire.decode base pi | return false
  let start : Cursor := { pi := wire, k := base, st := tr[1]!.2, path := base+13768 }
  let some (some initial,c) := (seed .first start).runSeq (tr.extract 2 32).toList | return false
  let front := if base == 0 then 32 else 203
  let cur := if base == 0 then c else { c with st := tr[202]!.2, pending := .empty }
  let prog := opening14 base (readE projection 16) initial cur
  let some (some eq,_) := prog.runSeq (tr.toList.drop front) | return false
  return eq.alphas.size == 12 && bytesE eq.required == projection.extract 0 16

def main (args : List String) : IO Unit := do
  let dir :: opts := args | throw (IO.userError "expected native fixture directory")
  unless opts == [] || opts == ["--full"] || opts == ["--chain"] do throw (IO.userError "unknown argument")
  let full ← System.FilePath.pathExists (dir ++ "/terminal.trace")
  let base := if full then 5800 else 0
  let pi ← IO.FS.readBinFile (dir ++ if full then "/inplace.bin" else "/compact.bin")
  let logical ← IO.FS.readBinFile (dir ++ if full then "/terminal.bin" else "/logical.bin")
  let tr ← parseTrace (← IO.FS.readBinFile (dir ++ if full then "/terminal.trace" else "/opening.trace"))
  let projection ← IO.FS.readBinFile (dir ++ "/projection.bin")
  unless projection.size == 32 && tr.size > 203 && Columns14.Wire.decode base pi == some logical do
    throw (IO.userError "invalid fixture or mismatched transport")
  unless replay pi base tr projection do throw (IO.userError "opening replay failed")
  for off in [0,32,1216,5312,9160,11600,pi.size-base-1] do
    let j := base+off
    if replay (pi.set! j (pi[j]! ^^^ 1)) base tr projection then
      throw (IO.userError s!"accepted mutation at {j}")
  if replay pi base tr (projection.set! 16 (projection[16]! ^^^ 1)) then
    throw (IO.userError "accepted changed target")
  IO.println s!"Matched {logical.size} logical bytes, replayed opening from {tr.size} trace entries, checked the projection and rejected eight mutations."

  if full then
    unless Columns14.Input.restore pi == some logical do
      throw (IO.userError "extractor input slices disagree")
    for k in List.finRange 3 do
      for j in [Columns14.Input.rootOffset k, Columns14.Input.highOffset k] do
        if Columns14.Input.matchesInput pi (logical.set! j (logical[j]! ^^^ 1)) then
          throw (IO.userError s!"accepted mismatched extractor slice at {j}")
    let some header := Front.expand pi | throw (IO.userError "bad header")
    let tape := Columns14.Extractor.tape pi
    let expected := header.extract 0 840 ++ logical.extract 5800 5936 ++
      header.extract 840 header.size ++ logical.extract 5936 16840
    unless Columns14.Extractor.replayPrefix pi == expected do throw (IO.userError "verifier replay prefix mismatch")
    unless tape == expected do throw (IO.userError "extractor tape mismatch")
    IO.println s!"Matched {tape.size/8} recovered extractor words."
    let mut prev := tr[0]!.2
    let mut pos := 0
    for (query,answer) in tr do
      if pos < Columns14.Transcript.schedule.length &&
          query == Columns14.Transcript.target tape pos prev then
        prev := answer
        pos := pos + 1
    unless pos == 325 do throw (IO.userError s!"extractor replay stopped before query {pos}")
    IO.println "Matched all 325 Fiat–Shamir queries in the extractor schedule."
    if opts == ["--chain"] then return
    let vk ← IO.FS.readBinFile (dir ++ "/vk.bin")
    let stmt ← IO.FS.readBinFile (dir ++ "/statement.bin")
    unless vk.size == 32 && stmt.size == 32 do throw (IO.userError "bad public input")
    let key := Lvm.digestAt vk 0
    let claim := Lvm.digestAt stmt 0
    let test := Columns14.verifyWith key claim pi fun x r eq =>
      bytesE (r.outputs x).1 == projection.extract 16 32 && bytesE eq.required == projection.extract 0 16
    unless test.runSeq tr.toList == some true do throw (IO.userError "front replay failed")
    IO.println "Matched the compact front, claim target and opening equation."
    if opts == ["--full"] then
      unless (Columns14.verifyFast14 key claim pi).runSeq tr.toList == some true do
        throw (IO.userError "public projection failed")
      IO.println "Public projection accepted."
