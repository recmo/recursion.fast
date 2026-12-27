import SharedReader

open RecursionFast Packed674 Packed674.Wire Packed674.Columns14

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


def main (args : List String) : IO Unit := do
  let dir : System.FilePath := args.headD "."
  let pi ← IO.FS.readBinFile (dir / "terminal.bin")
  let vk := Lvm.digestAt (← IO.FS.readBinFile (dir / "vk.bin")) 0
  let stmt := Lvm.digestAt (← IO.FS.readBinFile (dir / "statement.bin")) 0
  let tr ← parseTrace (← IO.FS.readBinFile (dir / "terminal.trace"))
  let check := fun p => (SharedReader.verify vk stmt p).runSeq tr.toList == some true
  unless check pi do throw (IO.userError "shared reader rejected native proof")
  for i in [8,824,SharedLayout.dataEnd,SharedLayout.packedSize-1,SharedReader.omitted,pi.size-1] do
    if check (pi.set! i (pi[i]! ^^^ 128)) then throw (IO.userError s!"accepted mutation at {i}")
  unless (SharedReader.verify vk stmt pi).runSeq tr.toList.tail != some true do
    throw (IO.userError "accepted shortened trace")
  IO.println s!"Shared reader accepted {pi.size} bytes, {tr.size} queries and rejected mutations"
