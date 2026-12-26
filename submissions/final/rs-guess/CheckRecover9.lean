import Recover9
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

open Packed674.Columns14 Packed674.Columns14.Recover9
def main (args : List String) : IO Unit := do
  let dir := args.head!
  let pi ← IO.FS.readBinFile (dir ++ "/inplace.bin")
  let tr ← parseTrace (← IO.FS.readBinFile (dir ++ "/terminal.trace"))
  let tape := Extractor.tape pi
  let mut prev := tr[0]!.2
  let mut v := #[]
  for (q,a) in tr do
    if v.size < 325 && q == Transcript.target tape v.size prev then
      prev := a
      v := v.push a
  unless v.size == 325 do throw (IO.userError "incomplete chain")
  let some (q,tag) := tr.find? (fun x => x.1.size == 1648 && x.1.extract 32 1648 ==
      pi.extract (Input.highOffset 2) (Input.highOffset 2+1616)) | throw (IO.userError "missing commitment")
  let packed := splice pi (Lvm.digestBytes tag) 144
  let some (out,query) := unpack packed v | throw (IO.userError "recovery failed")
  unless packed.size+112 == pi.size && out == pi && query == q && fromLog packed tag tr.toList == some pi do
    throw (IO.userError "round trip mismatch")
  IO.println s!"{pi.size} -> {packed.size}, polynomial, tag lookup and original bytes match"
