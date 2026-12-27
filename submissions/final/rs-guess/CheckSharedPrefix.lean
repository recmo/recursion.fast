import SharedPrefix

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


open Lvm Lvm.T Lvm6 Lvm6.CompactB Machine.Chain Columns14.Reader Recover9
namespace Packed674.Columns14.SharedPrefix

def samplesAt (h : Nat) (π : Proof) (v : Array Digest) : Array Sample := Id.run do
  let mut ss : Array Sample := #[]
  for j in [:6] do
    let idx := 219+5*j
    let ws := (List.range 4).map fun i => valAt v (idx+1+i)
    ss := ss.push ⟨valAt v idx,ws,readE π (h+104+16*j)⟩
  let mut atByte := (Input.highOffset 2 - 1344) - 816
  let mut idx := 254
  for j in [:4] do
    let a := valAt v idx
    let b := valAt v (idx+1)
    ss := ss.mapIdx fun i s => s.step a b (readE π (atByte+64+16*i))
    atByte := atByte + (10+j)*16+8
    if j < 3 then
      let ws := (List.range (3-j)).map fun i => valAt v (idx+3+i)
      ss := ss.push ⟨valAt v (idx+2),ws,readE π atByte⟩
      atByte := atByte+16
    idx := idx+6-j
  return ss



def check (packed : Proof) (tr : Array (ByteArray × Digest)) : IO Unit := do
  let some front := SharedLayout.expand packed | throw (IO.userError "bad front")
  let token := packed.extract SharedReader.omitted (SharedReader.omitted+32)
  let placeholder := token ++ ByteArray.mk (Array.replicate 112 0)
  let some expanded := Trial.decode SharedLayout.packedSize
      (SharedReader.spliceShared packed placeholder 32) | throw (IO.userError "bad nonce table")
  let tapeBytes := tape packed
  unless tapeBytes == virtualPrefix expanded front do throw (IO.userError "extractor prefix differs")
  let mut prev := tr[0]!.2
  let mut v := #[]
  for (q,a) in tr do
    if v.size < SharedLayout.replay.length then
      let span := SharedLayout.replay.getD v.size (0,0)
      let target := if v.isEmpty then V.q0Q else digestBytes prev ++ piece tapeBytes span
      if q == target then
        prev := a
        v := v.push a
  unless v.size = 271 do throw (IO.userError s!"incomplete chain {v.size}")
  let h := Input.highOffset 2 - 1344
  let poly := Array.ofFn fun i : Fin 101 => readE expanded (h+16*i.val)
  let some r := checked (samplesAt 10336 expanded v) poly | throw (IO.userError "recovery failed")
  let block := (List.range 9).foldl (fun b i => b ++ bytesE r[64+i]!) ByteArray.empty
  let original := SharedReader.spliceShared packed block 32
  let query := digestBytes prev ++ original.extract h (h+1616)
  let tag : Digest := Vector.ofFn fun i : Fin 32 => token[i.val]!
  unless tr.contains (query,tag) && locate tag tr.toList == some query do
    throw (IO.userError "tagged query differs")
  IO.println s!"Matched {tapeBytes.size/8} recovered words, {v.size} answers and nine coefficients"

end Packed674.Columns14.SharedPrefix

def main (args : List String) : IO Unit := do
  let dir : System.FilePath := args.headD "."
  let pi ← IO.FS.readBinFile (dir / "terminal.bin")
  let tr ← parseTrace (← IO.FS.readBinFile (dir / "terminal.trace"))
  SharedPrefix.check pi tr
