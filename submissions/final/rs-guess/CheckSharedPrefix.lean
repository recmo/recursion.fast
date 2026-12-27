import SharedFixture
import SharedChain

open RecursionFast Packed674 Packed674.Wire Packed674.Columns14

open Lvm Lvm.T Lvm6 Lvm6.CompactB Machine.Chain Columns14.Reader Recover9
namespace Packed674.Columns14.SharedPrefix

-- Omitting the accumulator would change all these extractor inputs.
theorem accumulator_reads : (fields.take 105).drop 15 = raw 13 90 := by decide +kernel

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
  unless SharedDense.replayPrefix packed == SharedChain.padded expanded front do
    throw (IO.userError "padded scanner input differs")
  unless tapeBytes == virtualPrefix expanded front do throw (IO.userError "extractor prefix differs")
  unless tapeBytes.extract 120 840 == packed.extract 104 824 do
    throw (IO.userError "accumulator differs in extractor prefix")
  let stripped := packed.extract 0 104 ++ packed.extract 824 packed.size
  if (tape stripped).extract 120 840 == tapeBytes.extract 120 840 then
    throw (IO.userError "expected omission to change extractor input")
  IO.println s!"Removing 720 bytes changes the extractor prefix ({packed.size} to {stripped.size})"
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
  let (_, _, pi, tr) ← SharedFixture.load args
  SharedPrefix.check pi tr
