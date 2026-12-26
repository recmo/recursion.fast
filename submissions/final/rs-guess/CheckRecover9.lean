import TrialReader
import RecursionFast.Badge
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
namespace Packed674.Columns14.Trial
open Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Machine.Chain
set_option maxRecDepth 8192
def spans : List Span := initialSpans ++ frontSpans ++ [(6984,56)] ++
  four 7040 ++ bridge 7856 2 3840 ++ four 11912 ++ bridge 12728 2 3072 ++ four 16016

theorem lengths : spans.length = 325 := by decide +kernel
theorem aligned : spans.all (fun m => decide (validSpan m)) := by decide +kernel

def target (v : Proof) (p : Nat) (st : Digest) :=
  if p = 0 then V.q0Q else digestBytes st ++ piece v (spans.getD p (0,0))

private def checkRecovery (label : String) (packed : Proof)
    (tr : Array (ByteArray × Digest)) : IO Proof := do
  unless tr.size ≥ 326 do throw (IO.userError "short trial trace")
  let some front := Front.expand packed | throw (IO.userError "bad front")
  let some expanded := decode Front.packedSize (splice packed (ByteArray.mk (Array.replicate 144 0)) 32)
    | throw (IO.userError "bad nonce table")
  let tape := virtualPrefix expanded front
  let mut prev := tr[0]!.2
  let mut v := #[]
  for (q,a) in tr do
    if v.size < 325 && q == target tape v.size prev then
      prev := a
      v := v.push a
  unless v.size == 325 do throw (IO.userError s!"incomplete chain {v.size}")
  let some (out,query) := unpackWith (decode Front.packedSize) 11680 packed v
    | throw (IO.userError "recovery failed")
  let tag : Digest := Vector.ofFn fun i : Fin 32 => packed[Recover9.omitted+i.val]!
  unless packed.size+112 == out.size && tr.contains (query,tag) &&
      fromLog packed tag tr.toList == some out do
    throw (IO.userError "solver and log disagree")
  IO.println s!"{label} reconstructed {packed.size} bytes"
  let some logical := decode Front.packedSize out | throw (IO.userError "bad wire layout")
  return logical

def checkTrial (dir : String) : IO Unit := do
  let packed ← IO.FS.readBinFile (dir ++ "/inplace.bin")
  let tr ← parseTrace (← IO.FS.readBinFile (dir ++ "/terminal.trace"))
  discard <| checkRecovery dir packed tr

/-- Verify the signed compressed argument in order, then cross-check log recovery. -/
def checkSigned (key file statements : String) : IO Unit := do
  let some vk := RFBadge.parseHex32 (← IO.FS.readFile key) | throw (IO.userError "invalid key")
  let some proof := RFBadge.parseSigned (← IO.FS.readBinFile file)
    | throw (IO.userError "invalid signed file")
  unless SigOkF vk (traceDigestF proof.tr) proof.σ do
    throw (IO.userError "trace signature rejected")
  IO.println s!"signed trace of {proof.tr.length} queries"
  let data ← IO.FS.readBinFile statements
  unless data.size ≥ 32 && data.size % 32 == 0 do throw (IO.userError "bad statements")
  let stmt := Lvm.digestAt data (data.size - 32)
  unless (verify vk stmt proof.π).runSeq proof.tr == some true do
    throw (IO.userError "trial verifier rejected the argument")
  let _ ← checkRecovery file proof.π proof.tr.toArray
  IO.println "Compact front, shortened opening, all Merkle paths and public projection accepted."

end Packed674.Columns14.Trial

def main (args : List String) : IO Unit := do
  if let ["--signed-joint", key, file, statements] := args then
    return ← Trial.checkSigned key file statements
  if args.head! == "--joint" then
    for dir in args.tail do Trial.checkTrial dir
    return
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
