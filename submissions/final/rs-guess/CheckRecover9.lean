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
def slots : List (Nat × Nat × Nat) :=
  [(32, 0, 22),
   (184, 22, 9),
   (352, 31, 24),
   (552, 55, 24),
   (768, 268, 24),
   (1000, 107, 22),
   (1104, 129, 17),
   (1208, 146, 28),
   (5056, 174, 11),
   (5224, 185, 18),
   (5424, 203, 18),
   (5640, 221, 18),
   (5872, 239, 17),
   (5976, 256, 12),
   (6080, 79, 28),
   (9160, 292, 12),
   (9328, 304, 12),
   (9528, 316, 13),
   (9744, 329, 13),
   (9976, 342, 13),
   (11600, 355, 29)]

theorem slots_fit : slots.all Columns14.Wire.fits14 = true := by decide +kernel

def decode (base : Nat) (π : Proof) : Option Proof := do
  guard (base + 13768 ≤ π.size)
  let mut out := π
  let mut spill := ByteArray.emptyWithCapacity 600
  for (p,b,n) in slots do
    let atByte := base+p
    spill := spill ++ π.extract atByte (atByte+8)
    let w := putLE64 (Columns14.Wire.readNonce π (base+1440) b n)
    out := w.copySlice 0 out atByte 8
  let zeros := ByteArray.mk (Array.replicate 32 0)
  for j in [:15] do
    let pos := base+1440+256*j
    let used := min 32 (48-32*j)
    spill := spill ++ π.extract (pos+used) (pos+32)
    out := zeros.copySlice 0 out pos 32
  return out ++ spill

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

/-- Check the signature on the trace and the recovery path. Full argument
acceptance still requires the 15/12/9 verifier. -/
def checkSigned (key file statements : String) : IO Unit := do
  let some vk := RFBadge.parseHex32 (← IO.FS.readFile key) | throw (IO.userError "invalid key")
  let some proof := RFBadge.parseSigned (← IO.FS.readBinFile file)
    | throw (IO.userError "invalid signed file")
  unless SigOkF vk (traceDigestF proof.tr) proof.σ do
    throw (IO.userError "trace signature rejected")
  IO.println s!"signed trace of {proof.tr.length} queries"
  let logical ← checkRecovery file proof.π proof.tr.toArray
  let data ← IO.FS.readBinFile statements
  unless data.size ≥ 32 && data.size % 32 == 0 do throw (IO.userError "bad statements")
  let stmt := Lvm.digestAt data (data.size - 32)
  unless (verify vk stmt logical).runSeq proof.tr == some true do
    throw (IO.userError "trial verifier rejected the argument")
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
