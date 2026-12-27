import SharedFixture

/- Experimental 16-byte header omission. Restore the exact previous wire
   representation before transcript reconstruction, keeping the checked
   verifier and all its oracle queries unchanged. -/
namespace Packed674.Columns14.RecoverClaim
open RecursionFast Lvm Lvm6.V

def value (pt : List FE2) : FE2 :=
  let s := pt.getD 0 0
  let p := TwinRuns.paired (pt.drop 1)
  (1 + s) * p.1 + s * p.2

theorem restored_passes (pt : List FE2) :
    fAccProgBothPair TwinRuns.paired (pt, value pt) = VF.pure () := by
  funext pi tr
  simp [fAccProgBothPair, VF.guard, value]

/-- The packed header removes the first 16 bytes of the logical header.
    Its point begins at offset 104 and the last 16 bytes begin at 808. -/
def restore (short : Proof) : Option Proof := do
  guard (short.size ≥ 808)
  let point := (List.range 44).map fun i => readE short (104 + 16*i)
  return short.extract 0 808 ++ bytesE (value point) ++ short.extract 808 short.size

def shorten (pi : Proof) := pi.extract 0 808 ++ pi.extract 824 pi.size

end Packed674.Columns14.RecoverClaim

open Packed674.Columns14

def main (args : List String) : IO Unit := do
  let (vk, stmt, pi, tr) ← SharedFixture.load args
  let short := RecoverClaim.shorten pi
  let some restored := RecoverClaim.restore short | throw (IO.userError "missing header")
  unless short.size + 16 == pi.size && restored == pi do
    throw (IO.userError "claim reconstruction mismatch")
  unless (SharedReader.verify vk stmt restored).runSeq tr.toList == some true do
    throw (IO.userError "trace rejected")
  IO.println s!"{pi.size} -> {short.size}, original bytes and all {tr.size} queries matched"
