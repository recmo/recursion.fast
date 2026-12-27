import PrivateTrace

namespace Packed674.Columns14.Internal
open RecursionFast Lvm Lvm.T Lvm6 Lvm6.V Lvm6.CompactB Lvm6.Subfield32.Fast
open Machine
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000
attribute [local irreducible] expand afterSeed trialVerifyWith unpackHeader Trial.decode spliceShared

def unpack (vk stmt : Digest) (pi : Proof) :=
  let p := unpackHeader vk stmt pi
  let tag := p.extract omitted (omitted+32)
  Trial.decode packedSize (spliceShared p (tag ++ ByteArray.mk (Array.replicate 112 0)) 32)

theorem physical_tag (vk stmt : Digest) (pi : Proof)
    (room : omitted+32 ≤ (unpackHeader vk stmt pi).size) :
    PolyLog.tokenAt+32 ≤ pi.size ∧
    (unpackHeader vk stmt pi).extract omitted (omitted+32) =
      pi.extract PolyLog.tokenAt (PolyLog.tokenAt+32) := by
  have off : omitted = PolyLog.tokenAt+96 := by decide
  have lo : 8 ≤ PolyLog.tokenAt := by decide
  have sz : (unpackHeader vk stmt pi).size ≤ pi.size+96 := by
    simp only [unpackHeader,ByteArray.size_append,ByteArray.size_extract,digest_size]
    omega
  have fits : PolyLog.tokenAt+32 ≤ pi.size := by omega
  refine ⟨fits,?_⟩
  have suff := (pieces vk stmt pi (by omega)).2.2.2
  have p := congrArg (fun a : Proof => a.extract (PolyLog.tokenAt-8) (PolyLog.tokenAt+32-8)) suff
  rw [ByteArray.extract_extract,ByteArray.extract_extract] at p
  convert p using 2 <;> omega

theorem unpacked {L : Log} {vk c : Digest} {pi : Proof}
    (h : (verify vk c pi).runLog L = some true) :
    PolyLog.tokenAt+32 ≤ pi.size ∧ ∃ logical, unpack vk c pi = some logical ∧
      (trialVerifyWith (pi.extract PolyLog.tokenAt (PolyLog.tokenAt+32)) vk c logical).runLog L =
        some true := by
  unfold verify at h
  dsimp only at h
  split at h
  · cases h
  next room =>
    obtain ⟨fits,eq⟩ := physical_tag vk c pi (le_of_not_gt room)
    split at h
    · cases h
    next logical he =>
      refine ⟨fits,logical,he,?_⟩
      rw [← eq]
      exact limit_accept _ _ _ h

end Packed674.Columns14.Internal
