import SparseFast

namespace Packed674
open RecursionFast Lvm Lvm.T Lvm6 Machine
set_option autoImplicit false

/-- Only the terminal path uses the sparse wire format. The bounded
    extractor receives the original input tape. The logical reader sees
    the restored rows, nonce words and authentication paths. -/
def sparseV : SProg := fun vk c pi =>
  if Cert.isB pi then
    let logical := Chain.sparseRestoreFast pi
    if V.flagB = true ∧ 0 < pi.size ∧ CompactB.hdrKey6BC pi = vk ∧
        sparseCheckFast pi logical = true ∧ isS logical = true ∧ Cert.isB logical = true ∧
        highGuard logical = true then
      limit qVlvm (Front.verify vk c logical)
    else .ret false
  else CombinedWire.VScFinal vk c pi

theorem sparse_unchanged (vk c : Digest) (pi : Proof) (h : Cert.isB pi = false) :
    sparseV vk c pi = CombinedWire.VScFinal vk c pi := by simp [sparseV, h]

theorem sparse_queries (H : ByteArray → Digest) (vk c : Digest) (pi : Proof) :
    ((sparseV vk c pi).queries H).length ≤ qVlvm := by
  unfold sparseV
  split
  · dsimp only
    split
    · exact limit_queries H _ _
    · exact Nat.zero_le _
  · exact CombinedWire.queries_VScFinal H vk c pi

end Packed674
