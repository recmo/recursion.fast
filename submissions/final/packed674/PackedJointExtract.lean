import PackedJointExtractCertificate
import PackedBEEPGridGood

namespace Packed674.Machine
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open scoped NNReal Classical
set_option autoImplicit false
set_option maxRecDepth 9000

theorem packed_eligible (vk : Digest) (extra : Chain.Extras) : Eligibility vk extra := by
  intro L π c a u paid e paths
  exact paid.eligible e (paid.holds e paths)

theorem jointExtract (vk : Digest) (extra : Chain.Extras)
    (off : Log → Prop) (additional : Log → ℝ≥0) (opening : OpeningLaw vk extra off additional) :
    MaskExtraction (fun L => BadOff L ∨ off L) packedProgram (jointPotential extra additional) vk :=
  jointExtract_of_eligible vk extra off additional opening (packed_eligible vk extra)

theorem jointCertificate (extra : Chain.Extras) (off : Log → Prop) (additional : Log → ℝ≥0)
    (small : ∀ (G : OProg (Digest × Proof)) (n : Nat), (∀ H, (G.queries H).length ≤ n) → n ≤ logCap →
      prob (fun _ L => off L) G [] ≤ (n : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 141)
    (law : MaskLaw (jointPotential extra additional))
    (opening : ∀ vk, OpeningLaw vk extra off additional) :
    CertificateR XB.declared6B (candidate packedProgram) :=
  certificate_of_joint_extraction extra off additional small law opening (fun vk => packed_eligible vk extra)

end Packed674.Machine
