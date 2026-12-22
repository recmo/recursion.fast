import PackedJointExtractCore

namespace Packed674.Machine
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open scoped NNReal Classical
set_option autoImplicit false
set_option maxRecDepth 8000

theorem certificate_of_joint_extraction (extra : Chain.Extras) (off : Log → Prop)
    (additional : Log → ℝ≥0)
    (small : ∀ (G : OProg (Digest × Proof)) (n : Nat), (∀ H, (G.queries H).length ≤ n) → n ≤ logCap →
      prob (fun _ L => off L) G [] ≤ (n : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 141)
    (law : MaskLaw (jointPotential extra additional))
    (opening : ∀ vk, OpeningLaw vk extra off additional)
    (eligible : ∀ vk, Eligibility vk extra) :
    CertificateR XB.declared6B (candidate packedProgram) := by
  exact certificate_of_ks _ packed_resources.1 packed_resources.2 fun vk =>
    mask_ks (load_budget small) _ vk law
      (jointExtract_of_eligible vk extra off additional (opening vk) (eligible vk))

end Packed674.Machine
