import PackedExtLimitCost

namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced RowFold Adaptive.DensePruning
open Lvm6.Balanced.PackedTable
open scoped NNReal Classical
set_option maxRecDepth 6000

theorem certificate_of_chain (chain : XIR) (safe : SafeStage chain) (quiet : hasOut chain = false)
    (size : sizeIR chain ≤ 216475) (steps : ∀ t, cost chain t ≤ 257899999959749 + 299*t)
    (off : Log → Prop)
    (small : ∀ (G : OProg (Digest × Proof)) (n : Nat), (∀ H, (G.queries H).length ≤ n) → n ≤ logCap →
      prob (fun _ L => off L) G [] ≤ (n : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 141)
    (p : Digest → Plans) (sep : ∀ vk u i, Future.Separate (p vk u i))
    (recover : ∀ vk, MaskRecovery off (terminalProgram chain) (p vk) vk) :
    CertificateR XB.declared6B (candidate (terminalProgram chain)) := by
  obtain ⟨ok,size⟩ := terminalProgram_ok chain safe quiet size steps
  exact certificate_of_ks _ ok size fun vk =>
    mask_ks (load_budget small) _ vk (Plans.law (p vk) (sep vk)) (recover vk).extract

end Packed674.Machine
