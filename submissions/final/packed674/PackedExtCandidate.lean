import PackedHistoryPlan
import PackedExtChain
import PackedExtTerminal

namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced RowFold Adaptive.DensePruning PackedTable Table
open scoped NNReal Classical
set_option maxRecDepth 7000

def packedProgram := terminalProgram chainStage

theorem packed_resources : TerminalOk packedProgram ∧ sizeIR packedProgram ≤ 793000 := by
  obtain ⟨sf,hq,sz,cost⟩ := chainStage_static
  exact terminalProgram_ok chainStage sf hq (sz.trans (by decide)) fun t =>
    (cost t).trans (by omega)

abbrev Policies := ∀ u : Assignment keys, Fin (maskLimit u) → Routing u
noncomputable def policies (r : Policies) : Plans :=
  plansOf (fun u i => demands ((r u i).issue i))

theorem certificate_of_routing
    (off : Log → Prop)
    (small : ∀ (G : OProg (Digest × Proof)) (n : Nat), (∀ H, (G.queries H).length ≤ n) → n ≤ logCap →
      prob (fun _ L => off L) G [] ≤ (n : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 141)
    (r : Digest → Policies)
    (recover : ∀ vk, MaskRecovery off packedProgram (policies (r vk)) vk) :
    CertificateR XB.declared6B (candidate packedProgram) := by
  exact certificate_of_ks _ packed_resources.1 packed_resources.2 fun vk =>
    mask_ks (load_budget small) _ vk (Plans.law (policies (r vk))
      (plans_separate (fun u i => demands ((r vk u i).issue i)))) (recover vk).extract

end Packed674.Machine
