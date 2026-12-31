import Legacy76
import Evidence76

namespace Trial.Entry.Public
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CombinedCert
open Packed674 Packed674.Machine Lvm.Nb Lvm6.UnifiedPot Lvm6.Inner4Ary Lvm6.Inner4Ary.Whir4Ext
open scoped NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 18000

variable (plan : Option Checked) (child code : XIR) (projected : Extract)

def candidate := PublicMachine.submissionOf76 (program plan) (extract plan child code projected)
  (PublicMachine.machine child code)

-- These obligations concern only the two new tags. The fallback and both
-- legacy proof formats are handled below without assumptions about their inputs.
structure Recovery (off : Log → Prop) (price : Log → ℝ≥0) (vk : Digest) : Prop where
  intermediate : ∀ L c pi, L.length ≤ logCap → ¬ off L → ¬ FullBad L →
    price L < 1 → μI_inner4 L < 1 → isS pi = true → Cert.isB pi = false →
    Unified.tag pi = true → (Unified.verify Trial.Replay.replay76 vk c pi).runLog L = some true →
    ∃ w, extract plan child code projected c pi L = some w ∧ Rel (accV (program plan) vk) c w
  terminal : ∀ (t : Checked), plan = some t → ∀ L c pi, L.length ≤ logCap → ¬ off L →
    ¬ FullBad L → price L < 1 → μI_inner4 L < 1 → isS pi = true → Cert.isB pi = true →
    (verify t.val vk c pi).runLog L = some true →
    ∃ w, extract plan child code projected c pi L = some w ∧ Rel (accV (program plan) vk) c w

theorem recovery_log {off : Log → Prop} {price : Log → ℝ≥0} {vk : Digest}
    (recover : Recovery plan child code projected off price vk)
    (L : Log) (c : Digest) (pi : Proof) (hl : L.length ≤ logCap)
    (ho : ¬ off L) (small : joint price L < 1)
    (ok : (Vwith (program plan) vk c pi).runLog L = some true) :
    ∃ w, extract plan child code projected c pi L = some w ∧ Rel (accV (program plan) vk) c w := by
  obtain ⟨clean,budget,inner⟩ := joint_small small
  cases hs : isS pi
  · exact witness plan child code projected vk c pi L hs ok
  cases hb : Cert.isB pi
  · by_cases tag : Unified.tag pi = true
    · rw [V_S _ _ _ _ hs,program,dispatch,ite_eq_right (by simp [hb]),ite_eq_left tag] at ok
      exact recover.intermediate L c pi hl ho clean budget inner hs hb tag ok
    · exact ordinary plan child code projected vk c pi L hl clean inner hs hb tag ok
  · obtain ⟨t,ht,run⟩ := selected hs hb ok
    exact recover.terminal t ht L c pi hl ho clean budget inner hs hb run

-- Conditional assembly lemma. No concrete decoder, loss function or
-- recovery proof is postulated as a global constant.
theorem assemble (hc : PublicMachine.ChildOk child) (ht : PublicMachine.TerminalOk76 code)
    (size : sizeIR code + sizeIR child ≤ 613583)
    (off : Log → Prop) (load : LoadBudget off) (price : Digest → Log → ℝ≥0)
    (law : ∀ vk, Columns14.JointDomain.MaskLaw (price vk))
    (recover : ∀ vk, Recovery plan child code projected off (price vk) vk) :
    CertificateR PublicMachine.declared76 (candidate plan child code projected) := by
  unfold candidate
  let E := extract plan child code projected
  let ext := PublicMachine.machine child code
  have hε : (PublicMachine.submissionOf76 (program plan) E ext).ε = (2 : ℝ≥0)⁻¹ ^ 128 :=
    submissionOf_ε (program plan) E ext
  have hδ : (PublicMachine.submissionOf76 (program plan) E ext).δ = 0 := submissionOf_δ (program plan) E ext
  have run := PublicMachine.computes child code hc ht (outside plan code projected)
  refine ⟨⟨fun vk => ?_, fun vk => ?_, run, ?_⟩, ?_⟩
  · rw [hε,acc_eq (program plan) _ rfl rfl]
    exact Columns14.JointDomain.variable_ks load (law vk)
      (fun H c pi => bound plan vk c pi H) (recovery_log plan child code projected (recover vk))
  · rw [hδ]
    exact fallback_ok plan _ rfl rfl rfl vk
  · refine ⟨by rw [hε]; rfl, by rw [hδ]; exact zero_le, show qVlvm ≤ 2 ^ 16 by decide,
      fun t => ?_, ?_⟩
    · simp only [PublicMachine.submissionOf76, submissionOf, PublicMachine.fuel76, extractorBudget]; omega
    · change (PublicMachine.machine child code).body.size ≤ progCap
      rw [PublicMachine.program_words,progCap]
      omega
  · refine ⟨?_, by simp [PublicMachine.submissionOf76, submissionOf, PublicMachine.declared76], le_rfl, fun t => ⟨le_of_eq ?_, ?_⟩⟩
    · simp only [PublicMachine.submissionOf76, submissionOf, PublicMachine.declared76]; push_cast; norm_num
    · simp [PublicMachine.submissionOf76, submissionOf, PublicMachine.declared76, PublicMachine.fuel76]
    · simp only [PublicMachine.declared76, extractorBudget]; omega

end Trial.Entry.Public
