import ChildJoint76
import ExtractChild76Spec
import ExtractChild76Sound
import ExtractChild76Ok
import Certificate76
import ExtractOpening76Choice

namespace Trial.Entry.Public
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CombinedCert
open Packed674 Packed674.Machine Lvm.Nb Lvm6.UnifiedPot Lvm6.Inner4Ary Lvm6.Inner4Ary.Whir4Ext
open scoped NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 18000

variable (plan : Option Checked) (code : XIR) (projected : Extract)

open Opening76Domain

noncomputable local instance : ChildForest76.CheckedSpec :=
  ⟨ExtractChild76.program_spec, ExtractChild76.program_noGrind⟩

-- The intermediate verifier and its decoder are fixed. Only terminal
-- extraction on the public layout remains a premise.
structure LiveRecovery (e : Events) (vk : Digest) : Prop where
  terminal : ∀ (t : Checked), plan = some t → ∀ L c pi, L.length ≤ logCap → ¬ BadOff L →
    ¬ FullBad L → μI_inner4 L < 1 →
    (L ≠ [] → Many e L) → isS pi = true → Cert.isB pi = true →
    Columns14.PublicPrefix.layout vk c (pi.extract 0 (pi.size-59)) = true →
    (verify t.val vk c pi).runLog L = some true →
    ∃ w, extract plan ExtractChild76.decoder code projected c pi L = some w ∧ Rel (accV (program plan) vk) c w

theorem live_recovery_log {e : Events} {vk : Digest}
    (recover : LiveRecovery plan code projected e vk)
    (L : Log) (c : Digest) (pi : Proof) (hl : L.length ≤ logCap)
    (ho : ¬ BadOff L) (clean : ¬FullBad L) (inner : μI_inner4 L < 1)
    (small : ChildForest76.jointPotential L < 1)
    (live : L ≠ [] → Many e L)
    (ok : (Vwith (program plan) vk c pi).runLog L = some true) :
    ∃ w, extract plan ExtractChild76.decoder code projected c pi L = some w ∧ Rel (accV (program plan) vk) c w := by
  cases hs : isS pi
  · exact witness plan ExtractChild76.decoder code projected vk c pi L hs ok
  cases hb : Cert.isB pi
  · by_cases tag : Unified.tag pi = true
    · rw [V_S _ _ _ _ hs,program,dispatch,ite_eq_right (by simp [hb]),ite_eq_left tag] at ok
      obtain ⟨h,_,_,_,_,_,_,accepted⟩ := child_header ok
      obtain ⟨_,_,_,_,_,_,guard,_⟩ := ExtractChild76.align_run h L accepted
      exact child_sound hs hb tag ok clean
        (ChildForest76.recovery_at guard (not_fullBad4_of_not_fullBad clean) small vk pi)
    · exact ordinary plan ExtractChild76.decoder code projected vk c pi L hl clean inner hs hb tag ok
  · obtain ⟨t,ht,layout,run⟩ := selected_layout hs hb ok
    exact recover.terminal t ht L c pi hl ho clean inner live hs hb layout run

-- The terminal budget includes the 135784 statements of the child decoder.
theorem assemble_live (ht : PublicMachine.TerminalOk76 code)
    (size : sizeIR code ≤ 477799)
    (price : ListPrice) (events : Digest → Events)
    (recover : ∀ vk, LiveRecovery plan code projected (events vk) vk) :
    CertificateR PublicMachine.declared76 (candidate plan ExtractChild76.decoder code projected) := by
  unfold candidate
  let E := extract plan ExtractChild76.decoder code projected
  let ext := PublicMachine.machine ExtractChild76.decoder code
  have hε : (PublicMachine.submissionOf76 (program plan) E ext).ε = (2 : ℝ≥0)⁻¹ ^ 128 :=
    submissionOf_ε (program plan) E ext
  have hδ : (PublicMachine.submissionOf76 (program plan) E ext).δ = 0 := submissionOf_δ (program plan) E ext
  have run := PublicMachine.computes ExtractChild76.decoder code ExtractChild76.child_ok ht (outside plan code projected)
  refine ⟨⟨fun vk => ?_, fun vk => ?_, run, ?_⟩, ?_⟩
  · rw [hε,acc_eq (program plan) _ rfl rfl]
    exact Opening76Domain.secure_both price (events vk)
      (fun H c pi => bound plan vk c pi H) (live_recovery_log plan code projected (recover vk))
  · rw [hδ]
    exact fallback_ok plan _ rfl rfl rfl vk
  · refine ⟨by rw [hε]; rfl, by rw [hδ]; exact zero_le, show qVlvm ≤ 2 ^ 16 by decide,
      fun t => ?_, ?_⟩
    · simp only [PublicMachine.submissionOf76, submissionOf, PublicMachine.fuel76, extractorBudget]; omega
    · change (PublicMachine.machine ExtractChild76.decoder code).body.size ≤ progCap
      rw [PublicMachine.program_words,progCap,ExtractChild76.size]
      omega
  · refine ⟨?_, by simp [PublicMachine.submissionOf76, submissionOf, PublicMachine.declared76], le_rfl, fun t => ⟨le_of_eq ?_, ?_⟩⟩
    · simp only [PublicMachine.submissionOf76, submissionOf, PublicMachine.declared76]; push_cast; norm_num
    · simp [PublicMachine.submissionOf76, submissionOf, PublicMachine.declared76, PublicMachine.fuel76]
    · simp only [PublicMachine.declared76, extractorBudget]; omega

end Trial.Entry.Public
