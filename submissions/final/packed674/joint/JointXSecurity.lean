import JointXMachine
import JointXDecode

namespace Packed674.JointInner.View
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Packed674.Machine Lvm.Nb Lvm6.UnifiedPot
open scoped NNReal Classical
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

/-- The terminal may extract the same signed joint packet in both slots.
    The verifier on the children here is the full recursive dispatch. -/
def Finish (off : Log → Prop) (terminal : XIR) (f : Log → ℝ≥0) (vk : Digest) : Prop :=
  ∀ L c π, L.length ≤ logCap → ¬ off L → ¬ FullBad L → f L < 1 →
    isS π = true → Cert.isB π = true → V.flagB = true → highGuard π = true →
    (Packed674.Front.verify vk c π).runLog L = some true →
    ∃ w, Rel (accV dispatch vk) c w ∧
      (InDomFinal c π L →
        decodeWit (semXIR (extractorInput c π L).toArray terminal
          (initStFinal (extractorInput c π L))).o.toList = some w)

theorem fits {vk c : Digest} {p : Signed} (h : accV dispatch vk c p = true) : SFits p := by
  have heq : (XB.submissionOfB dispatch (EXFinal (accV dispatch)) extXFinal).acc = accV dispatch :=
    acc_eq dispatch _ rfl rfl
  rw [← heq] at h
  exact sFits_of_acc (by decide : qVlvm ≤ qMax) h

theorem sound {off : Log → Prop} (load : LoadBudget off) (terminal : XIR) (vk : Digest)
    {f : Log → ℝ≥0} (law : MaskLaw f) (finish : Finish off terminal f vk) :
    KS (Rel (accV dispatch vk)) (Vwith dispatch vk)
      (E terminal) ((2 : ℝ≥0)⁻¹ ^ 128) qVlvm := by
  refine variable_ks load law ?_ ?_
  · intro H c π
    refine V_queries_le dispatch H ?_ vk c π
    intro k d p hs
    unfold dispatch
    split
    · exact (JointInner.cost H k d p).trans (by decide)
    · have h := Packed674.queries H k d p
      rw [verifier, VTw.VwithS_eq, VTw.VwithT_eq, V_S succinct k d p hs] at h
      exact h
  intro L c π hl ho hμ hacc
  obtain ⟨hf,ht,hi⟩ := joint_small hμ
  have small : InDomFinal c π L → π.size < 2^64 :=
    fun d => lt_of_le_of_lt d.1 (by unfold outCap; decide)
  cases hs : isS π
  · obtain ⟨w, hw, hr⟩ := V_W_runLog dispatch vk c π hs hacc
    refine ⟨w,?_,hr⟩
    rw [E,fallback_eq]
    split
    · next d => rw [witness_den terminal c π L (small d) hs,hw]
    · simp only [hs,Bool.false_and,Bool.false_eq_true,ite_false,combinedE,witness_branch _ _ c π L hs,hw]
  rw [V_S dispatch vk c π hs, dispatch] at hacc
  split at hacc
  · next eq =>
    have hb : Cert.isB π = false := by
      simp only [tag,beq_iff_eq] at eq
      simp [Cert.isB,eq]
    by_cases d : InDomFinal c π L
    · obtain ⟨w,he,hr⟩ := joint_in_domain hf hi hacc d
      have pos : 0 < π.size := by
        unfold verify at hacc
        split at hacc
        · simp [OProg.runLog] at hacc
        next p h => rw [(parsed_pair h).1]; decide
      refine ⟨w,?_,lift_rel hr⟩
      rw [E,ite_eq_left d,inner_den terminal decoder hs hb pos (small d)]
      exact he
    · obtain ⟨w,he,hr⟩ := extract_ok terminal hl hf hi hacc
      exact ⟨w,by simp [E,fallback_eq,d,combinedE,hs,hb,eq,he],lift_rel hr⟩
  rename_i eq
  cases hb : Cert.isB π
  · rw [inner_unchanged vk c π hb,CombinedWire.VScFinal_notB vk c π hb] at hacc
    by_cases d : InDomFinal c π L
    · obtain ⟨w,he,hr⟩ := ordinary_in_domain hf hi hacc d
      have pos := (Inner4Ary.VInner4Fast_guardGate_accept hacc).1
      refine ⟨w,?_,lift_rel hr⟩
      rw [E,ite_eq_left d,inner_den terminal decoder hs hb (by omega) (small d)]
      exact he
    · obtain ⟨w,he,hr⟩ := inner4_branch_extract terminal hl hf hi hs hb hacc
      exact ⟨w,by simp [E,fallback_eq,d,combinedE,hs,hb,eq,he],lift_rel hr⟩
  · unfold succinct at hacc
    rw [ite_eq_left hb] at hacc
    split at hacc
    · next hg =>
      obtain ⟨flag,pos,key,guarded⟩ := hg
      obtain ⟨w,hw,hm⟩ := finish L c π hl ho hf ht hs hb flag guarded (limit_accept L _ _ hacc)
      by_cases d : InDomFinal c π L
      · refine ⟨w,?_,hw⟩
        rw [E,ite_eq_left d,terminal_den _ _ hs hb pos (small d)]
        exact hm d
      · simp only [E,ite_eq_right d,hs,hb,Bool.true_and,ite_true,extractor,hdrKeyFinal,key]
        exact search_spec_acc (fun _ _ hp => fits hp) ⟨w,hw⟩
    · simp [OProg.runLog] at hacc

end Packed674.JointInner.View
