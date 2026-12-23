import JointDispatch
import PackedBundle0363

namespace Packed674.JointInner
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Packed674.Machine Lvm.Nb Lvm6.UnifiedPot
open scoped NNReal Classical
set_option autoImplicit false
set_option maxRecDepth 9000

noncomputable def combinedE (terminal : XIR) (c : Digest) (π : Proof) (L : Log) : Option Wit :=
  if isS π && tag π then extract terminal c π L
  else extractor terminal (accV succinct) c π L

theorem combined_ks {off : Log → Prop} (load : LoadBudget off) (terminal : XIR) (vk : Digest)
    {f : Log → ℝ≥0} (law : MaskLaw f) (finish : MaskExtraction off terminal f vk) :
    KS (Rel (accV dispatch vk)) (Vwith dispatch vk)
      (combinedE terminal) ((2 : ℝ≥0)⁻¹ ^ 128) qVlvm := by
  refine variable_ks load law ?_ ?_
  · intro H c π
    refine V_queries_le dispatch H ?_ vk c π
    intro k d p hs
    unfold dispatch
    split
    · exact (cost H k d p).trans (by decide)
    · have h := Packed674.queries H k d p
      rw [verifier, VTw.VwithS_eq, VTw.VwithT_eq, V_S succinct k d p hs] at h
      exact h
  intro L c π hl ho hμ hacc
  obtain ⟨hf,ht,hi⟩ := joint_small hμ
  cases hs : isS π
  · obtain ⟨w, hw, hr⟩ := V_W_runLog dispatch vk c π hs hacc
    exact ⟨w, by simp only [combinedE, hs, Bool.false_and, Bool.false_eq_true, ite_false,
      witness_branch _ _ c π L hs, hw], hr⟩
  rw [V_S dispatch vk c π hs, dispatch] at hacc
  unfold combinedE
  simp only [hs, Bool.true_and]
  split at hacc
  · next eq =>
      rw [ite_eq_left eq]
      obtain ⟨w,he,hr⟩ := extract_ok terminal hl hf hi hacc
      exact ⟨w, he, lift_rel hr⟩
  rename_i eq
  rw [ite_eq_right eq]
  suffices ∃ w, extractor terminal (accV succinct) c π L = some w ∧ Rel (accV succinct vk) c w by
    obtain ⟨w,he,hr⟩ := this
    exact ⟨w,he,lift_rel hr⟩
  cases hb : Cert.isB π
  · rw [inner_unchanged vk c π hb,CombinedWire.VScFinal_notB vk c π hb] at hacc
    exact inner4_branch_extract terminal hl hf hi hs hb hacc
  · unfold succinct at hacc
    rw [ite_eq_left hb] at hacc
    split at hacc
    · next hg =>
      obtain ⟨flag,pos,key,guarded⟩ := hg
      obtain ⟨w,hw,hm⟩ := finish L c π hl ho hf ht hs hb flag guarded (limit_accept L _ _ hacc)
      by_cases hd : InDomFinal c π L
      · refine ⟨w,?_,hw⟩
        rw [extractor,ite_eq_left hs,ite_eq_left hd,
          terminal_den _ _ hs hb pos (lt_of_le_of_lt hd.1 (by unfold outCap; decide))]
        exact hm hd
      · rw [extractor,ite_eq_left hs,ite_eq_right hd,hdrKeyFinal,ite_eq_left hb,key]
        exact search_spec_acc (fun _ _ hp => sFits_accV_final hp) ⟨w,hw⟩
    · simp [OProg.runLog] at hacc

theorem recursive_secure (vk : Digest) :
    KS (Rel (accV dispatch vk)) (Vwith dispatch vk)
      (combinedE packedProgram) ((2 : ℝ≥0)⁻¹ ^ 128) qVlvm :=
  combined_ks (load_budget Binding.small) _ vk
    (jointLaw Binding.extra Binding.retro Binding.retro_law)
    (jointExtract vk Binding.extra Packed674.Late.Bad (bindingCost Binding.retro) (Binding.opening vk))

theorem recursive_complete (S : Submission) (hV : S.V = Vwith dispatch) (hq : S.qV = qVlvm)
    (hP : S.P = fun _ _ w => .ret (WitnessSending.encodeF w)) (vk : Digest) :
    CompleteWithError (Rel (S.acc vk)) (S.P vk) (S.V vk) 0 :=
  Lvm.T.complete dispatch S hV hq hP vk

end Packed674.JointInner
