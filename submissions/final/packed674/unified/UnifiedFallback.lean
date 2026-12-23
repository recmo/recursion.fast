import UnifiedLegacy

namespace Packed674.Unified
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Packed674.Machine Lvm.Nb Lvm6.UnifiedPot
open Lvm6.Inner4Ary.Whir4Ext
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

/-- Out-of-domain search uses the authenticated header of each proof format.
    Only the terminal branch can require the extended acceptance predicate. -/
def legacy (terminal : XIR) (c : Digest) (π : Proof) (L : Log) : Option Wit :=
  if isS π then
    if JointInner.tag π then
      match JointInner.parse π with
      | none => none
      | some p => extractor terminal (accV succinct) c (if c = p.a then p.left else p.right) L
    else if Cert.isB π then search (accV dispatch) (hdrKeyFinal π) c
    else extractor terminal (accV succinct) c π L
  else WitnessSending.decode π

theorem sound (S : Submission) (hv : S.V = Vwith dispatch) (hq : S.qV = qVlvm)
    {off : Log → Prop} (load : LoadBudget off) (terminal : XIR) (vk : Digest)
    {f : Log → ℝ≥0} (law : MaskLaw (FiatShamir.combined f)) (finish : Finish off terminal f vk) :
    KS (Rel (S.acc vk)) (S.V vk)
      (Machine.E terminal (Machine.outside (legacy terminal))) ((2 : ℝ≥0)⁻¹ ^ 128) qVlvm := by
  refine security_of_fallback S hv hq terminal (legacy terminal) vk load law ?_
  intro L c π hl ho hf ht hi old hacc
  rw [hv] at hacc
  rw [acc_eq dispatch S hv hq]
  have small : InDomFinal c π L → π.size < 2^64 :=
    fun d => lt_of_le_of_lt d.1 (by unfold outCap; decide)
  have no : (isS π && tag π) ≠ true := by simpa only [Ne,Bool.and_eq_true] using old
  simp only [Machine.E,Machine.outside,ite_eq_right no]
  cases hs : isS π
  · obtain ⟨w, hw, hr⟩ := V_W_runLog dispatch vk c π hs hacc
    refine ⟨w,?_,hr⟩
    split
    · next d => rw [Machine.witness_den terminal c π L (small d) hs,hw]
    · simp [legacy,hs,hw]
  have untag : tag π ≠ true := fun h => old ⟨hs,h⟩
  rw [V_S dispatch vk c π hs,dispatch,ite_eq_right untag,JointInner.dispatch] at hacc
  split at hacc
  · next eq =>
    have hb : Cert.isB π = false := by
      simp only [JointInner.tag,beq_iff_eq] at eq
      simp [Cert.isB,eq]
    by_cases d : InDomFinal c π L
    · have pos : 0 < π.size := by
        unfold JointInner.verify at hacc
        split at hacc
        · simp [OProg.runLog] at hacc
        next p h => rw [(JointInner.View.parsed_pair h).1]; decide
      obtain ⟨w,he,hr⟩ := Machine.legacy_den terminal d hs hb pos
        (JointInner.View.joint_from hf hi hacc d)
      exact ⟨w,by rw [ite_eq_left d]; exact he,lift_rel (JointInner.lift_rel hr)⟩
    · obtain ⟨w,he,hr⟩ := JointInner.extract_ok terminal hl hf hi hacc
      refine ⟨w,?_,lift_rel (JointInner.lift_rel hr)⟩
      rw [ite_eq_right d,legacy,ite_eq_left hs,ite_eq_left eq]
      exact he
  rename_i eq
  cases hb : Cert.isB π
  · rw [inner_unchanged vk c π hb,CombinedWire.VScFinal_notB vk c π hb] at hacc
    by_cases d : InDomFinal c π L
    · have pos := (Inner4Ary.VInner4Fast_guardGate_accept hacc).1
      obtain ⟨w,he,hr⟩ := Machine.legacy_den terminal d hs hb (by omega)
        (JointInner.View.ordinary_from hf hi hacc d)
      exact ⟨w,by rw [ite_eq_left d]; exact he,lift_rel (JointInner.lift_rel hr)⟩
    · obtain ⟨w,he,hr⟩ := inner4_branch_extract terminal hl hf hi hs hb hacc
      exact ⟨w,by simp [legacy,d,hs,hb,eq,he],lift_rel (JointInner.lift_rel hr)⟩
  · unfold succinct at hacc
    rw [ite_eq_left hb] at hacc
    split at hacc
    · next hg =>
      obtain ⟨flag,pos,key,guarded⟩ := hg
      obtain ⟨w,hw,hm⟩ := finish L c π hl ho hf ht hs hb flag guarded (limit_accept L _ _ hacc)
      by_cases d : InDomFinal c π L
      · refine ⟨w,?_,hw⟩
        rw [ite_eq_left d,terminal_den _ _ hs hb pos (small d)]
        exact hm d
      · rw [ite_eq_right d,legacy,ite_eq_left hs,ite_eq_right eq,ite_eq_left hb,hdrKeyFinal,ite_eq_left hb,key]
        exact search_spec_acc (fun _ _ hp => fits hp) ⟨w,hw⟩
    · simp [OProg.runLog] at hacc

end Packed674.Unified
