import JointXRecover

namespace Packed674.JointInner.View
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Packed674.Machine Lvm6.Balanced Adaptive.DensePruning BEEP LeanVM.Parameters
open Lvm6.Subfield32.Fast Lvm6.Subfield32.Snd PackedTable Table
open scoped NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000
noncomputable section

attribute [local irreducible] keys Table.complete coordinates policies packedPolicies
  endProgram semXIR decodeWit
/-- The remaining terminal circuit obligation. All transcript, list, oracle
    and in-domain machine work has been separated from this implication. -/
def Wiring (vk : Digest) (extra : Chain.Extras) : Prop :=
  ∀ {L : Log} {π : Proof} {c : Digest} {a : Packet} {u : Assignment keys},
    V.flagB = true → Packed674.Front.Accepted L vk c π →
    Packet.Paid a L π vk c u extra → ∀ e : Packet.Roots a L, Packet.Openings e extra →
    ∃ p, Checked vk (hdrView P17B (hdrBytesB a.front)) (data e u) p

theorem node_of_wiring {vk : Digest} {extra : Chain.Extras} (h : Wiring vk extra) :
    NodeLaw vk extra := by
  intro L π c a u flag accepted paid e paths
  obtain ⟨p,hp⟩ := h flag accepted paid e paths
  obtain ⟨f,_,_,_,_,he,_,ok,_⟩ := accepted.start
  have eq := Option.some.inj (he.symm.trans paid.valid.expanded)
  subst f
  obtain ⟨_,hc,_,_⟩ := hdrB_of_ok (expanded_header paid.valid.expanded ok)
  let S := XB.submissionOfB dispatch (EXFinal (accV dispatch)) extXFinal
  have heq : S.acc = accV dispatch := acc_eq dispatch _ rfl rfl
  rw [← heq]
  exact node_of_checked S vk c _ _ p rfl rfl hc hp

theorem certificate_of_wiring (emit : XIR) (writes : Emits emit)
    (bounds : ∀ t, SafeStage emit ∧ outs emit t ≤ outCap ∧ sizeIR emit ≤ 124908 ∧
      Lvm.X.cost emit t ≤ 832000000000)
    (wire : ∀ vk, Wiring vk Binding.extra) :
    CertificateR XB.declared6B (submission (endProgram emit)) := by
  obtain ⟨ok,sz⟩ := end_resources emit bounds
  exact certificate _ ok sz fun vk =>
    sound (load_budget Binding.small) _ vk
      (jointLaw Binding.extra Binding.retro Binding.retro_law)
      (terminal_finish writes Packed674.Late.Bad (bindingCost Binding.retro)
        (Binding.opening vk) (node_of_wiring (wire vk)))

end
end Packed674.JointInner.View
