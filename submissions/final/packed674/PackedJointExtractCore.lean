import PackedJointExtractPlan
import PackedNodeRelation

namespace Packed674.Machine
open RecursionFast Lvm Lvm.FS Lvm.Bip Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Lvm6.V Lvm6.Subfield32.Fast Lvm6.Subfield32.Snd LeanVM.Parameters
open PackedTable Table
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 9000
attribute [local irreducible] keys Table.complete coordinates policies packedPolicies packedProgram

def Eligibility (vk : Digest) (extra : Chain.Extras) : Prop :=
  ∀ {L : Log} {π : Proof} {c : Digest} {a : Packet} {u : Assignment keys},
    Packet.Paid a L π vk c u extra → ∀ e : Packet.Roots a L, Packet.Openings e extra →
    GoodPB (iBdep (hdrView P17B (hdrBytesB a.front)))
      (stackOf (stackPacked ((e.inputs u).message 0 a.exec.first.block)))

theorem jointExtract_of_eligible (vk : Digest) (extra : Chain.Extras)
    (off : Log → Prop) (additional : Log → ℝ≥0)
    (opening : OpeningLaw vk extra off additional) (eligible : Eligibility vk extra) :
    MaskExtraction (fun L => BadOff L ∨ off L) packedProgram (jointPotential extra additional) vk := by
  intro L c π cap good clean budget signed terminal flag guard verify
  have front := Front.accepted verify
  obtain ⟨a,e,u,paid,paths,visible⟩ :=
    joint_choice opening cap good clean budget signed terminal flag guard front
  exact ⟨e.witness u,paid.valid.node flag front (eligible paid e paths),paid.output e paths visible⟩

end
end Packed674.Machine
