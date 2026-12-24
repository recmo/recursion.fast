import JointXCertificate
import JointStack
import JointXTerminal

namespace Packed674.JointInner.View
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Packed674.Machine Lvm6.Balanced Layer Adaptive.DensePruning BEEP LeanVM.Parameters
open Lvm6.Whir LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner
open Lvm6.Subfield32.Fast PackedTable Table Cascade
open scoped NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000
noncomputable section

def Emits (emit : XIR) : Prop :=
  ∀ (I : Array Word) (s : St), X.Inv s.M → XB.mem6B ≤ s.M.size → s.o = #[] →
    ∀ x, OutputHeader I x → ∀ (q : Stack) (T : Tup E2 4),
    DegLE (Recovery.degree 0) T → DecodedAt 0 T s.M → Children T q →
    decodeWit (semXIR I emit s).o.toList = some (JointInner.output x q)

variable {c vk : Digest} {π : Proof} {L : Log} {a : Packet} {u : Assignment keys}
    {extra : Chain.Extras} {emit : XIR}

def data (e : Packet.Roots a L) (u : Assignment keys) :=
  stackOf (stackPacked ((e.inputs u).message 0 a.exec.first.block))

def jointWitness (e : Packet.Roots a L) (u : Assignment keys) :=
  JointInner.output (hdrView P17B (hdrBytesB a.front)) (data e u)

attribute [local irreducible] endProgram beforeFinish semXIR decodeWit
theorem recover (writes : Emits emit) (h : Packet.Paid a L π vk c u extra) (e : Packet.Roots a L)
    (bd : Packet.Openings e extra) (vis : Packet.Visible e u) (dom : InDomFinal c π L) :
    decodeWit (semXIR (extractorInput c π L).toArray (endProgram emit)
      (initStFinal (extractorInput c π L))).o.toList = some (jointWitness e u) := by
  let T := (e.inputs u).message 0 a.exec.first.block
  have sched : ∀ r : Reader c π L, r.cutoff = L.length-1 →
      ∃ d j₀ j₁ j₂, Scheduled a r d j₀ j₁ j₂ ∧ d.message 0 a.exec.first.block = T :=
    fun r _ => ⟨_,_,_,_,h.scheduled e bd vis r,rfl⟩
  have result := obtained h.valid dom.1 dom.2.1 dom.2.2 _ sched
  have sz : XB.mem6B ≤ (semXIR (crTape c π L) beforeFinish (initStFinal (extractorInput c π L))).M.size := by
    rw [size_sem,initStFinal_size]; omega
  have empty : (semXIR (crTape c π L) beforeFinish (initStFinal (extractorInput c π L))).o = #[] := by
    rw [sem_o _ _ _ beforeFinish_quiet,initStFinal_o]
  change decodeWit (semXIR (crTape c π L) (endProgram emit)
    (initStFinal (extractorInput c π L))).o.toList = _
  rw [end_eq]
  generalize semXIR (crTape c π L) beforeFinish (initStFinal (extractorInput c π L)) = s at result sz empty ⊢
  obtain ⟨d,msg,got⟩ := result
  have atT : DecodedAt 0 T s.M := msg ▸ got.2.2.2
  have deg : DegLE (Recovery.degree 0) T := msg ▸ got.2.1
  exact writes _ s got.1 sz empty _ (Packed674.Front.output_header h.valid.expanded) _ T
    deg atT (children_of_packed T)

/-- The circuit proof supplies the recursive node relation. Recovery,
    including both identical child slots, follows from the decoder. -/
def NodeLaw (vk : Digest) (extra : Chain.Extras) : Prop :=
  ∀ {L : Log} {π : Proof} {c : Digest} {a : Packet} {u : Assignment keys},
    V.flagB = true → Packed674.Front.Accepted L vk c π →
    Packet.Paid a L π vk c u extra → ∀ e : Packet.Roots a L, Packet.Openings e extra →
    Rel (accV dispatch vk) c (jointWitness e u)

attribute [local irreducible] keys Table.complete coordinates policies packedPolicies
theorem terminal_finish (writes : Emits emit) (off : Log → Prop) (additional : Log → ℝ≥0)
    (opening : OpeningLaw vk extra off additional) (node : NodeLaw vk extra) :
    Finish (fun L => BadOff L ∨ off L) (endProgram emit) (jointPotential extra additional) vk := by
  intro L c π cap good clean budget signed terminal flag guard verify
  have front := Packed674.Front.accepted verify
  obtain ⟨a,e,u,paid,paths,visible⟩ :=
    joint_choice opening cap good clean budget signed terminal flag guard front
  exact ⟨jointWitness e u,node flag front paid e paths,recover writes paid e paths visible⟩

end
end Packed674.JointInner.View
