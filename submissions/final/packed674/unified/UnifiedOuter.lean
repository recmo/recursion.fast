import UnifiedPacket

namespace Packed674.Unified.Emit
open Packed674.JointInner.View (endProgram end_eq)
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Packed674.Machine Lvm6.Balanced Layer Adaptive.DensePruning BEEP LeanVM.Parameters
open Lvm6.Whir LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner
open Lvm6.Subfield32.Fast PackedTable Table Cascade
open scoped NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000
noncomputable section

variable {c vk : Digest} {π : Proof} {L : Log} {a : Packet} {u : Assignment keys}
    {extra : Chain.Extras}

def data (e : Packet.Roots a L) (u : Assignment keys) :=
  stackOf (stackPacked ((e.inputs u).message 0 a.exec.first.block))

attribute [local irreducible] endProgram beforeFinish semXIR decodeWit
theorem recover (h : Packet.Paid a L π vk c u extra) (e : Packet.Roots a L)
    (bd : Packet.Openings e extra) (vis : Packet.Visible e u) (dom : InDomFinal c π L)
    {hdr : Header} (checked : Checked vk c (data e u) hdr) :
    decodeWit (semXIR (extractorInput c π L).toArray (endProgram finishUnary)
      (initStFinal (extractorInput c π L))).o.toList = some (output (data e u) hdr) := by
  let T := (e.inputs u).message 0 a.exec.first.block
  have sched : ∀ r : Reader c π L, r.cutoff = L.length-1 →
      ∃ d j₀ j₁ j₂, Scheduled a r d j₀ j₁ j₂ ∧ d.message 0 a.exec.first.block = T :=
    fun r _ => ⟨_,_,_,_,h.scheduled e bd vis r,rfl⟩
  have result := obtained h.valid dom.1 dom.2.1 dom.2.2 _ sched
  have sz : XB.mem6B ≤ (semXIR (crTape c π L) beforeFinish (initStFinal (extractorInput c π L))).M.size := by
    rw [size_sem,initStFinal_size]; omega
  have empty : (semXIR (crTape c π L) beforeFinish (initStFinal (extractorInput c π L))).o = #[] := by
    rw [sem_o _ _ _ beforeFinish_quiet,initStFinal_o]
  change decodeWit (semXIR (crTape c π L) (endProgram finishUnary)
    (initStFinal (extractorInput c π L))).o.toList = _
  rw [end_eq]
  generalize semXIR (crTape c π L) beforeFinish (initStFinal (extractorInput c π L)) = s at result sz empty ⊢
  obtain ⟨d,msg,got⟩ := result
  have atT : DecodedAt 0 T s.M := msg ▸ got.2.2.2
  have deg : DegLE (Recovery.degree 0) T := msg ▸ got.2.1
  exact finish_sem _ s got.1 sz empty _ T deg atT (children_of_packed T) checked

/-- This must follow from the terminal circuit constraints on the recovered
    stack. No random-oracle property of the private trace is required. -/
def Wiring (vk : Digest) (extra : Chain.Extras) : Prop :=
  ∀ {L : Log} {π : Proof} {c : Digest} {a : Packet} {u : Assignment keys},
    V.flagB = true → Packed674.Front.Accepted L vk c π →
    Packet.Paid a L π vk c u extra → ∀ e : Packet.Roots a L, Packet.Openings e extra →
    ∃ hdr : Header, hdr.vk = vk ∧ c = nodeStmt hdr.A hdr.B ∧
      parse (packet (data e u)).π = some hdr ∧
      SigOk vk (traceDigest (packet (data e u)).tr) (packet (data e u)).σ = true ∧
      (replay decision hdr).runSeq (packet (data e u)).tr = some true

attribute [local irreducible] keys Table.complete coordinates policies packedPolicies
theorem terminal_finish (off : Log → Prop) (additional : Log → ℝ≥0)
    (opening : OpeningLaw vk extra off additional) (wire : Wiring vk extra) :
    Finish (fun L => BadOff L ∨ off L) terminal (jointPotential extra additional) vk := by
  intro L c π cap good clean budget signed term flag guard verify
  have front := Packed674.Front.accepted verify
  obtain ⟨a,e,u,paid,paths,visible⟩ :=
    joint_choice opening cap good clean budget signed term flag guard front
  obtain ⟨hdr,key,stmt,read,sig,run⟩ := wire flag front paid e paths
  have ok := checked_of_replay key stmt read sig run
  exact ⟨output (data e u) hdr,ok.rel,fun dom => recover paid e paths visible dom ok⟩

theorem certificate_of_wiring (wire : ∀ vk, Wiring vk Binding.extra) :
    CertificateR XB.declared6B (submission terminal) :=
  certificate terminal resources.1 resources.2 fun vk =>
    terminal_finish Packed674.Late.Bad (bindingCost Binding.retro) (Binding.opening vk) (wire vk)

end
end Packed674.Unified.Emit
