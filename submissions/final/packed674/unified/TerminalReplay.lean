import TerminalParse

namespace Packed674.Unified.Terminal
open RecursionFast LeanVM.Parameters Lvm Lvm.Loop Lvm.QSig Lvm.QLink Lvm.Typed
open Lvm6 Lvm6.Q Lvm6.Node Lvm6.Node.Dep Lvm6.Inner4Ary Lvm6.Inner4Ary.Node
open Lvm6.Inner4Ary.Link4 Lvm6.Inner4Ary.Asm
open Emit (plan openings)
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 100000

theorem schedule_alignment :
    plan.getD 1 default = ⟨.fs 0 0, 32 + headerBytes⟩ ∧
    plan.drop 2 = (walkPlan4Sim shape.levels ⟨2,1,0,[],0⟩ schedule).1 ∧
    schedOk4B shape.levels openings ⟨2,1,0,[],0⟩ 0 0 none schedule = true := by
  decide +kernel

private theorem trace_drop_cons {tr : Trace} {i : ℕ} (hi : i < tr.length) :
    tr.drop i = (Lvm.Replay.qOf tr i, Lvm.Replay.aOf tr i) :: tr.drop (i+1) := by
  rw [List.drop_eq_getElem_cons hi]
  congr 1
  simp only [Lvm.Replay.qOf,Lvm.Replay.aOf,List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi,Option.getD_some]

def Walk (h : Header) (P : List PE6) (os : List Open4Q) (ws : List Word) : Prop :=
  let tr := decode6 P ws
  let ns : NS4 := ⟨headerBytes, ByteArray.empty, Lvm.Replay.aOf tr 1, [], [], []⟩
  Inv4 P os shape.levels ws ⟨2,1,0,[],0⟩ 0 0 none ns schedule →
    (walk4 h.wire shape.levels schedule ns
      (fun fin => .ret (decide (fin.off = h.wire.size) && decision h fin.acc))).runSeq
        (tr.drop 2) = some true

attribute [local irreducible] decision schedule shape walk4 reassemble4

/-- Only the two initial challenges are discharged here. The walk starts
    with the authenticated header absorbed and the trace cursor at entry 2. -/
theorem replay_start {h : Header} {P : List PE6} {os : List Open4Q} {ws : List Word}
    (hplan : plan4OkB P os = true) (hlink : LaneLink4 P os ws)
    (hP1 : P.getD 1 default = ⟨.fs 0 0,32+headerBytes⟩)
    (hDrop2 : P.drop 2 = (walkPlan4Sim shape.levels ⟨2,1,0,[],0⟩ schedule).1)
    (hSchOk : schedOk4B shape.levels os ⟨2,1,0,[],0⟩ 0 0 none schedule = true)
    (valid : validHeader h = true) (wire : h.wire = reassemble4 P (decode6 P ws))
    (walk : Walk h P os ws) :
    (replay decision h).runSeq (decode6 P ws) = some true := by
  set tr := decode6 P ws
  set π := reassemble4 P tr
  obtain ⟨hP2,h0,_,_⟩ := plan4OkB_facts hplan
  have hbody1 : (bodyTo4 tr P 1).length = 0 := by
    rw [bodyTo4_succ,h0]; simp [bodyTo4, Link4.contrib4]
  have hbody2 : (bodyTo4 tr P 2).length = headerBytes := by
    rw [bodyTo4_succ,List.length_append,hbody1,Nat.zero_add,
      contrib4_fs_len hlink.size (by omega) (by rw [hP1]), hP1]
    dsimp only
    omega
  have hpiGe : headerBytes ≤ π.size := by rw [← hbody2]; exact bodyTo4_len_le_size tr P hP2
  have htr01 : tr = (Lvm.Replay.qOf tr 0, Lvm.Replay.aOf tr 0) ::
      (Lvm.Replay.qOf tr 1, Lvm.Replay.aOf tr 1) :: tr.drop 2 := by
    have h0' := trace_drop_cons (tr := tr) (i := 0) (by rw [decode6_length]; omega)
    have h1' := trace_drop_cons (tr := tr) (i := 1) (by rw [decode6_length]; omega)
    simpa [List.drop_zero] using h0'.trans (congrArg _ h1')
  have hq0 : Lvm.Replay.qOf tr 0 = ⟨q0Inner4.toArray⟩ := qOf_zero_of_laneLink4 hplan hlink
  have hq1 : Lvm.Replay.qOf tr 1 = Lvm.digestBytes (Lvm.Replay.aOf tr 0) ++ π.extract 0 headerBytes := by
    have h := qOf_fs_eq4 hplan hlink (i := 1) (by omega) (by rw [hP1])
    dsimp only at h
    rw [hP1, hbody1, Nat.zero_add, Nat.add_sub_cancel_left] at h
    exact h
  have hemp2 : π.extract (bodyTo4 tr P 2).length ((bodyTo4 tr P 2).length + 0) = ByteArray.empty :=
    extract_zero_empty π (bodyTo4 tr P 2).length
  have hInv0 : Inv4 P os shape.levels ws ⟨2, 1, 0, [], 0⟩ 0 0 none
      ⟨headerBytes, ByteArray.empty, Lvm.Replay.aOf tr 1, [], [], []⟩ schedule := by
    refine ⟨le_rfl, hP2, by decide, by decide, by simp only [Nat.add_zero]; exact hbody2.symm, hpiGe, rfl,
      by exact hemp2.symm, rfl, fun c hc => absurd hc (Nat.not_lt_zero _),
      fun _ h => by simp at h, hDrop2, hSchOk⟩
  have eq : Lvm.Replay.qOf tr 1 = Lvm.digestBytes (Lvm.Replay.aOf tr 0) ++ transcriptHeader h := by
    rw [transcriptHeader,wire]
    exact hq1
  unfold replay
  rw [ite_eq_left valid,htr01,OProg.runSeq,ite_eq_left hq0,OProg.runSeq,ite_eq_left eq]
  exact walk hInv0

end Packed674.Unified.Terminal
