import TerminalLinks

namespace Packed674.Unified.Terminal
open RecursionFast LeanVM.Parameters
open Lvm Lvm.Q2 Lvm.Loop Lvm.Loop.Build Lvm.QSig Lvm.QLink Lvm.Typed Lvm.Bits Lvm.BitsTab
open Lvm6 Lvm6.Q Lvm6.QK Lvm6.QD Lvm6.Node Lvm6.Node.Dep Lvm6.Node.BitsS
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Link4 Lvm6.Inner4Ary.Node
open Emit (plan openings)
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

theorem schedule_checks :
    nonFsCovered4B plan openings = true ∧ openSliceLens4B plan openings = true ∧
    (qltEntries6F plan ⟨0,0,0,0,16,6,11,0⟩).length ≤ 2^11 ∧
    openings.all (fun o => decide (1 ≤ o.i0 ∧ 1 ≤ o.path4 ∧ o.h = 2 * o.path4 + 6 ∧
      o.row % 8 = 0 ∧ o.row < 2 ^ 64 ∧ o.per * o.h ≤ 128 ∧ 0 < o.per ∧
      o.i0 + o.t * (1 + o.path4) ≤ plan.length ∧
      eLane6 plan o.i0 + posStride4 o * o.t ≤ 2^16 ∧
      eLane6 plan o.ce + 5 + capChunkOffset4 63 + 4 ≤ 2^16)) = true ∧
    (List.range openings.length).all (fun k =>
      decide ((openings.getD k default).pd0 + nDraws4 openings k ≤ plan.length)) = true ∧
    plan.all (fun e => match e.k with | .fs _ g => decide (g ≤ 64) | _ => true) = true := by
  decide +kernel

theorem open_bounds {o : Open4Q} (ho : o ∈ openings) :
    1 ≤ o.i0 ∧ 1 ≤ o.path4 ∧ o.h = 2 * o.path4 + 6 ∧
    o.row % 8 = 0 ∧ o.row < 2 ^ 64 ∧ o.per * o.h ≤ 128 ∧ 0 < o.per ∧
    o.i0 + o.t * (1 + o.path4) ≤ plan.length ∧
    eLane6 plan o.i0 + posStride4 o * o.t ≤ 2^16 ∧
    eLane6 plan o.ce + 5 + capChunkOffset4 63 + 4 ≤ 2^16 :=
  of_decide_eq_true (List.all_eq_true.mp schedule_checks.2.2.2.1 o ho)

theorem layout_ok : QOk4 plan openings Cost.layout := by
  refine qOk4_of_plan4OkB Emit.geometry.2.2.1 rfl schedule_checks.2.2.1
    (by rw [Emit.geometry.2.1]; decide) (by rw [Emit.geometry.2.1]; decide) ?_
  intro o ho
  obtain ⟨_,p,h,a,r,_⟩ := open_bounds ho
  exact ⟨p,h,a,r⟩

theorem positions_fit : ∀ k < openings.length, ∀ j < nDraws4 openings k,
    ansLane6 plan ((openings.getD k default).pd0 + j) + 2 ≤ 2 ^ 16 := by
  obtain ⟨hp,h0,ht,hs⟩ := plan4OkB_facts Emit.geometry.2.2.1
  have h0' : (plan.getD 0 default).len = 7 := by rw [h0]
  have hmod : ∀ i, 1 ≤ i → i < plan.length → (plan.getD i default).len % 8 = 0 :=
    fun i lo hi => (ht i lo hi).1
  intro k hk j hj
  have hi : (openings.getD k default).pd0 + j < plan.length := by
    have h := List.all_eq_true.mp schedule_checks.2.2.2.2.1 k (List.mem_range.mpr hk)
    simp only [decide_eq_true_eq] at h
    omega
  have hsz : hashedLen6 plan ≤ 8 * (List.replicate (2 ^ 16) (0 : Word)).length := by
    rw [List.length_replicate]; exact hs
  have h := ansLane6_bound4 h0' hp hmod hsz hi
  rw [List.length_replicate] at h
  omega

structure TraceFacts (ws : List Word) : Prop where
  chain : LaneLink4 plan openings ws
  pad : PadOkB (wordsBytes ws) 279000
  proofOfWork : PowLanes6 plan ws
  encoded : (wordsBytes ws).take 279000 = tagTrace :: RecursionFast.traceBytes (decode6 plan ws)

def sigOut := (beforeOpening ⟨nK,0⟩).1.2.2

structure Aux (ly : Lay) : Prop where
  pow : ∀ a ∈ powAnsOf plan, ∃ bw, powBlk a.2 bw a.1 ∈ ly.aux
  cst : ly.cst = [(zC, [0]), (qtC, qltData6 plan Cost.layout)]
  bits : ∀ S ∈ specs sigOut, ∀ x < S.n,
    ∃ w, boolBlk6 S w x ∈ ly.aux ∧ outBlk6 S w x ∈ ly.aux

theorem trace_facts {ly : Lay} {z : Nat → FK} {c : Ctx} {p : Ptr}
    (aux : Aux ly) (flag : (memOf ly z).k (pbC+1) = 1)
    (rows : ∀ b ∈ ly.aux, ∀ r ∈ b.rows, ARowHolds ly z 0 r)
    (ok : Ok c (memOf ly z) Cost.directLinks p) :
    TraceFacts (wsOf (memOf ly z)) := by
  have pos := posBits_of_outs4 (P := plan) (os := openings) (lay := Cost.layout)
    (fun _ hs => List.mem_append_right _ hs) (bitsOuts4 aux.bits rows)
  have per : ∀ o ∈ openings, o.per * o.h ≤ 128 ∧ 0 < o.per := by
    intro o ho
    obtain ⟨_,_,_,_,_,a,b,_⟩ := open_bounds ho
    exact ⟨a,b⟩
  have inputs := qIn4_of_bits4 rfl rfl rfl rfl flag aux.cst per positions_fit pos
  rw [links_eq] at ok
  obtain ⟨chain,pad⟩ := links_sound layout_ok inputs (by rw [wsOf_length]; exact le_rfl)
    (by rw [Emit.geometry.2.1]) (fun _ ho => (open_bounds ho).2.2.2.2.2.2.2.2) ok.1 ok.2
  have enc := stream_of_laneLink4 Emit.geometry.2.2.1 schedule_checks.1 schedule_checks.2.1
    (fun _ ho => ⟨(open_bounds ho).1,(open_bounds ho).2.2.2.2.2.2.2.1⟩) chain
  rw [Emit.geometry.2.1] at pad enc
  exact ⟨chain,pad,powLanes4_of_rows Emit.geometry.2.2.1 schedule_checks.2.2.2.2.2 aux.pow rows chain.size,enc⟩

end Packed674.Unified.Terminal
