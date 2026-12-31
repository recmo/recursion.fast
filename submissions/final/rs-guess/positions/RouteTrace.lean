import RouteSound
import Lvm6Inner4Node

namespace Trial.Auth
open RecursionFast LeanVM.Parameters
open Lvm Lvm.Replay Lvm.Loop Lvm.Loop.Build Lvm.QSig Lvm.QLink Lvm6.Q
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Phases Lvm6.Inner4Ary.Link4
open Lvm6 Lvm6.Inner4Ary.Node Lvm6.Inner4Ary.Asm Lvm6.Node.Dep Lvm6.QK Lvm6.QD
open Packed674.Unified
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000

/-- Adapted from the fixed-address proof in SparsePack003. No bit-table or
private routing witness is required for a public route. -/
theorem linked {c : Ctx} {M : Mem} {P : List PE6} {os : List Open4Q}
    {lay : Layout6} {ws : List Word} {pt : Ptr}
    (hQ : QOk4 P os lay) (zero : lay.sb = 0)
    (flag : M.k lay.fg = 1) (on : M.k (pbC + 1) = 1)
    (stream : ∀ x < 2 ^ lay.m, M.k (lay.sb + x) = laneK ws x)
    (hws : 2 ^ lay.m ≤ ws.length) (hL8 : hashedLen6 P % 8 = 0)
    (hOB : ∀ o ∈ os, eLane6 P o.i0 + posStride4 o * o.t ≤ 2 ^ lay.m ∧
      eLane6 P o.ce + 5 + capChunkOffset4 63 + 4 ≤ 2 ^ lay.m)
    (table : Ok c M (directTable P lay) pt)
    (routes : ∀ o ∈ os, ∃ ds q, Ok c M (route P o ds) q ∧
      StreamAt M P o ds.size ws ∧
      ∀ j < o.t, j/o.per < ds.size ∧ j%o.per*o.h + o.h ≤ 128) :
    LaneLink4 P os ws ∧ PadOkB (wordsBytes ws) (hashedLen6 P) := by
  have hS : ∀ x < 2 ^ lay.m, M.k (lay.sb + x) = laneK ws x := stream
  have LV : ∀ a v, a < 2 ^ lay.m → v < 2 ^ 64 → M.k (lay.sb + a) = kOf v → lw ws a = v :=
    fun a v ha hv hm => lw_of_kOf hv (by rw [← hS a ha, hm])
  have LE : ∀ a b, a < 2 ^ lay.m → b < 2 ^ lay.m → M.k (lay.sb + a) = M.k (lay.sb + b) → lw ws a = lw ws b :=
    fun a b ha hb hm => lw_of_laneK (by rw [← hS a ha, ← hS b hb, hm])
  have QE : ∀ e ∈ qltEntries6 P lay, M.k e.1 = kOf e.2.2 ∧ ∀ l < 4, M.k (e.1 + 1 + l) = M.k (e.2.1 + l) := by
    exact fun _ he => directTable_spec table flag he
  have hC0m : (lay.sb, lay.sb + 1, lane0C) ∈ qltEntries6 P lay := by
    simp [qltEntries6]
  have hC1m : (lay.sb + 1, lay.sb + 2, lane1C6) ∈ qltEntries6 P lay := by
    simp [qltEntries6]
  have hPosLt : ∀ o ∈ os, ∀ j < o.t, ∀ l, l < 4 →
      eLane6 P o.ce + 5 + capChunkOffset4 (posL6 P ws (o.pd0 + j / o.per) (j % o.per * o.h + 2 * o.path4) 6) + l < 2 ^ lay.m := by
    intro o ho j _ l hl
    have hlt64 : posL6 P ws (o.pd0 + j / o.per) (j % o.per * o.h + 2 * o.path4) 6 < 2 ^ 6 :=
      posL6_lt _ _ _ _ _
    have hcapLe : capChunkOffset4 (posL6 P ws (o.pd0 + j / o.per) (j % o.per * o.h + 2 * o.path4) 6) ≤ capChunkOffset4 63 := by
      unfold capChunkOffset4 capChunkStride4
      omega
    have := (hOB o ho).2
    omega
  have hOpenEv : ∀ o ∈ os, ∀ j < o.t,
      lw ws (eLane6 P o.i0 + posStride4 o * j) = o.row ∧
      (∀ lvl < o.path4,
        let leafW := eLane6 P o.i0 + posStride4 o * j
        let nodeW := leafW + (5 + o.row / 8) + nodeStride4 * lvl
        let prevW := if lvl = 0 then leafW + 1 + o.row / 8 else leafW + (5 + o.row / 8) + nodeStride4 * (lvl - 1) + 17
        let slot  := posL6 P ws (o.pd0 + j / o.per) (j % o.per * o.h + 2 * lvl) 2
        lw ws nodeW = nodePayloadBytes4W ∧
        ∀ l < 4, lw ws (prevW + l) = lw ws (nodeW + 1 + 4 * slot + l)) ∧
      (∀ l < 4,
        let leafW := eLane6 P o.i0 + posStride4 o * j
        let topW  := leafW + (5 + o.row / 8) + nodeStride4 * (o.path4 - 1) + 17
        let capIdx := posL6 P ws (o.pd0 + j / o.per) (j % o.per * o.h + 2 * o.path4) 6
        lw ws (topW + l) = lw ws (eLane6 P o.ce + 5 + capChunkOffset4 capIdx + l)) := by
    intro o ho j hj
    obtain ⟨ds,q,hr,read,hfit⟩ := routes o ho
    obtain ⟨hp1, hhh, _, hrow64⟩ := hQ.opens o ho
    have facts := route_sound hr on read hj (hfit j hj).1 (hfit j hj).2 hp1 hhh
    obtain ⟨hleaf, hcap, hnd⟩ := facts

    have hob := (hOB o ho).1
    have hps_le : posStride4 o * (j + 1) ≤ posStride4 o * o.t := Nat.mul_le_mul_left _ hj
    have hps_exp : posStride4 o * (j + 1) = posStride4 o * j + ((5 + o.row / 8) + nodeStride4 * o.path4) := by
      unfold posStride4; ring
    refine ⟨?_, fun lvl hlvl => ?_, fun l hl => ?_⟩
    · refine LV _ o.row (by omega) hrow64 ?_
      simpa only [zero,Nat.zero_add] using hleaf
    · obtain ⟨hnL, hnE⟩ := hnd lvl hlvl
      have hnodeLt : eLane6 P o.i0 + posStride4 o * j + (5 + o.row / 8) + nodeStride4 * lvl + 17 ≤ 2 ^ lay.m := by
        have hmul : nodeStride4 * (lvl + 1) ≤ nodeStride4 * o.path4 := Nat.mul_le_mul_left _ hlvl
        have : nodeStride4 * (lvl + 1) = nodeStride4 * lvl + 21 := by unfold nodeStride4; ring
        omega
      have hslotLt : posL6 P ws (o.pd0 + j / o.per) (j % o.per * o.h + 2 * lvl) 2 < 4 := posL6_lt _ _ _ _ _
      refine ⟨LV _ nodePayloadBytes4W (by omega) (by unfold nodePayloadBytes4W; decide) ?_, fun l hl => ?_⟩
      · simpa only [zero,Nat.zero_add] using hnL
      · have hE := hnE l hl
        cases lvl with
        | zero =>
          simp only [Nat.mul_zero, Nat.add_zero, ↓reduceIte] at hE hslotLt ⊢
          refine LE _ _ (by omega) (by omega) ?_
          simpa only [zero,Nat.zero_add,Nat.add_assoc] using hE
        | succ lvl' =>
          simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hE ⊢
          have hnodePrev : nodeStride4 * lvl' + 21 = nodeStride4 * (lvl' + 1) := by
            unfold nodeStride4; ring
          refine LE _ _ (by omega) (by omega) ?_
          simpa only [zero,Nat.zero_add,Nat.add_assoc] using hE
    · have htopLt : eLane6 P o.i0 + posStride4 o * j + (5 + o.row / 8) + nodeStride4 * (o.path4 - 1) + 17 + l < 2 ^ lay.m := by
        have : nodeStride4 * (o.path4 - 1) + 21 = nodeStride4 * o.path4 := by
          unfold nodeStride4; omega
        omega
      refine LE _ _ htopLt (hPosLt o ho j hj l hl) ?_
      have hc := hcap l hl
      have hL1 : lay.sb + (eLane6 P o.i0 + posStride4 o * j + (5 + o.row / 8) + nodeStride4 * (o.path4 - 1) + 17 + l) =
          lay.sb + eLane6 P o.i0 + (5 + o.row / 8) + posStride4 o * j + nodeStride4 * (o.path4 - 1) + 17 + l := by omega
      have hL2 : lay.sb + (eLane6 P o.ce + 5 + capChunkOffset4 (posL6 P ws (o.pd0 + j / o.per) (j % o.per * o.h + 2 * o.path4) 6) + l) =
          lay.sb + eLane6 P o.ce + 5 + capChunkOffset4 (posL6 P ws (o.pd0 + j / o.per) (j % o.per * o.h + 2 * o.path4) 6) + l := by omega
      rw [hL1, hL2]
      simpa only [zero,Nat.zero_add] using hc
  refine ⟨⟨?_, ?_, ?_, ?_, fun o ho j hj => (hOpenEv o ho j hj).1,
    fun o ho j hj lvl hlvl => (hOpenEv o ho j hj).2.1 lvl hlvl,
    fun o ho j hj l hl => (hOpenEv o ho j hj).2.2 l hl⟩, ?_⟩
  · have := hQ.hT; omega
  · obtain ⟨-, -, b3, -, b5⟩ := hQ.qbound _ hC0m
    exact LV 0 lane0C (by omega) b5 (by simpa using (QE _ hC0m).1)
  · obtain ⟨-, -, b3, -, b5⟩ := hQ.qbound _ hC1m
    exact LV 1 lane1C6 (by omega) b5 (QE _ hC1m).1
  · intro i hi st g hk
    have hmem : (lay.sb + eLane6 P i, lay.sb + ansLane6 P st, (P.getD i default).len) ∈ qltEntries6 P lay := by
      have hgi : P[i] = P.getD i default := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
      apply List.mem_append_left; apply List.mem_append_right
      rw [List.mem_filterMap]
      exact ⟨(P[i], i), List.mem_zipIdx_iff_getElem?.mpr (by simp [List.getElem?_eq_getElem hi]),
        by simp only [hgi, hk]⟩
    obtain ⟨-, -, b3, b4, b5⟩ := hQ.qbound _ hmem
    dsimp only at b3 b4 b5
    obtain ⟨hL, hE⟩ := QE _ hmem
    refine ⟨LV _ _ (by omega) b5 hL, fun l hl => ?_⟩
    refine LE _ _ (by omega) (by omega) ?_
    rw [show lay.sb + (eLane6 P i + 1 + l) = lay.sb + eLane6 P i + 1 + l by omega,
        show lay.sb + (ansLane6 P st + l) = lay.sb + ansLane6 P st + l by omega]
    exact hE l hl
  · -- Sponge padding `PadOkB` from the QLT padding entries
    intro q hq1 hq2
    have hdiv : hashedLen6 P / 8 ≤ q / 8 := Nat.div_le_div_right hq1
    have hq_lt : q / 8 - hashedLen6 P / 8 < 17 * Lvm.QLink.nBlk (hashedLen6 P) - hashedLen6 P / 8 := by
      have : q / 8 < 17 * Lvm.QLink.nBlk (hashedLen6 P) := by omega
      omega
    have hm : (lay.sb + q / 8, lay.sb + q / 8 + 1, padLane (hashedLen6 P) (q / 8)) ∈ qltEntries6 P lay := by
      apply List.mem_append_right
      rw [List.mem_map]
      exact ⟨q / 8 - hashedLen6 P / 8, List.mem_range.mpr hq_lt, by
        simp only [show hashedLen6 P / 8 + (q / 8 - hashedLen6 P / 8) = q / 8 by omega]⟩
    obtain ⟨-, -, b3, -, b5⟩ := hQ.qbound _ hm
    have hv := LV (q / 8) _ (by omega) b5 (QE _ hm).1
    have hb := byte_of_lane ws (q / 8) (q % 8) (by omega)
    rw [show 8 * (q / 8) + q % 8 = q by omega, hv, padLane_byte _ _ _ (by omega),
      show 8 * (q / 8) + q % 8 = q by omega] at hb
    exact hb

open Trial.Replay (cfg plan)
def openings := opensOnly4 cfg.shape.levels (items cfg.shape)

theorem geometry : plan4OkB plan openings = true ∧ hashedLen6 plan = 277144 ∧
    plan.length = 1624 := by decide +kernel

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
  refine qOk4_of_plan4OkB geometry.1 rfl schedule_checks.2.2.1
    (by rw [geometry.2.1]; decide) (by rw [geometry.2.1]; decide) ?_
  intro o ho
  obtain ⟨_,p,h,a,r,_⟩ := open_bounds ho
  exact ⟨p,h,a,r⟩

end Trial.Auth
