import PackedExtInitIndex
import PackedScanLive

namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm.FS Lvm6 Lvm6.X Lvm6.CompactB
open Lvm6.Balanced Layer Adaptive.DensePruning
open RowFold (Challenges challenge)
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 550000

theorem Chain.At.log_pos {L : Log} {v : Proof} {p : ℕ} {d : Digest} (a : Chain.At L v p d) :
    0 < L.length := by
  have ha := a.answer
  have hp := a.pos
  cases p with
  | zero => omega
  | succ n =>
    rw [fmPrev,fmAns_eq,Option.bind_eq_some_iff] at ha
    obtain ⟨_,_,h⟩ := ha
    rw [Option.map_eq_some_iff] at h
    obtain ⟨_,hx,_⟩ := h
    exact List.length_pos_of_mem (List.mem_of_find?_eq_some hx)

def InitFrame (M N : Mem) := ∀ z, 2^32 ≤ z → z < 2^33 → rd N z = rd M z

theorem InitFrame.points {M N : Mem} (frame : InitFrame M N) (k : Fin 3) (j : Position k) :
    DomainLog.point N k.val j.val = DomainLog.point M k.val j.val := by
  have b : j.val < 2^23 := lt_of_lt_of_le j.isLt (by fin_cases k <;> decide)
  have f (i : Nat) (hi : i ≤ 4) :
      rd N (DomainLog.slot k.val (j.val / 4) + i) = rd M (DomainLog.slot k.val (j.val / 4) + i) := by
    have := k.isLt
    apply frame <;> unfold DomainLog.slot DomainLog.base <;> omega
  unfold DomainLog.point
  rw [f 4 le_rfl,f (j.val%4) (by omega)]

theorem across_chain {M N : Mem} (fr : ∀ z, regs ≤ z → (z < chB ∨ chEnd ≤ z) →
    (z < denseBase ∨ denseBase + 2411 ≤ z) → Chain.Outside z → rd N z = rd M z)
    (z : Nat) (hz : z = pLSlot ∨ (2^32 ≤ z ∧ z < challenge 0 0) ∨ XB.mem6B ≤ z) :
    rd N z = rd M z := by
  have p : regs ≤ pLSlot ∧ pLSlot < denseBase ∧ chEnd ≤ pLSlot ∧
      denseBase + 2411 ≤ 2^32 ∧ pLSlot < 2^32 ∧ 2^32 ≤ XB.mem6B := by decide
  refine fr z (by omega) (.inr (by omega)) (by omega) ?_
  intro k
  rcases hz with h|h|h
  · rw [h]; fin_cases k <;> decide
  · exact .inl (lt_of_lt_of_le h.2 (by fin_cases k <;> decide))
  · exact .inr (le_trans (by fin_cases k <;> decide) h)

theorem initStage_sem (c : Digest) (π front : Proof) (L : Log) (s : St) {e : BEEP.Execution}
    (hp : π.size ≤ 8*outCap) (hq : ∀ x ∈ L, x.1.size < 2 ^ 64)
    (ht : (extractorInput c π L).length ≤ 2 ^ 64) (hs : X.Inv s.M)
    (hz : XB.mem6B + mpwX * (extractorInput c π L).length ≤ s.M.size)
    (len : 19638 ≤ π.size) (clean : ¬ FullBad L) (expanded : Front.expand π = some front)
    (hist : Chain.HistoryAt L (Chain.virtual π front) π e) :
    let t := semXIR (crTape c π L) initStage s
    X.Inv t.M ∧ (∃ r : Reader c π L, r.cutoff = L.length-1 ∧ ∀ k, BeforeRoot k r t.M) ∧
    Challenges 0 e.first.block.challenges t.M ∧ Challenges 1 e.middle.block.challenges t.M ∧
    Challenges 2 e.last.challenges t.M ∧ InitFrame s.M t.M := by
  let I := crTape c π L
  let u := semXIR I logIndex s
  let v := semXIR I setLimits u
  let t := semXIR I chainStage v
  have hu : X.Inv u.M := inv_sem I index_safe.wf hs
  have zu : XB.mem6B ≤ u.M.size := by unfold u; rw [size_sem]; omega
  have zv : XB.mem6B ≤ v.M.size := by unfold v; rw [size_sem]; exact zu
  obtain ⟨_,hv,pl,_,fv⟩ := setLimits_run c π L u hp hq ht hu zu
  obtain ⟨hi,h₀,h₁,h₂,fr⟩ := chainStage_sem c π front L v hp hq ht hv zv pl len clean expanded hist
  have keep := across_chain fr
  obtain ⟨r,cut,roots⟩ := readers hp hq ht hs hz hist.first.state.log_pos hist.first.state.unique
  refine ⟨hi,⟨r,cut,fun k => ?_⟩,h₀,h₁,h₂,?_⟩
  · have pre : BeforeRoot k r v.M := roots k
    refine ⟨?_,pre.base,pre.slot,?_,?_,?_⟩
    · change XB.mem6B ≤ t.M.size
      unfold t; rw [size_sem]; exact zv
    · exact (keep r.slot (.inl pre.slot)).trans pre.ptr
    · intro a ha
      exact (keep (r.base+a) (.inr (.inr (by rw [pre.base]; omega)))).trans (pre.index a ha)
    · exact (keep (headerAddr k) (.inr (.inl (by fin_cases k <;> decide)))).trans pre.sep
  · intro z hlo hhi
    have low : regs ≤ 2^32 ∧ pLSlot < 2^32 ∧ 2^33 ≤ XB.mem6B ∧ 2^33 ≤ challenge 0 0 := by decide
    have sep (k : Fin 3) : z ≠ headerAddr k := by
      have hk : 2^33 ≤ headerAddr k := by fin_cases k <;> decide
      omega
    exact (keep z (.inr (.inl ⟨hlo,by omega⟩))).trans
      ((fv z (by omega) (by omega) sep).trans
        (index_below c π L s hp hq ht hs hz z (by omega) (by omega) (by omega)))

end Packed674.Machine
