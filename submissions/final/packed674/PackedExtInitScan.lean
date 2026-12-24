import PackedExtInit
import PackedExtScanFrame

namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm.FS Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Adaptive.DensePruning DomainLog
open RowFold (Challenges)
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 550000

-- The terminal pipeline scans layer 2 before building the sorted index.
-- Its domain survives setup, and the unused domains still have zero flags.
theorem initStage_scan (c : Digest) (π front : Proof) (L : Log) {e : BEEP.Execution}
    (hp : π.size ≤ 8*outCap) (hq : ∀ x ∈ L, x.1.size < 2 ^ 64)
    (ht : (extractorInput c π L).length ≤ 2 ^ 64)
    (len : 19638 ≤ π.size) (clean : ¬ FullBad L) (expanded : Front.expand π = some front)
    (hist : Chain.HistoryAt L (Chain.virtual π front) π e) :
    let s := semXIR (crTape c π L) (scan 2) (initStFinal (extractorInput c π L))
    let t := semXIR (crTape c π L) initStage s
    X.Inv t.M ∧ (∃ r : Reader c π L, r.cutoff = L.length-1 ∧ ∀ k, BeforeRoot k r t.M) ∧
    Challenges 0 e.first.block.challenges t.M ∧ Challenges 1 e.middle.block.challenges t.M ∧
    Challenges 2 e.last.challenges t.M ∧
    (∀ j : Position 2, DomainLog.point t.M 2 j.val = ((tree 2).point j.val).runLog L) ∧
    (∀ k : Fin 3, k.val < 2 → ∀ g < groups k.val, rd t.M (DomainLog.slot k.val g + 4) = 0) := by
  let I := crTape c π L
  let x := extractorInput c π L
  let initialState := initStFinal x
  let s := semXIR I (scan 2) initialState
  obtain ⟨hi,hz,h0⟩ := initial_spec x
  have inv : X.Inv s.M := inv_sem I (scan_static 2).1 hi
  have sz : XB.mem6B + mpwX * x.length ≤ s.M.size := by
    unfold s; rw [size_sem]; exact (initStFinal_size x).ge
  obtain ⟨ok,⟨r,cut,roots⟩,a,b,d,f⟩ := initStage_sem c π front L s hp hq ht inv sz len clean expanded hist
  refine ⟨ok,⟨r,cut,roots⟩,a,b,d,fun j => (f.points 2 j).trans ?_,?_⟩
  · refine scan_exact r (by unfold outCap at hp; omega) hist.first.state.unique initialState hi hz ?_ j
    intro g _
    exact h0 _ (by unfold DomainLog.slot DomainLog.base regs; omega)
  · intro k hk g hg
    have hg' := lt_of_lt_of_le hg (groups_le _)
    have h : 2^32 ≤ DomainLog.slot k.val g + 4 ∧ DomainLog.slot k.val g + 4 < base 2 := by
      unfold DomainLog.slot DomainLog.base; omega
    have hr : regs ≤ DomainLog.slot k.val g + 4 := le_trans (by decide) h.1
    exact (f _ h.1 (lt_trans h.2 (by decide))).trans
      ((scan_frame I initialState hi hz (by decide : 2 < 3) ⟨hr,.inl h.2⟩).trans (h0 _ hr))

end Packed674.Machine
