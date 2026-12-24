import PackedRecoverSites

namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Adaptive.DensePruning Finset Polynomial LeanVM.Parameters
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Recovery
open scoped Classical
noncomputable section
set_option maxRecDepth 5000

variable {l : Layer} {root : Digest} {L : Log} {cs : Array (FE2 × FE2)} {poly : Array FE2}
    {ps : List Nat} {u : Wire.Cursor} {rows out : Array Sample}

theorem collect_mem (s : Sample) (h : s ∈ rows.toList) (x : Nat) (row : ByteArray) :
    s ∈ (Wire.collect l cs x row rows).toList := by
  unfold Wire.collect
  split
  · simp [h]
  · exact h

theorem evidence_in (ev : Wire.Evidence l root L cs poly ps u rows out) :
    ∀ s ∈ rows.toList, s ∈ out.toList := by
  induction ev with
  | done => exact fun _ h => h
  | step _ _ _ _ ih => exact fun s h => ih _ (collect_mem s h _ _)

theorem evidence_at (ev : Wire.Evidence l root L cs poly ps u rows out) (p : Nat) (hp : p ∈ ps) :
    ∃ x row c c', (l.point p).runLog L = some x ∧ Wire.readRow l cs poly x c = some (row,c') ∧
      l.Opened root L p row ∧ ∀ s ∈ (Wire.collect l cs x row #[]).toList, s ∈ out.toList := by
  induction ev with
  | done => simp at hp
  | step pt read opened rest ih =>
    rcases List.mem_cons.mp hp with rfl | hp
    · refine ⟨_,_,_,_,pt,read,opened,fun s hs => evidence_in rest s ?_⟩
      unfold Wire.collect at hs ⊢
      split <;> simp_all
    · exact ih hp

theorem read_last {x : Nat} {c c' : Wire.Cursor} {row : ByteArray}
    (read : Wire.readRow .last cs poly x c = some (row,c')) :
    ∃ wire, Packed674.restore ⟨x.toUInt64⟩ cs poly wire = some row := by
  simp [Wire.readRow,guard] at read
  split at read <;> simp [Option.bind_eq_some_iff] at read
  exact ⟨_,read.1⟩

end
end Packed674.Machine
