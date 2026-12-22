import PackedBEEPFour
import PackedBEEPRowsAt

namespace Packed674.Machine.Chain
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open BEEP Machine.Future Adaptive Adaptive.DensePruning LeanVM.Parameters Recovery Layer Polynomial Finset Wire
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
noncomputable section

def fourAt (t : Log) (k : Fin 3) : Four :=
  replayFour (through t (blockIndex k + 17)) (samplesAt t (seedIndex k)).toList

variable {L t : Log} {k : Fin 3} {b : Block} {st : Wire.State} {c u : Cursor}
    {ss : Array Packed674.Sample} {y : FE2} {m o : Nat} {s : Digest} {q : ByteArray} {π front v : Proof}

theorem Trail.fourAt (tr : Trail L v t m s) (h : History L q t)
    (clean : ¬FullBad L) (ver : (piece v (span 1)).data.getD 7 0 = 3)
    (late : blockIndex k+17 ≤ m)
    (fold : Folded L k st c u b ss y) (a : CursorAt L v π (blockIndex k) o 0 c)
    (view : View π front v) (lo : 6360 ≤ o) (hi : o+816 ≤ 18256)
    (fit : Fits (blockIndex k) (four (o+1032)))
    (samples : Chain.samplesAt t (seedIndex k) = st.1.2) : Chain.fourAt t k = summary b := by
  obtain ⟨_,endFold⟩ := folds_trace view fold.run lo hi fit a
  obtain ⟨prior,hist,_⟩ := a.state.fold_history ver (by simp [a.pending]) fold.layout
  have hh := tr.through (p := blockIndex k+16) h (by omega) late endFold.state
  have eq := History.unique clean hh (blockLog_history fold.layout hist) rfl
  rw [Chain.fourAt,eq,samples,← fold.input,replayFour_eq fold.layout]

end
end Packed674.Machine.Chain
