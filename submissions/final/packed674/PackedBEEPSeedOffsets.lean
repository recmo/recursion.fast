import PackedBEEPSeedRead
import PackedHistoryPlan

namespace Packed674.Machine.Chain
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open BEEP Machine.Future Adaptive.DensePruning LeanVM.Parameters
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
noncomputable section

def sampleOffset : Fin 3 → Nat := ![6264,7336,13744]
def virtualSamples : Fin 3 → Nat := ![880,8368,14776]

theorem sample_span (k : Fin 3) :
    (span (seedIndex k+30)).1 = virtualSamples k ∧ 96 ≤ (span (seedIndex k+30)).2 := by
  fin_cases k <;> decide +kernel

variable {π v front : Proof} {L t : Log} {m : Nat} {s : Digest} {k : Fin 3}
    {initial : Digest × Array Packed674.Sample} {c u : Wire.Cursor}

attribute [local irreducible] span
theorem View.sample_piece (h : View π front v) (k : Fin 3) :
    (piece v (span (seedIndex k+30))).extract 0 96 =
      π.extract (sampleOffset k) (sampleOffset k + 96) := by
  have fit : virtualSamples k + 96 ≤ v.size := by
    rw [h.size]
    apply le_trans _ h.hp
    fin_cases k <;> decide
  obtain ⟨eq,size⟩ := sample_span k
  rw [piece,eq,ByteArray.extract_extract,Nat.add_zero,Nat.min_eq_left (by omega)]
  fin_cases k
  · exact h.seed 6264 6360 (by decide) (by decide) (by decide)
  · exact h.disk 7336 7432 (by decide) (by decide) (by decide)
  · exact h.disk 13744 13840 (by decide) (by decide) (by decide)

theorem Trail.seed_samples (h : Trail L v t m s) (clean : ¬FullBad L) (view : View π front v)
    (hi : seedIndex k+30 < m) (seed : Seeded L k initial c u) (a : At L v (seedIndex k+30) u.st)
    (buf : u.pending = π.extract (sampleOffset k) (sampleOffset k+96)) :
    Chain.samplesAt t (seedIndex k) = initial.2 :=
  h.samplesAt clean hi seed a ((view.sample_piece k).trans buf.symm)

end
end Packed674.Machine.Chain
