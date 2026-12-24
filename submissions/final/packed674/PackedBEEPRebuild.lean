import PackedBEEPCascade
import PackedExtLow

namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced RowFold Adaptive.DensePruning Finset Polynomial LeanVM.Parameters
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 7000

theorem challenges_frame {M N : Mem} {k : Fin 3} {cs : Array (FE2 × FE2)}
    (ch : Challenges k cs M)
    (fr : ∀ i, regs ≤ i → i < RowFold.coeffBase → rd N i = rd M i) : Challenges k cs N := by
  refine ⟨ch.1,fun j hj => ?_⟩
  have ha := (challenge_bounds k (k := j) hj).1
  have hb : challenge k j + 3 < RowFold.coeffBase := by
    unfold challenge RowFold.coeffBase
    omega
  exact ⟨(rdE2_of_frame (fr _ ha (by omega)) (fr _ (by omega) (by omega))).trans (ch.2 j hj).1,
    (rdE2_of_frame (fr _ (by omega) (by omega)) (fr _ (by omega) (by omega))).trans (ch.2 j hj).2⟩

theorem build_tables (k : Fin 3) (lo hi : Nat → E2) (I : Array Word) (s : St)
    (hs : X.Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    {cs : Array (FE2 × FE2)} (ch : Challenges k cs s.M)
    (low : ∀ i < lowCount k, rdE2 s.M (Basis.lowBase+2*i) = lo i)
    (high : ∀ i < highCount k, rdE2 s.M (highBase k+2*i) = hi i) :
    let t := semXIR I (build k) s
    X.Inv t.M ∧ Tables k cs (polynomial k lo hi) t.M ∧
      ∀ z, regs ≤ z → (z < RowFold.coeffBase ∨ 2^33+2^23 ≤ z) → rd t.M z = rd s.M z := by
  obtain ⟨inv,tab,fr⟩ := build_sem k lo hi I s hs hz low high
  exact ⟨inv,⟨challenges_frame ch (fun i a b => fr i a (.inl b)),tab⟩,fr⟩

theorem rebuild_last (e : BEEP.Execution) (I : Array Word) (s : St)
    (hs : X.Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (ch : Challenges 2 e.last.challenges s.M)
    (high : ∀ i < highCount 2, rdE2 s.M (highBase 2+2*i) = highE e.poly i) :
    let t := semXIR I (build 2) s
    X.Inv t.M ∧ Tables 2 e.last.challenges (BEEP.terminalPoly e.poly) t.M ∧
      ∀ z, regs ≤ z → (z < RowFold.coeffBase ∨ 2^33+2^23 ≤ z) → rd t.M z = rd s.M z := by
  have h := build_tables 2 (fun _ => 0) (highE e.poly) I s hs hz ch
    (by intro i hi; exact False.elim (Nat.not_lt_zero i hi)) high
  rw [polynomial_last] at h
  exact h

theorem rebuild_early (k l : Fin 3) (e : BEEP.Early) (T : Tup E2 4) (I : Array Word) (s : St)
    (hs : X.Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (ch : Challenges k e.block.challenges s.M)
    (low : ∀ i < lowCount k, rdE2 s.M (Basis.lowBase+2*i) = interleaved l T i)
    (high : ∀ i < highCount k, rdE2 s.M (highBase k+2*i) = highE e.tail i) :
    let t := semXIR I (build k) s
    X.Inv t.M ∧ Tables k e.block.challenges (e.result k l T) t.M ∧
      ∀ z, regs ≤ z → (z < RowFold.coeffBase ∨ 2^33+2^23 ≤ z) → rd t.M z = rd s.M z :=
  build_tables k (interleaved l T) (highE e.tail) I s hs hz ch low high

end
end Packed674.Machine
