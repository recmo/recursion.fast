import PackedBEEPRebuild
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

theorem rebuild_after_lower (k l : Fin 3) (next : k.val+1 = l.val)
    (e : BEEP.Early) (T : Tup E2 4) (I : Array Word) (s : St)
    (hs : X.Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (deg : DegLE (Recovery.degree l) T) (atMem : DecodedAt l T s.M)
    (ch : Challenges k e.block.challenges s.M)
    (high : ∀ i < highCount k, rdE2 s.M (highBase k+2*i) = highE e.tail i) :
    let t := semXIR I (.seq (lower l) (build k)) s
    X.Inv t.M ∧ Tables k e.block.challenges (e.result k l T) t.M ∧
      ∀ z, regs ≤ z → (z < RowFold.coeffBase ∨ 2^33+2^30 ≤ z) → rd t.M z = rd s.M z := by
  let a := semXIR I (lower l) s
  obtain ⟨inv,data,fr⟩ := lower_sem l T I s hs hz deg atMem
  have size : XB.mem6B ≤ a.M.size := by unfold a; rw [size_sem]; exact hz
  have coeff : RowFold.coeffBase ≤ Basis.lowBase := by decide
  have stop : Basis.slot l 32 ≤ 2^33+2^30 := by fin_cases l <;> decide
  have start : 2^33+2^30 ≤ highBase k := by unfold highBase; omega
  have ch' : Challenges k e.block.challenges a.M :=
    challenges_frame ch fun i h e => fr i h (.inl (e.trans_le coeff))
  have dim : lowCount k = 16*Basis.dim l := by
    fin_cases k <;> fin_cases l <;> first | rfl | (revert next; decide)
  have high' : ∀ i < highCount k, rdE2 a.M (highBase k+2*i) = highE e.tail i := by
    have reg : regs ≤ 2^33+2^30 := by decide
    intro i hi
    exact (rdE2_of_frame (fr _ (by omega) (.inr (by omega)))
      (fr _ (by omega) (.inr (by omega)))).trans (high i hi)
  obtain ⟨ok,tb,keep⟩ := rebuild_early k l e T I a inv size ch'
    (fun i hi => data i (dim ▸ hi)) high'
  rw [semXIR_seq]
  refine ⟨ok,tb,fun z hr span => ?_⟩
  exact (keep z hr (by omega)).trans (fr z hr (by omega))

end
end Packed674.Machine
