import PackedExtForward

namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Nb Lvm6 Lvm6.CompactB Lvm6.X Lvm6.Balanced
open Lvm6.Tower32 Lvm6.Ring32 Lvm6.NodeB LeanVM.Parameters Polynomial
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8000
noncomputable section
open Basis

def target (k : Fin 3) : XIR :=
  .seq (convertTarget (stages k)) (reverseTarget k (bankAt (stages k)))

theorem target_static (l : Fin 3) :
    WF (target l) ∧ NoLoopT (target l) ∧ hasOut (target l) = false ∧
    sizeIR (target l) ≤ 45+stages l*1038 ∧
    ∀ t, cost (target l) t ≤ 17+stages l*(30+823*2^stages l)+26*RowFold.terms l := by
  obtain ⟨d,e,f,g,j⟩ := convertTarget_static _ (stages_bound l).1
  obtain ⟨k,m,n,o,p,_⟩ := reverseTarget_static l (bankAt (stages l))
  refine ⟨⟨d,k⟩,⟨e,m⟩,by simp [target,hasOut,f,n],?_,?_⟩
  · rw [target,sizeIR,o]; omega
  · intro t
    have hc := j t
    rw [show 29+823*2^stages l+1 = 30+823*2^stages l by omega] at hc
    rw [target,cost,p]; omega

theorem target_sem (l : Fin 3) (a : Nat → E2) (I : Array Word) (s : St)
    (hs : X.Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (read : ∀ i < 2^stages l, rdE2 s.M (lowBase+2*i) = pad (RowFold.terms l) a i) :
    let t := semXIR I (target l) s
    X.Inv t.M ∧ RowFold.Table l (message (RowFold.terms l) a) t.M ∧
    ∀ z, regs ≤ z → (z < RowFold.coeffBase ∨ 2^33+2^23 ≤ z) → rd t.M z = rd s.M z := by
  obtain ⟨hh,_,hb,_⟩ := stages_bound l
  let u := semXIR I (convertTarget (stages l)) s
  obtain ⟨hu,he,_,fr⟩ := layers_sem (forwardStage (stages l)) _ _ le_rfl (forwardStage_ok _ hh)
    I s hs hz _ read
  obtain ⟨hl,hr⟩ := bank_target l (stages l)
  have size : XB.mem6B ≤ u.M.size := by unfold u; rw [size_sem]; exact hz
  obtain ⟨ht,table,keep,_⟩ := reverseTarget_sem l _ I u hu size hl hr a
    (fun i hi => he.finish i (hi.trans_le hb))
  rw [target,semXIR_seq]
  refine ⟨ht,table,?_⟩
  intro z h hz'
  have e : RowFold.coeffBase + 2*RowFold.terms l ≤ lowBase := by fin_cases l <;> decide
  have b : lowBase + 2^19 + 2*2^17 ≤ 2^33+2^23 := by decide
  refine (keep z h (by omega)).trans (fr z h ?_)
  intro v hv
  obtain ⟨_,i,j,_⟩ := bank_limits _ (v+1) hh
  have := Nat.pow_le_pow_right (by decide : 0 < 2) hh
  omega

end
end Packed674.Machine
