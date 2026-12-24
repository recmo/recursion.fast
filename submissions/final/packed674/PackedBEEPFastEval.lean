import PackedBEEPKBasis
import PackedBEEPTerminal

namespace Packed674.BEEP
open Lvm Lvm6.Subfield32.Whir LeanVM.Parameters Polynomial Lvm6.Balanced
set_option maxHeartbeats 450000
set_option maxRecDepth 5000

theorem prefix_spec (x : FK) :
    let b := kBasis (roots16.extract 0 8).toList x
    b.size = 132 ∧ ∀ i < 132, Quad.C b[i]!.toBF64 = atom (Quad.C x.toBF64) i := by
  obtain ⟨len,read,_⟩ := root_spec 16
  have size : roots16.size = 16 := by rw [roots_eq]; exact len
  let rs := (roots16.extract 0 8).toList
  have sl : rs.length = 8 := by simp [rs,size]
  have h (j : Nat) (hj : j < rs.length) : rs[j]!.toBF64 = vanishingAt j (basisVec j) := by
    have hj' : j < roots16.size := by omega
    rw [getElem!_pos rs j hj]
    unfold rs
    rw [Array.getElem_toList,Array.getElem_extract]
    simp only [Nat.zero_add]
    rw [← getElem!_pos roots16 j hj',roots_eq]
    exact read j (by omega)
  obtain ⟨length,_,values⟩ := k_spec x _ sl.le h
  rw [sl] at length
  have hl : (kBasis rs x).size = 132 := length
  exact ⟨hl,fun i hi => values i (by rw [show (rs.foldl kStep (#[1],x)).1.size = 132 from hl]; exact hi)⟩

theorem eval132_spec (x : FK) (poly : Array FE2) (hp : poly.size = 132) :
    (eval132 x poly).toE2 = (terminalPoly poly).eval (Quad.C x.toBF64) := by
  obtain ⟨len,read⟩ := prefix_spec x
  change (kRun (roots16.extract 0 8) x poly).toE2 = _
  rw [kRun_eq,zip_sum FE2.mulK (fun r => Quad.C r.toBF64) FE2.toE2_mulK _ _ 0
    (by rw [Array.length_toList,hp,len]),FE2.toE2_zero,zero_add,Array.length_toList,hp,terminalPoly,message_at]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Array.getElem!_toList,Nat.zero_add,read i (Finset.mem_range.mp hi)]

end Packed674.BEEP
