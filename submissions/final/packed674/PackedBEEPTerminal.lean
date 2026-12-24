import PackedBEEPEvaluate
import PackedBEEPInvariant

namespace Packed674.BEEP
open Lvm Lvm6.Subfield32.Whir LeanVM.Parameters Polynomial Lvm6.Balanced
open Lvm6.Balanced.Adaptive
set_option maxHeartbeats 450000
set_option maxRecDepth 5000
noncomputable section

def terminalPoly (poly : Array FE2) := Basis.message 132 (fun i => poly[i]!.toE2)

theorem terminal_eval (z : FE2) (poly : Array FE2) (hp : poly.size = 132) :
    (evaluate7 (factors z) 0 poly + overflow (factors z) 7 (poly.extract 128 132)).toE2 =
      (terminalPoly poly).eval z.toE2 := by
  rw [FE2.toE2_add,evaluate_spec z 0 (by decide) _ (by omega),overflow_spec _ _ (by decide),
    terminalPoly,show 132 = 128+4 by decide,message_at,message_at,Finset.sum_range_add,
    Finset.mul_sum]
  refine congrArg₂ (· + ·) ?_ ?_
  · simp only [pow_zero,one_mul]
  · refine Finset.sum_congr rfl fun j hj => ?_
    have lt := Finset.mem_range.mp hj
    have read : (poly.extract 128 132)[j]! = poly[128+j]! := by
      rw [getElem!_pos _ _ (by simp [hp]; omega),Array.getElem_extract,getElem!_pos poly _ (by omega)]
    have add : atom z.toE2 (128+j) = atom z.toE2 j * factorVal z.toE2 7 :=
      atom_add z.toE2 (v:=7) (i:=j) (by decide) (by omega)
    rw [read,add]
    ring

theorem terminal_passes {poly : Array FE2} (hp : poly.size = 132) {ss : Array Sample}
    (h : ss.all (fun s => terminalCheck s poly) = true) :
    passes ss.toList (fun _ : Fin 0 → Bool => terminalPoly poly) := by
  intro s hs
  obtain ⟨i,hi,eq⟩ := List.getElem_of_mem hs
  rw [Array.getElem_toList] at eq
  have check := Array.all_eq_true.mp h i (by simpa using hi)
  rw [eq] at check
  have e := eq_of_beq (Bool.and_eq_true_iff.mp check).2
  change (terminalPoly poly).eval s.z.toE2 = s.target.toE2
  rw [e,terminal_eval _ _ hp]

end
end Packed674.BEEP
