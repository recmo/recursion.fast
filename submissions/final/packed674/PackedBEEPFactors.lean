import PackedBEEPRoots

namespace Packed674.BEEP
open Lvm Lvm6.Subfield32.Whir LeanVM.Parameters Polynomial
set_option maxHeartbeats 450000
set_option maxRecDepth 5000

def factorStep (st : FE2 × Array FE2) (r : FK) : FE2 × Array FE2 :=
  (st.1.sq + st.1.mulK r,st.2.push (st.1.mulK r⁻¹))

theorem factors_eq (z : FE2) : factors z = (roots16.toList.foldl factorStep (z,#[])).2 := by
  simp only [factors,Id.run,← Array.forIn_toList,List.forIn_pure_yield_eq_foldl,pure_bind]
  rfl

noncomputable def factorVal (z : E2) (i : Nat) : E2 :=
  ((normVanishing i).map (algebraMap K E2)).eval z

noncomputable def vanVal (z : E2) (i : Nat) : E2 :=
  ((vanishing i).map (algebraMap K E2)).eval z

theorem quad_cast (a : K) : Quad.C a = algebraMap K E2 a := rfl

theorem factor_run (z : FE2) (rs : List FK)
    (h : ∀ i, i < rs.length → rs[i]!.toBF64 = vanishingAt i (basisVec i)) :
    let st := rs.foldl factorStep (z,#[])
    st.2.size = rs.length ∧ st.1.toE2 = vanVal z.toE2 rs.length ∧
      ∀ i, i < rs.length → st.2[i]!.toE2 = factorVal z.toE2 i := by
  induction rs using List.reverseRecOn with
  | nil => simp [vanVal,vanishing_zero]
  | append_singleton rs r ih =>
    have prev (i : Nat) (hi : i < rs.length) : rs[i]!.toBF64 = vanishingAt i (basisVec i) := by
      have hh := h i (by simp; omega)
      rw [getElem!_pos _ _ (by simp; omega),List.getElem_append_left hi] at hh
      rw [getElem!_pos rs i hi]
      exact hh
    have hr : r.toBF64 = vanishingAt rs.length (basisVec rs.length) := by
      have hh := h rs.length (by simp)
      rw [getElem!_pos _ _ (by simp),List.getElem_append_right le_rfl] at hh
      simpa using hh
    let st := rs.foldl factorStep (z,#[])
    obtain ⟨len,ev,read⟩ := ih prev
    change st.2.size = rs.length at len
    change st.1.toE2 = _ at ev
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,List.length_append,List.length_cons,
      List.length_nil,Nat.zero_add]
    change (st.2.push (st.1.mulK r⁻¹)).size = _ ∧ (st.1.sq + st.1.mulK r).toE2 = _ ∧ _
    refine ⟨by rw [Array.size_push,len],?_,?_⟩
    · rw [FE2.toE2_add,FE2.toE2_sq,FE2.toE2_mulK,quad_cast,hr,ev]
      simp only [vanVal,vanishing_succ,Polynomial.map_mul,Polynomial.map_add,map_C,eval_mul,eval_add,eval_C]
      ring
    · intro i hi
      change (st.2.push (st.1.mulK r⁻¹))[i]!.toE2 = _
      rw [getElem!_pos _ _ (by rw [Array.size_push,len]; exact hi),Array.getElem_push]
      by_cases lt : i < rs.length
      · rw [dite_eq_left (by rw [len]; exact lt)]
        have hh : st.2[i]!.toE2 = factorVal z.toE2 i := read i lt
        rwa [getElem!_pos _ _ (by rw [len]; exact lt)] at hh
      · have : i = rs.length := by omega
        subst i
        rw [dite_eq_right (by rw [len]; omega),FE2.toE2_mulK,FK.toBF64_inv,quad_cast,hr,ev]
        simp only [factorVal,vanVal,normVanishing,Polynomial.map_mul,map_C,eval_mul,eval_C,map_inv₀]
        rw [mul_comm]

theorem factors_spec (z : FE2) (i : Nat) (hi : i < 16) :
    (factors z)[i]!.toE2 = factorVal z.toE2 i := by
  obtain ⟨len,read,_⟩ := root_spec 16
  have size : roots16.size = 16 := by rw [roots_eq]; exact len
  have h (j : Nat) (hj : j < roots16.toList.length) :
      roots16.toList[j]!.toBF64 = vanishingAt j (basisVec j) := by
    have hj' : j < roots16.size := by simpa using hj
    rw [getElem!_pos roots16.toList j hj,Array.getElem_toList,← getElem!_pos roots16 j hj',roots_eq]
    exact read j (by omega)
  rw [factors_eq]
  exact (factor_run z _ h).2.2 i (by simpa only [Array.length_toList,size] using hi)

end Packed674.BEEP
