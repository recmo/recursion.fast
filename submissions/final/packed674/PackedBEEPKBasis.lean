import PackedBEEPKRun

namespace Packed674.BEEP
open Lvm Lvm6.Subfield32.Whir LeanVM.Parameters Polynomial Lvm6.Balanced
set_option maxHeartbeats 450000
set_option maxRecDepth 5000

theorem k_spec (x : FK) (rs : List FK) (hb : rs.length ≤ 8)
    (h : ∀ i, i < rs.length → rs[i]!.toBF64 = vanishingAt i (basisVec i)) :
    let st := rs.foldl kStep (#[1],x)
    st.1.size = min 132 (2^rs.length) ∧ st.2.toBF64 = vanishingAt rs.length x.toBF64 ∧
      ∀ i, i < st.1.size → Quad.C st.1[i]!.toBF64 = atom (Quad.C x.toBF64) i := by
  induction rs using List.reverseRecOn with
  | nil =>
    refine ⟨rfl,by simp [vanishingAt],?_⟩
    intro i hi
    have : i = 0 := by simpa using hi
    subst i
    simp [atom_zero,quad_cast]
  | append_singleton rs r ih =>
    simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add] at hb
    have prev (i : Nat) (hi : i < rs.length) : rs[i]!.toBF64 = vanishingAt i (basisVec i) := by
      have hh := h i (by simp; omega)
      rw [getElem!_pos _ _ (by simp; omega),List.getElem_append_left hi] at hh
      rw [getElem!_pos rs i hi]
      exact hh
    have hr : r.toBF64 = vanishingAt rs.length (basisVec rs.length) := by
      have hh := h rs.length (by simp)
      rw [getElem!_pos _ _ (by simp),List.getElem_append_right le_rfl] at hh
      simpa using hh
    let st := rs.foldl kStep (#[1],x)
    obtain ⟨len,ev,read⟩ := ih (by omega) prev
    have small : 2^rs.length ≤ 128 := Nat.pow_le_pow_right (by decide : 0 < 2) (show rs.length ≤ 7 by omega)
    change st.1.size = _ at len
    rw [min_eq_right (by omega)] at len
    change st.2.toBF64 = _ at ev
    let n := min st.1.size (132-st.1.size)
    let f := st.2*r⁻¹
    obtain ⟨size,lo,hi⟩ := stretch_read st.1 f n (min_le_left _ _)
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,List.length_append,List.length_cons,
      List.length_nil,Nat.zero_add]
    change (stretch st.1 f n).size = _ ∧ (st.2*st.2+r*st.2).toBF64 = _ ∧ _
    refine ⟨by rw [size,pow_succ]; unfold n; omega,?_,?_⟩
    · simp only [FK.toBF64_add,FK.toBF64_mul,hr,ev,vanishingAt_succ,pow_two]
    · intro i hit
      change i < (stretch st.1 f n).size at hit
      change Quad.C (stretch st.1 f n)[i]!.toBF64 = _
      rw [size] at hit
      by_cases lt : i < st.1.size
      · rw [lo i lt]
        exact read i lt
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show st.1.size ≤ i by omega)
      have jn : j < n := by omega
      have js : j < st.1.size := jn.trans_le (min_le_left _ _)
      have fj : Quad.C f.toBF64 = factorVal (Quad.C x.toBF64) rs.length := by
        simp only [f,FK.toBF64_mul,FK.toBF64_inv,ev,hr,factorVal,normVanishing,
          Polynomial.map_mul,map_C,eval_mul,eval_C,quad_cast,map_mul,map_inv₀]
        rw [mul_comm]
        simp only [eval_map_apply,eval_vanishing]
      have rj : Quad.C st.1[j]!.toBF64 = atom (Quad.C x.toBF64) j := read j js
      rw [hi j jn,FK.toBF64_mul,show ∀ a b : K, Quad.C (a*b) = Quad.C a * Quad.C b by
        intro a b; simp only [quad_cast,map_mul],rj,fj,len,atom_add _ (by omega) (by omega)]

end Packed674.BEEP
