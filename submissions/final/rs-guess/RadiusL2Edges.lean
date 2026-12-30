import RadiusL2Ready

namespace RadiusL2.Frame
open Finset
open scoped Classical
noncomputable section

variable {ι : Type} {t : ℕ} (A : Frame ι t)

theorem no_first : A.outgoing A.first = ∅ := by
  apply eq_empty_of_forall_notMem
  intro i hi
  obtain ⟨_,a,ha,_⟩ := mem_filter.mp hi
  exact Nat.not_lt_zero a.val ha

theorem dimension (k : ℕ) :
    (∑ j, freedom k A.outgoing j) + (∑ j, min k (A.outgoing j).card) =
      (t-1)*k := by
  have e (j) : freedom k A.outgoing j + min k (A.outgoing j).card =
      if j = A.first then 0 else k := by
    unfold freedom
    by_cases h : j = A.first
    · subst j
      rw [A.no_first]
      simp [first]
    have hn : j.val ≠ 0 := fun e => h (Fin.ext e)
    rw [ite_eq_right hn,ite_eq_right h]
    omega
  rw [← sum_add_distrib]
  simp_rw [e]
  have r (j : Fin t) : (if j = A.first then 0 else k) = if j ≠ A.first then k else 0 := by simp
  simp_rw [r,← sum_filter]
  rw [show univ.filter (fun j => j ≠ A.first) = univ.erase A.first by ext; simp]
  simp

variable [Fintype ι]

def senders (i : ι) := univ.filter fun j => i ∈ A.outgoing j
def slots (i : ι) := univ.filter fun j => i ∈ A.H j

omit [Fintype ι] in
theorem edges_at (i : ι) : (A.senders i).card = (A.slots i).card - 1 := by
  have mem (j) : j ∈ A.slots i ↔ i ∈ A.H j := by simp [slots]
  by_cases h : (A.slots i).Nonempty
  · let a := (A.slots i).min' h
    have ha : a ∈ A.slots i := min'_mem _ _
    have eq : A.senders i = (A.slots i).erase a := by
      ext j
      simp only [senders,mem_filter,mem_univ,true_and,outgoing,mem_erase]
      constructor
      · rintro ⟨hj,b,lt,hb⟩
        have le : a ≤ b := min'_le _ _ ((mem b).mpr hb)
        exact ⟨(le.trans_lt lt).ne', (mem j).mpr hj⟩
      rintro ⟨ne,hj⟩
      exact ⟨(mem j).mp hj, a,lt_of_le_of_ne (min'_le _ _ hj) ne.symm,(mem a).mp ha⟩
    rw [eq,card_erase_of_mem ha]
  have sub : A.senders i ⊆ A.slots i :=
    fun j hj => (mem j).mpr (mem_filter.mp (mem_filter.mp hj).2).1
  rw [not_nonempty_iff_eq_empty.mp h] at sub ⊢
  simp [subset_empty.mp sub]

theorem edges : (∑ j, (A.outgoing j).card) = ∑ i, ((A.slots i).card-1) := by
  simp_rw [← A.edges_at]
  have e (j) : (A.outgoing j).card = ∑ i, if i ∈ A.outgoing j then 1 else 0 := by simp
  simp_rw [e]
  rw [sum_comm]
  simp [senders]

end
end RadiusL2.Frame
#print axioms RadiusL2.Frame.edges
