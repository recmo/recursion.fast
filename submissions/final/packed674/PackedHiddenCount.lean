import PackedJointPlan

namespace Packed674.Machine.HiddenCount
open RecursionFast Lvm.X Lvm6.Balanced Table PackedTable LatePoint Adaptive.DensePruning Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

-- #901 CombinedCert, with the full packed layer as the source of coordinates.
/-- Count completions by a witness set of b distinct positions. Different
positions can have different sets of accepting values. -/
theorem completion_count {ι : Type} [Fintype ι] (S : ι → Finset Coordinate)
    (b d : Nat) (hs : ∀ i, (S i).card ≤ d) (A : Finset (ι → Coordinate))
    (ha : ∀ x ∈ A, b ≤ (univ.filter fun i => x i ∈ S i).card) :
    A.card ≤ (Fintype.card ι).choose b * (d^b * (2^64)^(Fintype.card ι-b)) := by
  let T (J : Finset ι) (i : ι) := if i ∈ J then S i else univ
  let B (J : Finset ι) := Fintype.piFinset (T J)
  have cover : A ⊆ (powersetCard b univ).biUnion B := by
    intro x hx
    obtain ⟨J,hJ,hb⟩ := exists_subset_card_eq (ha x hx)
    refine mem_biUnion.mpr ⟨J,mem_powersetCard.mpr ⟨subset_univ _,hb⟩,?_⟩
    apply Fintype.mem_piFinset.mpr
    intro i
    by_cases hi : i ∈ J
    · simpa only [T,ite_eq_left hi] using (mem_filter.mp (hJ hi)).2
    · simp [T,hi]
  have bound (J : Finset ι) (hj : J ∈ powersetCard b univ) :
      (B J).card ≤ d^b * (2^64)^(Fintype.card ι-b) := by
    have hc := (mem_powersetCard.mp hj).2
    unfold B
    rw [Fintype.card_piFinset]
    refine (prod_le_prod (g := fun i => if i ∈ J then d else 2^64) ?_).trans ?_
    · intro i _
      by_cases hi : i ∈ J
      · simpa only [T,ite_eq_left hi] using hs i
      · simp [T,hi,Coordinate]
    · rw [prod_ite,prod_const,prod_const]
      have h := card_filter_add_card_filter_not (s := univ) (fun i => i ∈ J)
      simp only [filter_mem_eq_inter,univ_inter,card_univ,hc] at h ⊢
      rw [show (univ.filter fun i => i ∉ J).card = Fintype.card ι-b by omega]
  have hu := sum_le_card_nsmul _ (fun J => (B J).card) _ bound
  rw [card_powersetCard,card_univ,smul_eq_mul] at hu
  exact (card_le_card cover).trans (card_biUnion_le.trans hu)

theorem tail (k : Fin 3) (S : Position k → Finset Coordinate) (b : Nat)
    (hs : ∀ i, (S i).card ≤ 2^17) (A : Finset (Position k → Coordinate))
    (ha : ∀ x ∈ A, b ≤ (univ.filter fun i => x i ∈ S i).card) :
    A.card * 2^(24*b) ≤ Fintype.card (Position k → Coordinate) := by
  let n := Fintype.card (Position k)
  have hn : n ≤ 2^23 := by
    unfold n Position
    rw [Fintype.card_fin]
    fin_cases k <;> decide
  have h := completion_count S b (2^17) hs A ha
  rw [Fintype.card_fun,Fintype.card_fin]
  refine (Nat.mul_le_mul_right _ h).trans ?_
  change n.choose b * ((2^17)^b * (2^64)^(n-b)) * 2^(24*b) ≤ (2^64)^n
  by_cases hb : b ≤ n
  · have hc := (Nat.choose_le_pow n b).trans (Nat.pow_le_pow_left hn b)
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)).trans ?_
    rw [← pow_mul,← pow_mul,← pow_mul,← pow_mul,← pow_add,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · rw [Nat.choose_eq_zero_of_lt (by omega),zero_mul,zero_mul]
    exact Nat.zero_le _

attribute [local irreducible] keys PackedTable.projected
def uniform (k : Fin 3) : Block k [] ≃ (Position k → Coordinate) :=
  (iid k).trans ((Equiv.refl _).arrowCongr wordEquiv)

theorem lift (k : Fin 3) (A : Finset (Assignment keys)) (B : Finset (Position k → Coordinate))
    (b : Nat) (hb : B.card * b ≤ Fintype.card (Position k → Coordinate))
    (h : ∀ u ∈ A, (fun i => (coordinates u k i).toFin) ∈ B) :
    A.card * b ≤ Fintype.card (Assignment keys) := by
  let key : HiddenGroup k [] → ↥keys := groupKey
  have hinj : Function.Injective key := fun _ _ he => hiddenKey_injective (congrArg Subtype.val he)
  let f : (↥A × Block k []) → Assignment keys × ↥B :=
    fun p => (overlay key p.1.val p.2,⟨fun i => (coordinates p.1.val k i).toFin,h _ p.1.property⟩)
  have fi : Function.Injective f := by
    rintro ⟨⟨u,hu⟩,x⟩ ⟨⟨v,hv⟩,y⟩ he
    have q : overlay key u x = overlay key v y := congrArg Prod.fst he
    have e : uniform k (block k (PackedTable.projected [] u)) = uniform k (block k (PackedTable.projected [] v)) :=
      congrArg (fun p => p.2.val) he
    have same := (uniform k).injective e
    have uv : u = v := by
      funext a
      by_cases ha : ∃ i, key i = a
      · obtain ⟨i,rfl⟩ := ha
        exact (block_projected k u i).symm.trans ((congrFun same i).trans (block_projected k v i))
      · simpa only [overlay,dite_eq_right ha] using congrFun q a
    have xy : x = y := by
      rw [← overlay_apply key hinj u x,← overlay_apply key hinj v y,q]
    subst v y
    rfl
  have cnt := Fintype.card_le_of_injective f fi
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_coe,Fintype.card_coe,Fintype.card_congr (uniform k)] at cnt
  apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := Position k → Coordinate))
  rw [Nat.mul_right_comm]
  exact (Nat.mul_le_mul_right _ cnt).trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hb)

end
end Packed674.Machine.HiddenCount
