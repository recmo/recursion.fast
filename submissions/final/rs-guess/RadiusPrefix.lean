import RadiusQuote

namespace RadiusShorten
open Finset RadiusHistory.Deletion
open scoped Classical
noncomputable section

variable {ι : Type} [Fintype ι]

theorem busy_next (xs : History ι) (s : Finset ι) :
    (busy (s::xs)).card = (busy xs).card + (twice xs s).card := by
  have eq : busy (s::xs) = busy xs ∪ twice xs s := by
    ext j
    rw [busy,mem_filter,mem_union,busy,mem_filter,twice,mem_filter,count]
    by_cases h : j ∈ s <;> simp [h]; omega
  rw [eq,card_union_of_disjoint]
  apply disjoint_left.mpr
  intro j hj he
  have := (mem_filter.mp hj).2
  have := (mem_filter.mp he).2
  omega

theorem hits_eq (xs : History ι) (s : Finset ι) :
    RadiusHistory.Deletion.hits 1 xs s = ↑((s ∩ busy xs).card + (twice xs s).card:ℕ) ∧
    RadiusHistory.Deletion.hits 2 xs s = (s ∩ busy xs).card := by
  have dis : Disjoint (s ∩ busy xs) (twice xs s) := by
    apply disjoint_left.mpr
    intro j hj he
    have := (mem_filter.mp (mem_inter.mp hj).2).2
    have := (mem_filter.mp he).2
    omega
  have two : univ.filter (fun j => j ∈ s ∧ 2 ≤ count xs j) = s ∩ busy xs := by
    ext j
    simp [busy,Nat.lt_iff_add_one_le]
  have one : univ.filter (fun j => j ∈ s ∧ 1 ≤ count xs j) = s ∩ busy xs ∪ twice xs s := by
    ext j
    by_cases h : j ∈ s <;> simp [busy,twice,h]; omega
  unfold RadiusHistory.Deletion.hits
  rw [← sum_filter,← sum_filter,one,two]
  simp [card_union_of_disjoint dis]

def prefixScore (R : Rates) (p : ℕ → Price) (P e : ℝ) (σ : ℕ → ℝ) (xs : History ι) :=
  (Fintype.card ι:ℝ) * bits e - (P*R.p.k+7) * (xs.length-1:ℕ) +
    RadiusHistory.Deletion.earned p R.p.k xs - (busy xs).card * σ xs.length

variable {R : Rates} {p : ℕ → Price} {P e : ℝ} {σ : ℕ → ℝ}

theorem prefix_next (xs : History ι) (s : Finset ι) (nonempty : xs ≠ [])
    {v : Terms} {F q : ℝ}
    (h : Quote R v (p xs.length) P F e q (σ xs.length) (σ (xs.length+1))) :
    prefixScore R p P e σ (s::xs) ≤ prefixScore R p P e σ xs +
      (twice xs s).card * bits (q/e) +
      increment R v (busy xs).card (s ∩ busy xs).card (twice xs s).card := by
  have len : 1 ≤ xs.length := List.length_pos_iff.mpr nonempty
  unfold prefixScore
  rw [RadiusHistory.Deletion.earned,busy_next,List.length_cons,Nat.add_sub_cancel,Nat.cast_sub len,Nat.cast_one,
    (hits_eq xs s).1,(hits_eq xs s).2]
  linarith only [h.step (busy xs).card (s ∩ busy xs).card (twice xs s).card]

variable {v : ℕ → Terms} {F : ℝ} {q : ℕ → ℝ}

theorem paid_prefix (xs : History ι)
    (prices : ∀ i < xs.length, 0 < i → Quote R (v i) (p i) P F e (q i) (σ i) (σ (i+1)))
    (he : 0 < e) {tail : ℝ} (ht : 0 < tail) :
    ∃ amount, Ledger R v xs tail amount ∧ 0 < pairMass e q xs * amount ∧
      prefixScore R p P e σ xs + bits tail ≤ bits (pairMass e q xs * amount) := by
  induction xs generalizing tail with
  | nil =>
    refine ⟨tail,rfl,mul_pos (pow_pos he _) ht,?_⟩
    rw [pairMass,bits_mul (by positivity) ht,bits_pow]
    simp [prefixScore,busy,count,RadiusHistory.Deletion.earned]
  | cons s xs ih =>
    rw [List.length_cons] at prices
    by_cases empty : xs = []
    · subst xs
      have z : twice [] s = ∅ := by ext; simp [twice,count]
      rw [pairMass,z,card_empty,pow_zero,mul_one,pairMass]
      refine ⟨tail,by simp [Ledger],mul_pos (pow_pos he _) ht,?_⟩
      rw [bits_mul (by positivity) ht,bits_pow]
      rw [prefixScore,busy_next,z]
      simp [busy,count,RadiusHistory.Deletion.earned,Price.pay,
        RadiusHistory.Deletion.hits]
    have price := prices xs.length (by omega) (List.length_pos_iff.mpr empty)
    let M := (busy xs).card
    let L := (s ∩ busy xs).card
    let d := (twice xs s).card
    let a := increment R (v xs.length) M L d
    let here := Real.exp ((bits tail+a)*Real.log 2)
    have pos : 0 < here := Real.exp_pos _
    have eq : bits here = bits tail + a := bits_amount _
    obtain ⟨amount,bill,large,low⟩ := ih (fun i hi => prices i (by omega)) pos
    have mass := div_pos price.mass he
    have step := prefix_next xs s empty price
    refine ⟨amount,?_,?_⟩
    · rw [Ledger,ite_eq_right empty]
      exact ⟨here,pos.le,cost_exact R _ price.odds M L d ht pos eq,bill⟩
    rw [pairMass,mul_right_comm]
    refine ⟨mul_pos large (pow_pos mass _),?_⟩
    rw [bits_mul large (pow_pos mass _),bits_pow]
    unfold a M L d at eq
    linarith only [step,eq,low]

theorem large_score (xs : History ι)
    (prices : ∀ i < xs.length, 0 < i → Quote R (v i) (p i) P F e (q i) (σ i) (σ (i+1)))
    (he : 0 < e) (last : σ xs.length = 0)
    (high : 280 ≤ Fintype.card ι * bits e - (P*R.p.k+7) * (xs.length-1:ℕ) +
      RadiusHistory.Deletion.earned p R.p.k xs) :
    Large R v e q xs := by
  obtain ⟨a,bill,pos,low⟩ := paid_prefix xs prices he zero_lt_one
  refine ⟨a,bill,?_⟩
  rw [← bits_le (by positivity) pos,bits_pow,bits_two]
  simp only [prefixScore,last,mul_zero,sub_zero,bits_one,add_zero] at low
  norm_num
  exact high.trans low

end
end RadiusShorten
#print axioms RadiusShorten.large_score
