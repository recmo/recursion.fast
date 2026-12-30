import RadiusL2StarBits

namespace RadiusL2.Stars
open Finset RadiusShorten RadiusHistory.Deletion
open scoped Classical
noncomputable section

variable {ι : Type} [Fintype ι] {t : ℕ} (P : Stars t)
  {F V : Type} [Field F] [Fintype F] [AddCommGroup V] [Module F V]

def fixed (n : ℕ) := n*bits P.a - ((t-1:ℕ):ℝ)*101*bits P.ρ

variable {α : Type} {s : α → Finset ι} {xs : List α}

omit [Fintype ι] in
theorem log_cost (R : Record s xs t) (S : Finset ι) {X : ℝ} (hx : bits P.ρ ≤ X) :
    (xs.map (excessCost s S X)).sum ≤
      -(∑ j, (excess s S (R.label j):ℝ))*bits P.ρ := by
  rw [← R.total,neg_mul,sum_mul,← sum_neg_distrib]
  apply sum_le_sum
  intro j _
  unfold excessCost excess
  generalize (s (R.label j) ∩ S).card = n
  by_cases le : 101 ≤ n
  · have h : (0:ℝ) ≤ (n:ℝ)-101 := sub_nonneg.mpr (by exact_mod_cast le)
    rw [max_eq_right h,Nat.cast_sub le,Nat.cast_ofNat]
    linarith only [mul_le_mul_of_nonneg_right hx h]
  have h : (n:ℝ)-101 ≤ 0 := sub_nonpos.mpr (by exact_mod_cast (le_of_not_ge le))
  rw [max_eq_left h,Nat.sub_eq_zero_of_le (le_of_not_ge le)]
  simp

theorem large (R : Record s xs t) (S : Finset ι)
    {x : ι → F} {f : α → Fin 101 → V} (ok : Agrees x s f)
    {base X price : ℝ} (hb : base ≤ P.fixed (Fintype.card ι)) (hx : bits P.ρ ≤ X)
    (pr : price ≤ bits P.b+bits (factor F 101 P.fee)-bits P.a)
    {rs : List OptionRate} (costs : ∀ r ∈ rs, P.Costs r)
    (high : 280 < base + (xs.map (excessCost s S X)).sum +
      pay (prefixPay S price rs) (retain s xs)) :
    (2:ℝ)^280 ≤ P.experiment V x := by
  let g := factor F 101 P.fee
  have hg : 0 < g := div_pos (Nat.cast_pos.mpr Fintype.card_pos) (add_pos (by norm_num) P.positive)
  have cap := P.lower R S ok
  have e (i : ι) : bits P.a + prefixPay S price rs i (RadiusHistory.Deletion.count (retain s xs) i) ≤
      bits (P.localMass g (i ∈ S) (R.atSite i)) := by
    rw [← R.card_at]
    by_cases hi : i ∈ S <;> simpa [prefixPay,hi] using P.menu_bits hg pr (R.atSite i) (i ∈ S) rs costs
  have h := sum_le_sum (s:=univ) (fun i _ => e i)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ] at h
  apply le_trans _ cap
  have prod := prod_pos (s:=univ) (fun i _ => P.local_pos hg (i ∈ S) (R.atSite i))
  have pos := pow_pos P.rho_pos (debit R S)
  apply (bits_le (by positivity) (mul_pos (inv_pos.mpr pos) prod)).mp
  rw [bits_pow,bits_two,Nat.cast_ofNat,mul_one,bits_mul (inv_pos.mpr pos) prod,
    bit_inv pos,bits_pow,log_prod _ _ (fun _ _ => P.local_pos hg _ _)]
  rw [debit,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sum]
  unfold fixed at hb
  unfold pay at high
  linarith only [high,hb,h,P.log_cost R S hx]

theorem rare {T : Trial} (A : Stars T.n)
    (rate : (Fintype.card F : ℝ) = A.fee * A.ρ)
    {X price : ℝ} {rs : List OptionRate} (method : T.method = .stars X price rs)
    (hb : T.base ≤ A.fixed (Fintype.card ι)) (hx : bits A.ρ ≤ X)
    (pr : price ≤ bits A.b+bits (factor F 101 A.fee)-bits A.a)
    (costs : ∀ r ∈ rs, A.Costs r) : Rare V ι F T := by
  apply (A.under (V:=V) (ι:=ι) rate).tail (A.experiment_nn (V:=V))
  intro x hx'
  obtain ⟨α,s,f,B,ok,_,_,_,fail⟩ := (mem_filter.mp hx').2
  unfold Trial.bounded at fail
  push Not at fail
  obtain ⟨S,_,xs,len,_,high⟩ := fail
  unfold Trial.realized at high
  rw [method] at high
  obtain ⟨R⟩ := record_exists s xs len
  exact A.large R S ok hb hx pr costs high

end
end RadiusL2.Stars
#print axioms RadiusL2.Stars.rare
