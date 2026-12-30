import RadiusCounts

namespace RadiusShorten
noncomputable section

def mask (odds : ℝ) (c m : ℕ) := odds^c / (1+odds)^m

theorem payment {f count o g q : ℝ} {k c : ℕ} (ho : 0 < o) (hg : 0 ≤ g)
    (num : f*o^k = count*(o*g)^c) (delta m cost bits : ℕ) :
    earned f q (1+o) (1+o*g) delta m cost bits * mask o k m =
      count * (mask (o*g) c m / (2^bits * ((2:ℝ)^cost)^delta)) * q^delta := by
  have hz : 0 < 1+o := by positivity
  have hy : 0 < 1+o*g := by positivity
  unfold earned mask
  field_simp
  simpa only [mul_assoc,mul_left_comm,mul_comm] using congrArg (· * q^delta) num

theorem odds_cancel {r d : ℕ} (hr : 0 < r) (hd : 0 < d) {j k : ℕ} (hj : j ≤ k) :
    ((d:ℝ)/r)^j * ((r:ℝ)/d)^k = ((r:ℝ)/d)^(k-j) := by
  conv_lhs => rhs; rw [← Nat.add_sub_of_le hj, pow_add]
  rw [← mul_assoc,← mul_pow,div_mul_div_cancel₀ (by positivity : (r:ℝ) ≠ 0),
    div_self (by positivity : (d:ℝ) ≠ 0),one_pow,one_mul]

variable {α : Type}

theorem left_num (H : Finset α) (k t j : ℕ) (o : ℝ) :
    leftFactor H k t j * o^k =
    (H.powersetCard k).card * (o*ratioGain k t j k)^k := by
  unfold leftFactor
  rw [mul_pow]
  ac_rfl

theorem right_num (H : Finset α) (t : ℕ) {k j d r : ℕ}
    (hr : 0 < r) (hd : 0 < d) (hj : j ≤ k) :
    rightFactor H k t j d r * ((r:ℝ)/d)^k =
    (H.powersetCard (k-j)).card * ((r:ℝ)/d*ratioGain k t j (k-j))^(k-j) := by
  unfold rightFactor
  rw [mul_pow,← odds_cancel hr hd hj]
  ring

theorem mask_sum (H : Finset α) (mass : Finset α → ℝ)
    {f o g q : ℝ} {k c delta m cost bits : ℕ}
    (ho : 0 < o) (hg : 0 ≤ g) (hq : 0 ≤ q)
    (num : f*o^k = (H.powersetCard c).card*(o*g)^c)
    (each : ∀ I ⊆ H, I.card = c →
      mask (o*g) c m / (2^bits * ((2:ℝ)^cost)^delta) ≤ mass I) :
    earned f q (1+o) (1+o*g) delta m cost bits * mask o k m ≤
      (∑ I ∈ H.powersetCard c, mass I) * q^delta := by
  rw [payment ho hg num]
  exact mul_le_mul_of_nonneg_right (retained H c mass _ each) (pow_nonneg hq _)

theorem branch_sum (H : Finset α) (left right : Finset α → ℝ)
    {k t d r m delta : ℕ} {q : ℝ} {row : Aux}
    (hr : 0 < r) (hd : 0 < d) (hj : row.j < k) (hq : 0 ≤ q)
    (basis : ∀ I ⊆ H, I.card = k →
      mask ((r:ℝ)/d*ratioGain k t row.j k) k m /
        (2^555 * ((2:ℝ)^15)^delta) ≤ left I)
    (short : ∀ I ⊆ H, I.card = k-row.j →
      mask ((r:ℝ)/d*ratioGain k t row.j (k-row.j)) (k-row.j) m /
        (2^row.bits * ((2:ℝ)^64)^delta) ≤ right I) :
    best H k t d r delta m q row * mask ((r:ℝ)/d) k m ≤
      max (∑ I ∈ H.powersetCard k, left I)
        (∑ I ∈ H.powersetCard (k-row.j), right I) * q^delta := by
  have ho : 0 < (r:ℝ)/d := by positivity
  have hg (c : ℕ) : 0 ≤ ratioGain k t row.j c := by unfold ratioGain; positivity
  have hn : 0 ≤ mask ((r:ℝ)/d) k m := by unfold mask; positivity
  have l := mask_sum H left ho (hg k) hq (left_num H k t row.j _) basis
  have s := mask_sum H right ho (hg (k-row.j)) hq (right_num H t hr hd hj.le) short
  unfold best
  rw [max_mul_of_nonneg _ _ hn,max_mul_of_nonneg _ _ (pow_nonneg hq delta)]
  exact max_le_max l s

end
end RadiusShorten
#print axioms RadiusShorten.branch_sum
