import RadiusAlgebra
import Mathlib.Data.Finset.Powerset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace RadiusShorten
noncomputable section

theorem factorial_eq (n : ℕ) : factorial n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fac_succ,ih,Nat.factorial_succ,Nat.mul_comm]

def Represents (a : Fraction) (x : ℝ) : Prop :=
  0 < a.den ∧ (a.num : ℝ) = x * a.den

theorem Represents.mul {a b : Fraction} {x y : ℝ}
    (ha : Represents a x) (hb : Represents b y) : Represents (times a b) (x*y) := by
  refine ⟨Nat.mul_pos ha.1 hb.1, ?_⟩
  simp only [times,Nat.cast_mul,ha.2,hb.2]
  ac_rfl

theorem Represents.pow {a : Fraction} {x : ℝ}
    (ha : Represents a x) (n : ℕ) : Represents (power a n) (x^n) := by
  refine ⟨Nat.pow_pos ha.1, ?_⟩
  simp only [power,Nat.cast_pow,ha.2,mul_pow]

theorem fraction (n d : ℕ) (hd : 0 < d) : Represents ⟨n,d⟩ ((n:ℝ)/d) :=
  ⟨hd,(div_mul_cancel₀ _ (by positivity : (d:ℝ) ≠ 0)).symm⟩

theorem Represents.bill {a : Fraction} {y : ℝ} {loss cost beta x : ℕ}
    (ha : Represents a y) (ok : Pass (pricedLine a loss cost beta x)) :
    (2:ℝ)^cost * 2^(beta*x) ≤ y * 2^loss := by
  have pos : (0:ℝ) < a.den := by exact_mod_cast ha.1
  apply le_of_mul_le_mul_left _ pos
  have h := (Nat.cast_le (α := ℝ)).mpr ok
  simp only [pricedLine,times,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    ha.2,mul_one] at h
  rw [← mul_assoc,← mul_assoc,mul_comm (a.den : ℝ) y]
  exact h

variable {α : Type}

theorem subsets (H : Finset α) {k x c : ℕ} (size : H.card = k+x) (hc : c ≤ k) :
    Represents (choose k c x) ((H.powersetCard c).card : ℝ) := by
  refine ⟨Nat.mul_pos (fac_pos _) (fac_pos _),?_⟩
  simp only [choose,Finset.card_powersetCard,size,factorial_eq]
  have h := Nat.choose_mul_factorial_mul_factorial (show c ≤ k+x by omega)
  rw [mul_assoc] at h
  exact_mod_cast h.symm

theorem retained (H : Finset α) (c : ℕ) (mass : Finset α → ℝ) (q : ℝ)
    (each : ∀ I ⊆ H, I.card = c → q ≤ mass I) :
    (H.powersetCard c).card * q ≤ ∑ I ∈ H.powersetCard c, mass I := by
  rw [← nsmul_eq_mul,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro I hI
  obtain ⟨sub,card⟩ := Finset.mem_powersetCard.mp hI
  exact each I sub card

def ratioGain (k t j c : ℕ) : ℝ := ((c*U : ℕ) : ℝ) / ((k*U-t*j : ℕ) : ℝ)

def leftFactor (H : Finset α) (k t j : ℕ) : ℝ :=
  (H.powersetCard k).card * ratioGain k t j k ^ k

def rightFactor (H : Finset α) (k t j d r : ℕ) : ℝ :=
  (H.powersetCard (k-j)).card * ((d:ℝ)/r)^j * ratioGain k t j (k-j) ^ (k-j)

theorem tilt_pos {k j t : ℕ} (hj : j < k) (ht : t ≤ U) : 0 < k*U-t*j := by
  apply Nat.sub_pos_of_lt
  rw [Nat.mul_comm t]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ ht)
    (Nat.mul_lt_mul_of_pos_right hj (by decide : 0 < U))

theorem factors (H : Finset α) {k x t d r : ℕ} {row : Aux}
    (size : H.card = k+x) (hj : row.j < k) (ht : t ≤ U) (hr : 0 < r) :
    Represents (exactMix k t row ⟨d,r⟩ x)
      (leftFactor H k t row.j ^ (U-t) * rightFactor H k t row.j d r ^ t) := by
  have g (c : ℕ) := fraction (c*U) _ (tilt_pos hj ht)
  have l := (subsets H size (Nat.le_refl k)).mul ((g k).pow k)
  have w := ((subsets H size (Nat.sub_le k row.j)).mul ((fraction d _ hr).pow row.j)).mul
    ((g (k-row.j)).pow (k-row.j))
  exact (l.pow (U-t)).mul (w.pow t)

theorem subset_credit (H : Finset α) {p : Params} {t loss beta d r x : ℕ}
    (size : H.card = p.k+x) (ht : t ≤ U) (hr : 0 < r)
    (ok : ExactCredit p t loss beta d r x) :
    (2:ℝ)^(beta*x) ≤ ((H.powersetCard p.k).card : ℝ)^U * 2^(loss*U) ∨
    ∃ row ∈ p.rows, 0 < row.j ∧ row.j < p.k ∧ row.gap ≤ x ∧
      (2:ℝ)^((U-t)*555+t*row.bits) * 2^(beta*x) ≤
        (leftFactor H p.k t row.j ^ (U-t) * rightFactor H p.k t row.j d r ^ t) *
        2^(loss*U) := by
  rcases ok with h | ⟨row,mem,small,hj,gap,h⟩
  · left
    unfold plain at h
    simpa only [pow_zero,one_mul] using
      ((subsets H size (Nat.le_refl p.k)).pow U).bill h
  · exact .inr ⟨row,mem,small,hj,gap,(factors H size hj ht hr).bill h⟩

theorem normalize_aux {u t a b c e : ℕ} (ht : t ≤ u)
    (h : a^(u-t)*b^t ≤ c^u) :
    ((a:ℝ)/e)^(u-t)*((b:ℝ)/e)^t ≤ ((c:ℝ)/e)^u := by
  rw [div_pow,div_pow,div_pow,div_mul_div_comm,← pow_add,Nat.sub_add_cancel ht]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast h

theorem normalizer {k j t r d : ℕ} (hd : 0 < d) (hj : j < k) (ht : t ≤ U) :
    (1+(r:ℝ)/d*ratioGain k t j k)^(U-t) *
    (1+(r:ℝ)/d*ratioGain k t j (k-j))^t ≤ (1+(r:ℝ)/d)^U := by
  let h := k*U-t*j
  have hh : 0 < h := tilt_pos hj ht
  have e (c : ℕ) : 1+(r:ℝ)/d*ratioGain k t j c =
      ((d*h+r*c*U : ℕ):ℝ)/((d*h : ℕ):ℝ) := by
    change 1+(r:ℝ)/d*(((c*U : ℕ):ℝ)/h) = _
    push_cast
    field_simp
  have f : 1+(r:ℝ)/d = (((d+r)*h : ℕ):ℝ)/((d*h : ℕ):ℝ) := by
    push_cast
    field_simp
  rw [e,e,f]
  have tilt := RadiusTilt.tilt 24 k j t d r hj.le ht
  change (d*h+r*k*U)^(U-t)*(d*h+r*(k-j)*U)^t ≤ ((d+r)*h)^U at tilt
  exact normalize_aux ht tilt

theorem rank_price {W t D : ℕ} (h : RadiusLog.Bound D (2^64) W (15*D+49*t)) :
    (2:ℝ)^(15*D+49*t) * (W:ℝ)^D ≤ ((2:ℝ)^64)^D := by
  unfold RadiusLog.Bound at h
  exact_mod_cast h

theorem extension_price {n delta : ℕ} (hn : n ≤ 12582912) :
    (1/(2:ℝ)^15)^delta * (1-1/(2:ℝ)^15)^n * 2^(15*delta+555) ≥ 1 := by
  rw [show (1:ℝ)-1/2^15 = 32767/32768 by norm_num,
      show (2:ℝ)^15 = 32768 by norm_num,div_pow,div_pow,one_pow,div_mul_div_comm,one_mul,← pow_add,div_mul_eq_mul_div,ge_iff_le,
      le_div_iff₀ (by positivity),one_mul,mul_comm]
  exact_mod_cast RadiusTilt.extension n delta hn

/-- The extra rank reward pays for the two costs at the same weights. -/
theorem rank_cost {u t : ℕ} (ht : t ≤ u) {q : ℝ} (hq : 2^(15*u+49*t) ≤ q^u)
    (delta : ℕ) :
    (((2:ℝ)^15)^delta)^(u-t) * (((2:ℝ)^64)^delta)^t ≤ (q^delta)^u := by
  rw [← pow_mul q,mul_comm delta u,pow_mul q]
  apply le_trans _ (pow_le_pow_left₀ (by positivity) hq delta)
  rw [← pow_mul,← pow_mul,← pow_mul,← pow_mul,← pow_add,← pow_mul]
  apply le_of_eq
  congr 1
  have he : 15*(u-t)+64*t = 15*u+49*t := by omega
  rw [← he,add_mul]
  ring

theorem weighted_product (a b c d : ℝ) (u v : ℕ) :
    (a*b)^u*(c*d)^v = (a^u*c^v)*(b^u*d^v) := by
  rw [mul_pow,mul_pow]
  ac_rfl

theorem combine {u t bits m delta : ℕ} {a b l r q z y w : ℝ}
    (ht : t ≤ u) (hl : 0 ≤ l) (hr : 0 ≤ r)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 < q)
    (hz : 0 < z) (hy : 0 ≤ y) (hw : 0 ≤ w)
    (rank : 2^(15*u+49*t) ≤ q^u) (norm : y^(u-t)*w^t ≤ z^u)
    (left : a * (q^delta * z^m) ≤ l * 2^555 * (((2:ℝ)^15)^delta * y^m))
    (right : b * (q^delta * z^m) ≤ r * 2^bits * (((2:ℝ)^64)^delta * w^m)) :
    a^(u-t)*b^t ≤ (max l r)^u * 2^((u-t)*555+t*bits) := by
  have big := mul_le_mul (pow_le_pow_left₀ (by positivity) left (u-t))
    (pow_le_pow_left₀ (by positivity) right t) (by positivity) (by positivity)
  rw [weighted_product, ← pow_add, Nat.sub_add_cancel ht, weighted_product,
    weighted_product l, weighted_product (((2:ℝ)^15)^delta)] at big
  have normM : (y^m)^(u-t)*(w^m)^t ≤ (z^m)^u := by
    simpa only [mul_pow,← pow_mul,mul_comm m] using
      pow_le_pow_left₀ (by positivity) norm m
  have mx : l^(u-t)*r^t ≤ (max l r)^u := by
    have le := mul_le_mul (pow_le_pow_left₀ hl (le_max_left l r) (u-t))
      (pow_le_pow_left₀ hr (le_max_right l r) t) (by positivity) (by positivity)
    rwa [← pow_add,Nat.sub_add_cancel ht] at le
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (q^delta*z^m)^u)
  apply le_trans big
  rw [mul_pow (q^delta),pow_add,pow_mul,pow_mul (2:ℝ) t,
    ← pow_mul (2:ℝ) 555,← pow_mul (2:ℝ) bits,mul_comm 555,mul_comm bits,
    pow_mul (2:ℝ) (u-t),pow_mul (2:ℝ) t]
  exact mul_le_mul (mul_le_mul_of_nonneg_right mx (by positivity))
    (mul_le_mul (rank_cost ht rank delta) normM (by positivity) (by positivity))
    (by positivity) (by positivity)

def earned (a q z y : ℝ) (delta m cost bits : ℕ) :=
  a * (q^delta * z^m) / (2^bits * (((2:ℝ)^cost)^delta * y^m))

theorem earned_eq (a q z y : ℝ) (delta m cost bits : ℕ) (hy : 0 < y) :
    a * (q^delta * z^m) =
      earned a q z y delta m cost bits * 2^bits * (((2:ℝ)^cost)^delta * y^m) := by
  rw [mul_assoc (earned _ _ _ _ _ _ _ _)]
  exact (div_mul_cancel₀ _ (by positivity)).symm

theorem earn_bound {u t bits m delta B D : ℕ} {a b q z y w : ℝ}
    (ht : t ≤ u) (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 < q)
    (hz : 0 < z) (hy : 0 < y) (hw : 0 < w)
    (rank : 2^(15*u+49*t) ≤ q^u) (norm : y^(u-t)*w^t ≤ z^u)
    (price : (2:ℝ)^((u-t)*555+t*bits) * 2^B ≤ a^(u-t)*b^t * 2^D) :
    (2:ℝ)^B ≤ (max (earned a q z y delta m 15 555)
      (earned b q z w delta m 64 bits))^u * 2^D := by
  have cmp := combine ht (by unfold earned; positivity) (by unfold earned; positivity)
    ha hb hq hz hy.le hw.le rank norm
    (earned_eq a q z y delta m 15 555 hy).le (earned_eq b q z w delta m 64 bits hw).le
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^((u-t)*555+t*bits))
  apply le_trans price
  apply le_trans (mul_le_mul_of_nonneg_right cmp (by positivity : (0:ℝ) ≤ 2^D))
  exact le_of_eq (by ac_rfl)

def best (H : Finset α) (k t d r delta m : ℕ) (q : ℝ) (row : Aux) :=
  let z := 1+(r:ℝ)/d
  let y := 1+(r:ℝ)/d*ratioGain k t row.j k
  let w := 1+(r:ℝ)/d*ratioGain k t row.j (k-row.j)
  max (earned (leftFactor H k t row.j) q z y delta m 15 555)
      (earned (rightFactor H k t row.j d r) q z w delta m 64 row.bits)

theorem local_credit (H : Finset α) {p : Params} {t loss beta d r x W : ℕ}
    (size : H.card = p.k+x) (ht : t ≤ U) (hr : 0 < r) (hd : 0 < d) (hw : 0 < W)
    (rank : RadiusLog.Bound U (2^64) W (15*U+49*t))
    (ok : ExactCredit p t loss beta d r x) (delta m : ℕ) :
    (2:ℝ)^(beta*x) ≤ ((H.powersetCard p.k).card : ℝ)^U * 2^(loss*U) ∨
    ∃ row ∈ p.rows, 0 < row.j ∧ row.j < p.k ∧ row.gap ≤ x ∧
      (2:ℝ)^(beta*x) ≤ (best H p.k t d r delta m (2^64/W) row)^U * 2^(loss*U) := by
  rcases subset_credit H size ht hr ok with plainOk | ⟨row,mem,small,hj,gap,cert⟩
  · exact .inl plainOk
  refine .inr ⟨row,mem,small,hj,gap,?_⟩
  have rq : (2:ℝ)^(15*U+49*t) ≤ ((2:ℝ)^64/W)^U := by
    rw [div_pow,le_div_iff₀ (by positivity)]
    exact rank_price rank
  have g (c : ℕ) : 0 ≤ ratioGain p.k t row.j c := by unfold ratioGain; positivity
  apply earn_bound ht _ _ (by positivity) (by positivity) _ _ rq
    (normalizer hd hj ht) cert
  · unfold leftFactor
    have := g p.k
    positivity
  · unfold rightFactor
    have := g (p.k-row.j)
    positivity
  · have := g p.k
    positivity
  · have := g (p.k-row.j)
    positivity
end
end RadiusShorten
#print axioms RadiusShorten.local_credit
