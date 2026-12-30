import RadiusCapPrice

namespace RadiusShorten.Grouped
noncomputable section

def D : ℕ := 1000000000000000
def prob (x : ℕ) := (x:ℝ)/(D:ℝ)

theorem dp : 0 < (D:ℝ) := by norm_num [D]

theorem prob_pos {x : ℕ} (h : 0 < x) : 0 < prob x :=
  div_pos (Nat.cast_pos.mpr h) dp

theorem penalty_ok (g : Bid) {k : ℕ} (hk : 0 < k) :
    (g.loss:ℝ) ≤ scaledLog (g.penalty k) * k := by
  have prod : g.loss * U ≤ g.penalty k * k := by
    have e := Nat.mod_add_div (g.loss*U+k-1) k
    have l := Nat.mod_lt (g.loss*U+k-1) hk
    rw [mul_comm (g.penalty k)]
    change g.loss * U ≤ k*((g.loss*U+k-1)/k)
    omega
  rw [scaledLog,div_mul_eq_mul_div,le_div_iff₀ unit_pos]
  exact_mod_cast prod

structure Local (R : Rates) (empty : ℕ) (g : Bid) : Prop where
  pos : 0 < g.weight
  rpos : 0 < g.r
  small : g.r < 100000000
  pair : RadiusLog.Bound U (Nat.shiftLeft g.weight 64) empty g.pairLog
  miss : RadiusLog.Bound U (Nat.shiftLeft (100000000-g.r) 64) 100000000 g.missLog
  odds : RadiusLog.Bound U (Nat.shiftLeft g.r 64) (100000000-g.r) g.oddsLog
  upper : g.terms.upper R
  lower : g.terms.lower R

theorem Local.quote {R : Rates} {empty f rank : ℕ} {g : Bid}
    (h : Local R empty g) (he : 0 < empty) (hk : 0 < R.p.k)
    (fr : scaledLog f ≤ bits R.factor) (pr : bits R.rho ≤ -biasedLog rank)
    (s : ℤ) :
    Quote R g.terms (g.price R.p.k f rank s) (-biasedLog rank) (scaledLog f)
      (prob empty) (prob g.weight) (money (s+g.miss)) (money s) := by
  have hd := Nat.sub_pos_of_lt h.small
  have o : 0 < g.terms.odds := div_pos (Nat.cast_pos.mpr h.rpos) (Nat.cast_pos.mpr hd)
  have miss := h.miss
  have mask : RadiusLog.Bound U (Nat.shiftLeft (100000000-g.r) 64)
      (100000000-g.r+g.r) g.missLog := by
    rw [Nat.sub_add_cancel h.small.le]
    exact miss
  have pair : biasedLog g.pairLog ≤ bits (prob g.weight/prob empty) := by
    rw [prob,prob,div_div_div_cancel_right₀ dp.ne']
    exact biased_bound h.pos he h.pair
  rw [money_add,Bid.miss,money_sub,money_nat,money_bias]
  exact rounded_quote o (prob_pos h.pos) pr fr pair (miss_price hd h.rpos mask)
    (biased_bound h.rpos hd h.odds) (div_nonneg (Nat.cast_nonneg _) unit_pos.le)
    (penalty_ok g hk)

end
end RadiusShorten.Grouped
#print axioms RadiusShorten.Grouped.Local.quote
