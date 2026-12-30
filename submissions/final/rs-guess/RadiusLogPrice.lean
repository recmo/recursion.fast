import RadiusQuote

namespace RadiusShorten
noncomputable section

def scaledLog (p : ℕ) := (p:ℝ) / U
def biasedLog (p : ℕ) := scaledLog p - 64

theorem scaled_bound {a b p : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : RadiusLog.Bound U a b p) : scaledLog p ≤ bits ((a:ℝ)/b) := by
  have inequality : (2:ℝ)^p * (b:ℝ)^U ≤ (a:ℝ)^U := by
    exact_mod_cast (show 2^p * b^U ≤ a^U from h)
  have bound := (bits_le (by positivity) (by positivity)).mpr inequality
  rw [bits_mul (by positivity) (by positivity),bits_pow,bits_two,bits_pow,bits_pow] at bound
  rw [scaledLog,bits_div (by positivity) (by positivity),div_le_iff₀ (by norm_num [U])]
  linarith only [bound]

theorem biased_bound {a b p : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : RadiusLog.Bound U (Nat.shiftLeft a 64) b p) : biasedLog p ≤ bits ((a:ℝ)/b) := by
  change RadiusLog.Bound U (a <<< 64) b p at h
  rw [Nat.shiftLeft_eq] at h
  have g := scaled_bound (by positivity) hb h
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,bits_div (by positivity) (by positivity),
    bits_mul (by positivity) (by positivity),bits_pow,bits_two] at g
  rw [biasedLog,bits_div (by positivity) (by positivity)]
  norm_num at g
  linarith only [g]

theorem miss_price {d r p : ℕ} (hd : 0 < d) (hr : 0 < r)
    (h : RadiusLog.Bound U (Nat.shiftLeft d 64) (d+r) p) :
    biasedLog p ≤ -bits (1+(r:ℝ)/d) := by
  have g := biased_bound hd (by omega) h
  have eq : (d:ℝ)/(↑(d+r:ℕ)) = 1/(1+(r:ℝ)/d) := by
    rw [Nat.cast_add]
    field_simp
  rw [eq,bits_div (by norm_num) (by positivity),bits_one,zero_sub] at g
  exact g

theorem inverse_rank_price {w p : ℕ} (hw : 0 < w)
    (h : RadiusLog.Bound U (Nat.shiftLeft w 64) (2^64) p) :
    bits ((2:ℝ)^64/w) ≤ -biasedLog p := by
  have g := biased_bound hw (by positivity) h
  rw [Nat.cast_pow,Nat.cast_ofNat,bits_div (by positivity) (by positivity)] at g
  rw [bits_div (by positivity) (by positivity)]
  linarith only [g]

open RadiusHistory.Deletion

def roundedPrice (v : Terms) (P F pair odds loss suffix : ℝ) : Price :=
  ⟨F+pair+suffix, scaledLog v.beta, P-F, F+odds-scaledLog v.beta-loss⟩

theorem rounded_quote {R : Rates} {v : Terms} {P F e q pair odds loss miss suffix : ℝ}
    (ho : 0 < v.odds) (hq : 0 < q)
    (hr : bits R.rho ≤ P) (hf : F ≤ bits R.factor)
    (hp : pair ≤ bits (q/e)) (hm : miss ≤ -bits (1+v.odds))
    (hl : odds ≤ bits v.odds) (pos : 0 ≤ loss) (cover : v.loss ≤ loss * R.p.k) :
    Quote R v (roundedPrice v P F pair odds loss suffix) P F e q (suffix+miss) suffix := by
  refine ⟨ho,hq,hr,hf,by linarith only [hm],?_,rfl,le_rfl,?_,?_⟩
  · exact add_le_add_left (add_le_add_right hp _) _
  · simp only [roundedPrice]
    linarith only [hl,pos]
  · apply cover.trans
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    simp only [roundedPrice]
    linarith only [hl]

end
end RadiusShorten
#print axioms RadiusShorten.rounded_quote
