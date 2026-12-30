import RadiusSuffix

namespace RadiusShorten.Grouped
open RadiusHistory.Deletion
noncomputable section

def money (x : ℤ) := (x:ℝ) / U

theorem unit_pos : (0:ℝ) < U := by norm_num [U]

theorem money_le {x y : ℤ} (h : x ≤ y) : money x ≤ money y :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) unit_pos.le

theorem money_sub (x y : ℤ) : money (x-y) = money x - money y := by
  simp [money,sub_div]

theorem money_zero : money 0 = 0 := by simp [money]

theorem money_add (x y : ℤ) : money (x+y) = money x + money y := by
  simp [money,add_div]

theorem money_nat (x : ℕ) : money x = scaledLog x := by simp [money,scaledLog]

theorem money_bias : money bias = 64 := by norm_num [money,bias,U]

def Bid.terms (g : Bid) : Terms := ⟨100000000-g.r,g.r,g.beta,g.loss⟩

def Bid.price (g : Bid) (k f rank : ℕ) (s : ℤ) :=
  roundedPrice g.terms (-biasedLog rank) (scaledLog f)
    (biasedLog g.pairLog) (biasedLog g.oddsLog) (scaledLog (g.penalty k)) (money s)

theorem Bid.pair_eq (g : Bid) (k f rank : ℕ) (s : ℤ) :
    (g.price k f rank s).pair = money ((f:ℤ)+g.pairLog-bias+s) := by
  simp only [price,roundedPrice,biasedLog,money_add,money_sub,money_bias,money_nat]
  ring

theorem Bid.clip_eq (g : Bid) (k f rank : ℕ) (s : ℤ) :
    (g.price k f rank s).secondClip = money (g.second k f) := by
  simp only [price,roundedPrice,biasedLog,terms,second,money_add,money_sub,money_bias,money_nat]
  ring

variable {c : Limits} {k f rank : ℕ} {gs : List Bid}

def Limits.Good (c : Limits) (f rank : ℕ) :=
  c.high ≤ c.span ∧ 0 ≤ c.span ∧ 0 ≤ c.clip ∧ (rank:ℤ)+f ≤ bias

theorem valid_parts (h : valid c k f rank gs = true) :
    c.Good f rank ∧ (prices c k f gs).2 = true := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨⟨h.1.1.1.1,h.1.1.1.2,h.1.1.2,h.1.2⟩,h.2⟩

theorem first_pos (h : c.Good f rank) : 0 ≤ -biasedLog rank - scaledLog f := by
  have b := money_le h.2.2.2
  rw [money_add,money_nat,money_nat,money_bias] at b
  unfold biasedLog
  linarith

def Limits.cap (ok : c.Good f rank) : Cap :=
  ⟨money c.high,money c.span,-biasedLog rank-scaledLog f,money c.clip,money_le ok.1,
    money_zero ▸ money_le ok.2.1,first_pos ok,money_zero ▸ money_le ok.2.2.1⟩

theorem Within.cover {g : Bid} {s : ℤ} (h : Within c k f g s) (ok : c.Good f rank) :
    (Limits.cap ok).covers (g.price k f rank s) := by
  obtain ⟨upper,lower,small,large⟩ := h
  refine ⟨?_,?_,first_pos ok,le_rfl,?_,?_⟩
  · rw [Bid.pair_eq]
    exact money_le upper
  · rw [Bid.pair_eq]
    have b := money_le lower
    rw [money_sub,money_nat,money_sub] at b
    exact b
  · rw [Bid.clip_eq,← money_zero]
    exact money_le small
  · rw [Bid.clip_eq]
    exact money_le large

end
end RadiusShorten.Grouped
#print axioms RadiusShorten.Grouped.Within.cover
