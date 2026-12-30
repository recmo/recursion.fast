import RadiusBids
import RadiusMass

namespace RadiusShorten.Grouped

theorem checkPrices_sound (c : Limits) (k f : ℕ) (gs : List Bid)
    (hi : 0 ≤ c.high+bias) (sp : 0 ≤ c.span) (cl : 0 ≤ c.clip)
    (ok : (checkPrices (c.high+bias).toNat c.span.toNat c.clip.toNat k f gs).2 = true) :
    (prices c k f gs).2 = true ∧
    ((checkPrices (c.high+bias).toNat c.span.toNat c.clip.toNat k f gs).1:ℤ) =
      -(prices c k f gs).1 := by
  induction gs with
  | nil => exact ⟨rfl,rfl⟩
  | cons g gs ih =>
    simp only [checkPrices,Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq] at ok
    obtain ⟨⟨⟨⟨⟨⟨prev,count⟩,miss⟩,upper⟩,lower⟩,left⟩,right⟩ := ok
    obtain ⟨old,eq⟩ := ih prev
    have mul : (((g.count-1:ℕ)*(1073741824-g.missLog):ℕ):ℤ) =
        -((g.count-1:ℕ):ℤ)*g.miss := by
      rw [Nat.cast_mul,Nat.cast_sub miss]
      unfold Bid.miss bias
      push_cast
      ring
    simp only [prices,checkPrices,Bool.and_eq_true,decide_eq_true_eq]
    change _ ∧ (((_ + (g.count-1)*(1073741824-g.missLog) + (1073741824-g.missLog)):ℕ):ℤ)
      = -((prices c k f gs).1 + (g.count:ℤ)*g.miss)
    have count' : (g.count:ℤ)*g.miss = ((g.count-1:ℕ):ℤ)*g.miss + g.miss := by
      rw [Nat.cast_sub count,Nat.cast_one]
      ring
    simp only [Nat.add_eq,Nat.mul_eq,Nat.sub_eq] at upper lower left right
    rw [neg_mul] at mul
    rw [count']
    unfold Bid.second Bid.miss bias at *
    refine ⟨⟨⟨⟨⟨⟨old,by omega⟩,by omega⟩,by omega⟩,by omega⟩,by omega⟩,by omega⟩

theorem checkLimits_sound {c : Limits} {k f rank : Nat} {gs : List Bid}
    (h : checkLimits c k f rank gs = true) : valid c k f rank gs = true := by
  simp only [valid,checkLimits,Bool.and_eq_true,decide_eq_true_eq] at h ⊢
  obtain ⟨⟨⟨⟨⟨hi,le⟩,sp⟩,cl⟩,rk⟩,ok⟩ := h
  exact ⟨⟨⟨⟨le,sp⟩,cl⟩,rk⟩,(checkPrices_sound c k f gs hi sp cl ok).1⟩

end RadiusShorten.Grouped
