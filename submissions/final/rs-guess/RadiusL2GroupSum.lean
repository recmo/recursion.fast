import RadiusL2Boundary

namespace RadiusL2.Block
open RadiusHistory RadiusHistory.Law Finset RadiusCollect
noncomputable section

def price (a n : ℕ) (l h x y p err d : ℝ) :=
  let E := err+((1-ratio)*(nextHit (a+n-1) y-nextHit a x)^2+
    cost*(nextHit (a+n-1) l-nextHit a l)^2)/4
  let f := fun v => gain v p (mean a n l) (mean a n h) E d
  n*min (f (mean a n x)) (f (mean a n y))

theorem price_le (a : ℕ) {n : ℕ} (hn : 0 < n) {l h x y z p d : ℝ}
    (hl : l ∈ Set.Icc (0:ℝ) 1) (hx : 0 ≤ x) (xz : x ≤ z) (zy : z ≤ y) (hy : y ≤ 1)
    (side : p = 0 ∨ p = 1) (hd : 0 < d) (err : ℝ) :
    price a n l h x y p err d ≤
      ∑ i ∈ range n, gain (nextHit (a+i) z) p (nextHit (a+i) l) (nextHit (a+i) h) err d := by
  let v (r : ℝ) (i : Fin n) := nextHit (a+i.val) r
  have g := endpoints (w:=@weight n) (v:=v z) (l:=v l) (h:=v h)
    (fun i => by unfold weight; positivity) (mass hn)
    (fun i => (spread (a:=a) hx xz zy hy i).1)
    (fun i => (spread (a:=a) hx xz zy hy i).2)
    (fun i => (spread (a:=a) hl.1 le_rfl le_rfl hl.2 i).1)
    (fun i => (spread (a:=a) hl.1 le_rfl le_rfl hl.2 i).2)
    side hd (increase a n hx xz (zy.trans hy)) (increase a n (hx.trans xz) zy hy)
    (le_refl (mean a n l)) (le_refl (mean a n h)) (mean_le hn hl) err
  apply (mul_le_mul_of_nonneg_left g (Nat.cast_nonneg (α:=ℝ) n)).trans
  unfold avg weight v
  rw [← mul_sum,← mul_assoc,mul_one_div,div_self (by positivity : (n:ℝ) ≠ 0),one_mul]
  exact (Fin.sum_univ_eq_sum_range
    (fun i => gain (nextHit (a+i) z) p (nextHit (a+i) l) (nextHit (a+i) h) err d) n).le

end
end RadiusL2.Block
#print axioms RadiusL2.Block.price_le
