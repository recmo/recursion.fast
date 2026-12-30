import RadiusGroupFold

namespace RadiusShorten.Grouped
open RadiusHistory RadiusChord Finset
noncomputable section

def Bid.firstPrice (g : Bid) (f : ℕ) (tail : ℤ) :=
  money ((f:ℤ)+g.pairLog-bias+tail+↑(g.count-1:ℕ)*g.miss)

def Bid.delta (g : Bid) := -money g.miss

def Bid.atIndex (g : Bid) (f : ℕ) (tail : ℤ) (i : Fin g.count) :=
  g.firstPrice f tail + i.val*g.delta

theorem Bid.slotPrice (g : Bid) (k f rank : ℕ) (tail : ℤ) (i : Fin g.count) :
    g.price k f rank (tail+↑(g.count-(i.val+1):ℕ)*g.miss) =
      ⟨g.atIndex f tail i,scaledLog g.beta,-biasedLog rank-scaledLog f,money (g.second k f)⟩ := by
  have eq : (g.price k f rank (tail+↑(g.count-(i.val+1):ℕ)*g.miss)).pair =
      g.atIndex f tail i := by
    rw [pair_eq,atIndex,firstPrice,delta]
    have hi := i.isLt
    rw [show g.count-(i.val+1) = g.count-1-i.val by omega,
      Int.natCast_sub (by omega : i.val ≤ g.count-1)]
    simp only [money,Int.cast_add,Int.cast_mul,Int.cast_sub,Int.cast_natCast,div_eq_mul_inv]
    ring
  have clip := g.clip_eq k f rank (tail+↑(g.count-(i.val+1):ℕ)*g.miss)
  rw [← eq,← clip]
  rfl

variable (g : Bid) (f : ℕ) (tail : ℤ)

def linearSite (x y : Fin g.count → ℝ) :=
  g.delta * (∑ i, i.val*(x i-y i)) + g.firstPrice f tail * (∑ i, x i) +
  (scaledLog g.beta-g.firstPrice f tail) * (∑ i, y i)

theorem linearSite_eq (x y : Fin g.count → ℝ) :
    linearSite g f tail x y =
      (∑ i, g.atIndex f tail i*x i) +
      (∑ i, (scaledLog g.beta-g.atIndex f tail i)*y i) := by
  simp only [linearSite,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold Bid.atIndex
  ring

variable {α ι : Type} [Fintype α] [Fintype ι] (P : Maximum α ι)

def scoreSite (k rank start : ℕ) (first second : ι → ℝ) (j : ι) :=
  let L := P.polynomial.law
  let u := fun r (i : Fin g.count) => L.tail (start+i.val) r j
  P.m * (linearSite g f tail (u 1) (u 2) +
    (-biasedLog rank-scaledLog f)*first j + money (g.second k f)*second j)

theorem group_lower (k rank start : ℕ) (first second : ι → ℝ)
    (one : avg P.p (fun j => P.m *
      ((∑ i : Fin g.count, g.atIndex f tail i*P.polynomial.law.tail (start+i.val) 1 j) +
      (-biasedLog rank-scaledLog f)*first j)) ≤ ∑ i : Fin g.count,
      Deletion.reward P (start+i.val) 1 k (g.atIndex f tail i) (-biasedLog rank-scaledLog f))
    (two : avg P.p (fun j => P.m *
      ((∑ i : Fin g.count, (scaledLog g.beta-g.atIndex f tail i)*P.polynomial.law.tail (start+i.val) 2 j) +
      money (g.second k f)*second j)) ≤ ∑ i : Fin g.count,
      Deletion.reward P (start+i.val) 2 k (scaledLog g.beta-g.atIndex f tail i) (money (g.second k f))) :
    avg P.p (scoreSite g f tail P k rank start first second) ≤
      groupAmount (slotPay P k f rank) start g tail := by
  simp only [groupAmount,slotPay,Bid.slotPrice,Deletion.slot,sum_add_distrib]
  apply le_trans _ (add_le_add one two)
  unfold avg
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro j _
  simp only [scoreSite,linearSite_eq]
  exact le_of_eq (by ring)

end
end RadiusShorten.Grouped
#print axioms RadiusShorten.Grouped.group_lower
