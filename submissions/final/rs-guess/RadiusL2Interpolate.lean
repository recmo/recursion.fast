import RadiusL2Value

namespace RadiusL2
open Finset RadiusHistory RadiusHistory.Deletion RadiusShorten
open scoped Classical
noncomputable section

theorem pair_zero (price : ℝ) (n : ℕ) : pairGain price n 0 = 0 := by
  have zero (r : ℕ) : tail n (r+1) 0 = 0 := by
    induction n with
    | zero => simp [tail]
    | succ n ih => simp [tail,ih]
  simp [pairGain,← tail_two,zero]

def outsidePair {ι : Type} (S : Finset ι) (price : ℝ) (i : ι) (c : ℕ) :=
  if i ∈ S then 0 else pair price c

namespace Selection
variable {α ι : Type} [Fintype ι] [Fintype α] {s : α → Finset ι} (P : Selection s target)

theorem interpolate (size : ∀ a, (s a).card = 590)
    {N : ℝ} (pos : 0 < N) (card : N ≤ P.A.card)
    (n : ℕ) (base inside price scale : ℝ) (hs : 0 ≤ scale)
    (hp : 0 ≤ price) (limit : price + bits (n.choose 2) ≤ 64)
    (bound : ∀ S, S = P.chosen.round.low ∨ S = P.chosen.round.high →
      ∀ xs : List α, xs.length = n → (∀ a ∈ xs, a ∈ P.A) →
        base + S.card*inside + (xs.map (credit (s:=s) S)).sum +
          pay (outsidePair S price) (retain s xs) ≤ 280) :
    P.value (score (base+n*bonus-(280+65*590*n.choose 2/N)) scale
      (pairGain price n) (fun _ => inside)) ≤ 0 := by
  apply P.rounded size hs _ _ (pair_zero price n)
    (fun S => n*P.labels (credit (s:=s) S))
  · apply (mul_le_mul_of_nonneg_left (P.bonus_bound size)
      (Nat.cast_nonneg (α:=ℝ) n)).trans
    unfold Round.mix
    exact le_of_eq (by ring)
  intro S hS
  have ok (j) : Stable n 65 (outsidePair S price j) := by
    by_cases hj : j ∈ S
    · intro c d h _
      simp only [outsidePair,hj,ite_true,sub_zero]
      exact mul_nonneg (by norm_num) (sub_nonneg.mpr (by exact_mod_cast h))
    rw [show outsidePair S price j = pair price by funext c; simp [outsidePair,hj]]
    exact Stable.pair (by norm_num) hp (limit.trans (by norm_num))
  have a := P.average size (by norm_num : (0:ℝ) ≤ 65) pos card n
    (base+S.card*inside) (credit (s:=s) S) (outsidePair S price) ok (bound S hS)
  have pay_le : P.siteSum (pairGain price n) (fun _ => inside) S ≤
      S.card*inside + ∑ j, iid P.weights n
        (fun xs => outsidePair S price j (Deletion.count (xs.map s) j)) := by
    rw [show (S.card:ℝ)*inside = ∑ j, if j ∈ S then inside else 0 by simp,
      ← sum_add_distrib]
    apply sum_le_sum
    intro j _
    by_cases hj : j ∈ S
    · have zero : iid P.weights n (fun _ => 0) = 0 := by
        simpa using iid_affine P.weights_mass n (fun _ => 0) 0 0
      simp [hj,outsidePair,zero]
    have h := expected_pair s P.weights_nn P.weights_mass price j n
    rw [P.freq_eq] at h
    simpa [outsidePair,hj] using h
  linarith only [a,pay_le]

end Selection
end
end RadiusL2
#print axioms RadiusL2.Selection.interpolate
