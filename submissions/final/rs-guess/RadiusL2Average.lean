import RadiusL2Loss

namespace RadiusL2.Selection
open Finset RadiusHistory RadiusHistory.Deletion
open scoped Classical
noncomputable section

variable {α ι : Type} [Fintype ι] [Fintype α] {s : α → Finset ι}
    (P : Selection s target)

theorem support (n : ℕ) {f g : List α → ℝ}
    (h : ∀ xs, xs.length = n → (∀ a ∈ xs, a ∈ P.A) → f xs ≤ g xs) :
    iid P.weights n f ≤ iid P.weights n g := by
  induction n generalizing f g with
  | zero => exact h [] rfl (by simp)
  | succ n ih =>
    rw [iid,iid]
    apply sum_le_sum
    intro a _
    by_cases ha : a ∈ P.A
    · apply mul_le_mul_of_nonneg_left _ (P.weights_nn a)
      exact ih fun xs hx hm => h (a::xs) (by simp [hx]) (by simpa using And.intro ha hm)
    simp [weights,ha]

theorem collision : (∑ a, P.weights a ^ 2) = 1/P.A.card := by
  have eq (a : α) : P.weights a ^ 2 = P.weights a * (1/P.A.card) := by
    unfold weights
    split <;> ring
  simp only [eq,← sum_mul,P.weights_mass,one_mul]

theorem label_pay (n : ℕ) (g : α → ℝ) :
    iid P.weights n (fun xs => (xs.map g).sum) = n*P.labels g := by
  induction n with
  | zero => simp [iid]
  | succ n ih =>
    rw [iid]
    have step (a : α) : iid P.weights n (fun xs => ((a::xs).map g).sum) =
        1*g a+n*P.labels g := by
      have h := iid_affine P.weights_mass n (fun xs => (xs.map g).sum) 1 (g a)
      simpa [ih,add_comm] using h
    simp_rw [step]
    rw [affine P.weights_mass,P.uniform,Nat.cast_succ]
    ring

theorem site_pay (n : ℕ) (f : ι → ℕ → ℝ) :
    iid P.weights n (fun xs => pay f (xs.map s)) =
      ∑ j, iid P.weights n (fun xs => f j (Deletion.count (xs.map s) j)) := by
  let S := sample P.weights_nn P.weights_mass n
  rw [← S.law]
  unfold pay
  rw [avg_sum S.weights univ (fun j a => f j (Deletion.count ((S.path a).map s) j))]
  exact sum_congr rfl fun j _ => S.law (fun xs => f j (Deletion.count (xs.map s) j))

theorem average (size : ∀ a, (s a).card = 590)
    {r N : ℝ} (hr : 0 ≤ r) (pos : 0 < N) (card : N ≤ P.A.card)
    (n : ℕ) (base : ℝ) (g : α → ℝ) (f : ι → ℕ → ℝ) (ok : ∀ j, Stable n r (f j))
    (bound : ∀ xs : List α, xs.length = n → (∀ a ∈ xs, a ∈ P.A) →
      base + (xs.map g).sum + pay f (retain s xs) ≤ 280) :
    base + n*P.labels g +
      (∑ j, iid P.weights n (fun xs => f j (Deletion.count (xs.map s) j))) ≤
        280 + r*590*n.choose 2/N := by
  have cmp := P.support n
    (f := fun xs => 1*((xs.map g).sum + pay f (xs.map s))+base)
    (g := fun xs => r*590*(pairs xs:ℝ)+280) (by
      intro xs len mem
      have loss := repair s size hr xs f (len.symm ▸ ok)
      linarith only [loss,bound xs len mem])
  rw [iid_affine P.weights_mass,iid_affine P.weights_mass,iid_add,
    P.label_pay,P.site_pay,iid_pairs P.weights_mass,P.collision] at cmp
  have cmp' := div_le_div_of_nonneg_left (show 0 ≤ r*590*(n.choose 2:ℝ) by positivity) pos card
  simp only [← mul_div_assoc,mul_one] at cmp
  linarith only [cmp,cmp']

end
end RadiusL2.Selection
#print axioms RadiusL2.Selection.average
