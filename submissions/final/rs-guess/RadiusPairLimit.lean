import RadiusPairRoute
import RadiusThreshold

namespace RadiusHistory.AuxDebit.PairCheck
open Finset
open scoped Classical
noncomputable section

def Threshold (k m n L bits : ℕ) : Prop :=
  0 < k ∧ 0 < m ∧ 0 < n ∧ 0 < L ∧ m ≤ 2^48 ∧ m*m ≤ k*n ∧
  (2^48)^1*(k*n)^L < (2^bits)^1*(m*m)^L

instance (k m n L bits : ℕ) : Decidable (Threshold k m n L bits) := by
  unfold Threshold
  infer_instance

variable {α ι : Type} [Fintype α] [Fintype ι]
    {tab k m n L bits : ℕ} {bs : List Book} (s : α → Finset ι)

/-- The only remaining obligation is to upper-bound each individual trial
on the restricted law. This includes the atom cap for deleting repeats. -/
def Affordable (s : α → Finset ι) (k m : ℕ) (bs : List Book) :=
  ∀ {β : Type} [Fintype β] (e : β → α), Function.Injective e →
    ∀ P : Maximum β ι, P.s = s ∘ e → P.m = m →
      (∀ u, P.w u ≤ 1/(2^48:ℝ)) → ∀ B ∈ bs, ∀ r ∈ B.trials, r.score P (k/(m:ℝ)) ≤ 0

theorem limit (test : Threshold k m n L bits) (route : Route tab k m n L 2 bs)
    (htab : validTable tab L 1025 = true) (sites : Fintype.card ι = n)
    (size : ∀ u, (s u).card = m) (pairs : ∀ u v, v ≠ u → (s u ∩ s v).card < k)
    (upper : Affordable s k m bs) : Fintype.card α ≤ 2^bits := by
  by_contra! many
  obtain ⟨hk,hm,hn,hL,cap,inside,price⟩ := test
  let T := (k:ℝ)/m
  have pm : 0 < (m:ℝ) := by positivity
  have pn : 0 < (n:ℝ) := by positivity
  have pt : 0 < T := by unfold T; positivity
  have total : (Fintype.card ι:ℝ)*((m:ℝ)/n) = m := by rw [sites,mul_div_cancel₀ _ pn.ne']
  have feasible : (fun _ => (m:ℝ)/n) ∈ caps s (m*T) := by
    intro u
    rw [sum_const,nsmul_eq_mul,size]
    apply mul_le_mul_of_nonneg_left _ pm.le
    apply (div_le_div_iff₀ pn pm).mpr
    exact_mod_cast inside
  obtain ⟨Q,gt⟩ := choose (by positivity) total (caps_closed _ _) feasible
    hm hL (by decide : 0 < 1) size (Nat.cast_nonneg _) (Nat.cast_lt.mpr many)
  have small : RadiusHistory.base L 1 T < (1/(2^48:ℝ))*Q.Z := by
    rw [one_div,← div_eq_inv_mul]
    apply (lt_div_iff₀' (by norm_num : (0:ℝ) < 2^48)).mpr
    apply lt_trans _ gt
    simpa only [T,Nat.cast_pow,Nat.cast_ofNat] using threshold (by decide : 0 < 1) hm hn price
  have margin : (k:ℝ)-1+m*(1/(2^48:ℝ)) ≤ m*T := by
    have le : (m:ℝ) ≤ 2^48 := by exact_mod_cast cap
    unfold T
    rw [mul_div_cancel₀ _ pm.ne']
    linarith
  have kr : 0 ≤ (k:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hk)
  have overlap (u v) (ne : v ≠ u) : ((s u ∩ s v).card:ℝ) ≤ (k:ℝ)-1 := by
    apply le_sub_iff_add_le.mpr
    exact_mod_cast pairs u v ne
  let P := Q.auxiliary pt kr margin small overlap
  have atom (u : Q.Support) : P.w u ≤ 1/(2^48:ℝ) :=
    ((div_lt_iff₀ Q.Z0).mpr ((Q.upper u.val pt (Q.feasible.1 _)).trans_lt small)).le
  have freq : avg P.p P.polynomial.law.y ≤ T := by
    rw [← P.site_mean]
    apply le_trans (b := ∑ u, P.w u*T)
    · apply sum_le_sum
      intro u _
      apply mul_le_mul_of_nonneg_left _ (P.pos u).le
      change (∑ j ∈ s u.val, frequency (fun u : Q.Support => Q.w u.val)
        (fun u => s u.val) j)/(m:ℝ) ≤ T
      rw [Q.hits,div_le_iff₀' pm]
      exact (Q.strict pt kr margin small overlap u.val).le
    · rw [← sum_mul,P.mass,one_mul]
  have eta : P.polynomial.law.eta ≤ 1/(L:ℝ) := by
    change (↑(1:ℕ):ℝ)/L ≤ 1/(L:ℝ)
    simp
  obtain ⟨B,hB,r,hr,win⟩ := Route.wins P route htab eta
    (by rw [mul_comm]; exact total.le) freq
  exact win.not_ge (upper Subtype.val Subtype.val_injective P rfl rfl atom B hB r hr)

end
end RadiusHistory.AuxDebit.PairCheck
#print axioms RadiusHistory.AuxDebit.PairCheck.limit
