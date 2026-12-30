import RadiusL2InsideBits

namespace RadiusL2.Interpolation
open Finset RadiusShorten RadiusHistory.Deletion
open scoped Classical
noncomputable section

variable {ι α : Type} [Fintype ι] {t : ℕ} (P : Interpolation t)
    {s : α → Finset ι} {xs : List α} {F V : Type} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V]

def fixed (n : ℕ) :=
  n*(bits (1-P.g)+bits P.a) + t*101*(bits P.q-bits (1-P.q)) + 101*bits P.ρ

def cost := bits P.g - bits (1-P.g) - bits P.a + t*bits (1-P.q) - bits P.ρ

def takeMass (F : Type) [Fintype F] (R : Record s xs t) (S : Finset ι) :=
  (P.domainLaw ι).weight S * (P.creditMass R S * P.subtotal F R S)

theorem lower (R : Record s xs t) (S : Finset ι) {x : ι → F}
    {f : α → Fin 101 → V} (ok : Agrees x s f) :
    P.takeMass F R S ≤ P.experiment V x := by
  have dom : S ∈ (P.domainLaw ι).options := mem_powerset.mpr (subset_univ _)
  apply (mul_le_mul_of_nonneg_left (P.inside R ok S) ((P.domainLaw ι).pos _ dom).le).trans
  exact single_le_sum (f:=fun B => (P.domainLaw ι).weight B *
    (P.draws B).eval (P.run V B) x)
    (fun B h => mul_nonneg ((P.domainLaw ι).pos _ h).le
      ((P.draws B).nonneg (fun H _ => P.run_nn B H x))) dom

set_option maxRecDepth 4096 in
theorem large (R : Record s xs t) (S : Finset ι) {x : ι → F}
    {f : α → Fin 101 → V} (ok : Agrees x s f)
    (enough : ∀ a, 101 ≤ (s (R.label a) ∩ S).card)
    {base inside price : ℝ} (hb : base ≤ P.fixed (Fintype.card ι)) (hi : inside ≤ P.cost)
    (pr : price ≤ bits P.b + bits (factor F 101 P.fee) - bits P.a)
    (high : 280 < base + S.card*inside + (xs.map (Selection.credit (s:=s) S)).sum +
      pay (outsidePair S price) (retain s xs)) :
    (2:ℝ)^280 ≤ P.experiment V x := by
  have dom := (P.domainLaw ι).pos S (mem_powerset.mpr (subset_univ _))
  have cp := P.credit_pos R S enough
  have sp := P.sub_pos F R S
  have le : 101 ≤ S.card := (enough ⟨0,P.ht⟩).trans (card_le_card inter_subset_right)
  apply le_trans _ (P.lower R S ok)
  apply (bits_le (by positivity) (mul_pos dom (mul_pos cp sp))).mp
  rw [bits_pow,bits_two,Nat.cast_ofNat,mul_one,bits_mul dom (mul_pos cp sp),
    bits_mul cp sp,P.domain_bits,P.credit_bits R S enough,P.unit_bits S le]
  unfold fixed at hb
  unfold cost at hi
  linarith only [high,hb,mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α:=ℝ) S.card),
    P.subtotal_bits F R S le pr]

end
end RadiusL2.Interpolation
#print axioms RadiusL2.Interpolation.large
