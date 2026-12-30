import RadiusL2OutsideBits

namespace RadiusL2.Interpolation
open Finset RadiusShorten
open scoped Classical
noncomputable section

variable {ι α : Type} {t : ℕ} (P : Interpolation t)
    {s : α → Finset ι} {xs : List α} (R : Record s xs t) (S : Finset ι)

def creditMass := ∏ a, ((Record.choices s S 101 (R.label a)).card:ℝ)*P.unit S.card

set_option maxRecDepth 4096
theorem unit_pos : 0 < P.unit S.card :=
  mul_pos (pow_pos P.q0 _) (pow_pos (_root_.sub_pos.mpr P.q1) _)

theorem unit_bits (le : 101 ≤ S.card) :
    bits (P.unit S.card) = 101*bits P.q + ((S.card:ℝ)-101)*bits (1-P.q) := by
  rw [unit,bits_mul (pow_pos P.q0 _) (pow_pos (_root_.sub_pos.mpr P.q1) _),
    bits_pow,bits_pow,Nat.cast_sub le,Nat.cast_ofNat]

theorem domain_bits [Fintype ι] :
    bits ((P.domainLaw ι).weight S) =
      S.card*bits P.g + ((Fintype.card ι:ℝ)-S.card)*bits (1-P.g) := by
  simp only [domainLaw,Prior.bernoulli,card_univ]
  rw [bits_mul (pow_pos P.g0 _) (pow_pos (_root_.sub_pos.mpr P.g1) _),
    bits_pow,bits_pow,Nat.cast_sub (card_le_univ S)]

variable (enough : ∀ a, 101 ≤ (s (R.label a) ∩ S).card)
include enough

theorem choices_pos (a : Fin t) : (0:ℝ) < (Record.choices s S 101 (R.label a)).card := by
  rw [Record.choices,card_powersetCard]
  exact_mod_cast Nat.choose_pos (enough a)

theorem credit_pos : 0 < P.creditMass R S :=
  prod_pos fun a _ => mul_pos (choices_pos R S enough a) (P.unit_pos S)

theorem credit_bits :
    bits (P.creditMass R S) =
      (xs.map (Selection.credit (s:=s) S)).sum + t*bits (P.unit S.card) := by
  rw [creditMass,log_prod _ _ (fun a _ => mul_pos
    (choices_pos R S enough a) (P.unit_pos S)),R.credit_count]
  simp_rw [bits_mul (choices_pos R S enough _) (P.unit_pos S)]
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]

end
end RadiusL2.Interpolation
