import RadiusL2Round

namespace RadiusL2
open Finset
open scoped Classical
noncomputable section

abbrev target : ℝ := 1334*101/1000
theorem target_pos : 0 < target := by norm_num [target]

variable {α ι : Type} [Fintype ι] {s : α → Finset ι}

theorem per_label (P : Selection s target) (u : α) (hu : u ∈ P.A) :
    101 ≤ (s u ∩ P.chosen.round.low).card ∧ 101 ≤ (s u ∩ P.chosen.round.high).card := by
  have h : (101:ℝ) ≤ P.c u :=
    le_trans (by norm_num [target]) (P.minimum target_pos u hu)
  have cut := P.chosen.round.floor (s u) 101 (by simpa [Selection.c,count] using h)
  exact ⟨cut,cut.trans (P.chosen.round.adjacent (s u)).1⟩

theorem charge (P : Selection s target) :
    (∑ u ∈ P.A, max 0 (P.c u-101)) ≤ P.A.card*(3341*101/10000:ℝ) := by
  have h := P.excess target_pos (show (0:ℝ) < 101 by norm_num)
  have compare : 27*target^4 ≤ (256:ℝ)*101^3*(3341*101/10000) := by norm_num [target]
  apply (mul_le_mul_iff_right₀ (show (0:ℝ) < 256*101^3 by norm_num)).mp
  apply h.trans
  rw [mul_comm 27, mul_assoc (P.A.card:ℝ), mul_left_comm (256*101^3:ℝ)]
  exact mul_le_mul_of_nonneg_left compare (by positivity)

variable [Fintype α]

set_option maxRecDepth 8192 in
theorem size_test (P : Selection s target)
    (n : Fintype.card ι = 2752512) (many : 2^76 < Fintype.card α)
    (size : ∀ u, (s u).card = 590) :
    width P.chosen.p ≤ 2752512*target/590 ∧
    159503725 ≤ P.A.card ∧
    (width P.chosen.p ≤ 2*target ∨ 2552059616 ≤ P.A.card) := by
  let z : ι → ℝ := fun _ => target/590
  have total : (univ : Finset α).card*target ≤ ∑ u, count s z u := by
    have e (u : α) : count s z u = target := by simp [z,count,size]; ring
    simp [e]
  have opt := P.optimal univ z (fun _ => by norm_num [Set.mem_Icc,z,target]) total
  have eq : width z = 2752512*target/590 := by simp [width,z,n]; ring
  rw [card_univ,eq] at opt
  have small : (P.A.card:ℝ) ≤ Fintype.card α := by exact_mod_cast card_le_univ P.A
  have big : (2:ℝ)^76 < (Fintype.card α:ℝ) := by
    have e := Nat.cast_lt (α:=ℝ) |>.mpr many
    rw [Nat.cast_pow,Nat.cast_ofNat] at e
    norm_num at e ⊢
    exact e
  have pos : (0:ℝ) < Fintype.card α := by exact_mod_cast (show 0 < Fintype.card α from lt_trans (by positivity) many)
  have w := width_ge P.ne P.chosen
  have w0 := target_pos.le.trans w
  have bound (z : ℝ) (hz : 0 ≤ z) (le : z ≤ width P.chosen.p) :
      2^76*z^4 ≤ P.A.card*(2752512*target/590)^4 :=
    (mul_le_mul big.le (pow_le_pow_left₀ hz le 4) (by positivity) pos.le).trans opt
  refine ⟨?_,?_,?_⟩
  · have h := opt.trans (mul_le_mul_of_nonneg_right small (by positivity))
    have t := (mul_le_mul_iff_right₀ pos).mp h
    exact (pow_le_pow_iff_left₀ w0 (by norm_num [target]) (by decide : 4 ≠ 0)).mp t
  · have h := bound _ target_pos.le w
    have e : (159503725:ℝ) ≤ P.A.card := by
      unfold target at h
      linarith only [h]
    exact_mod_cast e
  · refine or_iff_not_imp_left.mpr fun wide => ?_
    have h := bound _ (by norm_num [target]) (le_of_not_ge wide)
    have e : (2552059616:ℝ) ≤ P.A.card := by
      unfold target at h
      linarith only [h]
    exact_mod_cast e

end
end RadiusL2
#print axioms RadiusL2.size_test
