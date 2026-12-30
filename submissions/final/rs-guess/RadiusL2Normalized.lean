import RadiusL2Odds

namespace RadiusL2.Plain
open Finset RadiusShorten RadiusCollect
noncomputable section

structure Pricing (t : ℕ) (b c r : ℝ) where
  R : Rates
  degree : R.p.k = 101
  v : RadiusShorten.Terms
  credit : Credit 101 590 v.beta
  late : b = (v.beta:ℝ)/U
  loss : v.loss = 0
  odds : 0 < v.odds
  z : ℝ
  zp : 0 < z
  P : ℝ
  F : ℝ
  upper : bits R.rho ≤ P
  lower : F ≤ bits R.factor
  ordered : F ≤ P
  pair : c+2*b ≤ F + bits z + 2*bits v.odds - t*bits (1+v.odds)
  clip : r+b ≤ F + bits v.odds

namespace Pricing
variable {t : ℕ} {b c r : ℝ} (C : Pricing t b c r)

def total := 1+C.z*nextHit t (C.v.odds/(1+C.v.odds))
def base (n : ℕ) := -(n:ℝ)*bits C.total - C.P*101*(t-1:ℕ)

theorem bill (n : ℕ) : ∃ B : Bill t, B.R.p.k = 101 ∧ B.p = price b c r ∧ C.base n = B.base n := by
  obtain ⟨e,he,eq,mass⟩ := norm C.odds C.zp t
  let q := fun i => e*(C.z*atom C.v.odds i)
  have hp (i) : 0 < q i := mul_pos he (mul_pos C.zp (by
    have := C.odds
    unfold atom
    positivity))
  have ok (i) : Quote C.R C.v (price b c r i) C.P C.F e (q i)
      (future C.v.odds t i) (future C.v.odds t (i+1)) := by
    refine ⟨C.odds,hp i,C.upper,C.lower,?_,?_,C.late,sub_nonneg.mpr C.ordered,C.clip,?_⟩
    · unfold future
      rw [Nat.cast_succ]
      exact le_of_eq (by ring)
    · change c+2*b ≤ C.F+bits (e*(C.z*atom C.v.odds i)/e)+_
      linarith only [C.pair,atom_bits C.odds C.zp he t i]
    rw [C.loss,Nat.cast_zero]
    exact mul_nonneg (by simp only [price]; linarith only [C.clip]) (by positivity)
  let B : Bill t := {
    R := C.R
    v := fun _ => C.v
    p := price b c r
    e := e
    q := q
    σ := future C.v.odds t
    P := C.P
    F := C.F
    credit := fun _ _ _ => by rw [C.degree]; exact C.credit
    positive := he
    mass := mass
    nonnegative := fun i _ => (hp i).le
    last := by simp [future]
    prices := fun i _ _ => ok i }
  refine ⟨B,C.degree,rfl,?_⟩
  have inv : C.total = e⁻¹ := by
    apply mul_left_cancel₀ he.ne'
    exact eq.trans (mul_inv_cancel₀ he.ne').symm
  dsimp only [base,B,Bill.base]
  rw [inv,bit_inv he,C.degree,Nat.cast_ofNat]
  ring

theorem rare {ι F V : Type} [Fintype ι] [Field F] [Fintype F] [AddCommGroup V] [Module F V]
    {T : Trial} (A : Pricing T.n b c r) (field : Fintype.card F = 2^64)
    {l h d : ℕ → ℝ} (method : T.method = .trimmed b c r l h d)
    (hb : T.base ≤ A.base (Fintype.card ι)) : Rare V ι F T := by
  obtain ⟨B,hk,eq,h⟩ := A.bill (Fintype.card ι)
  exact Plain.rare B field hk method eq (hb.trans_eq h)

end Pricing
end
end RadiusL2.Plain
#print axioms RadiusL2.Plain.Pricing.rare
