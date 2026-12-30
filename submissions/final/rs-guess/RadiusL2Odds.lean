import RadiusL2PlainRare

namespace RadiusL2.Plain
open Finset RadiusShorten RadiusCollect
noncomputable section

def atom (o : ℝ) (i : ℕ) := o^2/(1+o)^(i+1)

theorem atom_step {o : ℝ} (ho : 0 < o) (i : ℕ) :
    nextHit (i+1) (o/(1+o)) = nextHit i (o/(1+o)) + i*atom o i := by
  have e : 1-o/(1+o) = 1/(1+o) := by field_simp; ring
  rw [next_step]
  unfold nextHit firstHit atom
  rw [e]
  cases i with
  | zero => simp
  | succ i =>
    rw [Nat.succ_sub_one,pow_succ,pow_succ (1+o),pow_succ (1+o),div_pow]
    field_simp
    ring

theorem atoms {o : ℝ} (ho : 0 < o) (t : ℕ) :
    (∑ i : Fin t, (i.val:ℝ)*atom o i.val) = nextHit t (o/(1+o)) := by
  induction t with
  | zero => simp [nextHit,firstHit]
  | succ t ih =>
    rw [Fin.sum_univ_castSucc,atom_step ho]
    exact congrArg (· + (t:ℝ)*atom o t) ih

theorem norm {o z : ℝ} (ho : 0 < o) (hz : 0 < z) (t : ℕ) :
    ∃ e : ℝ, 0 < e ∧ e*(1+z*nextHit t (o/(1+o))) = 1 ∧
      emptyMass (fun i : Fin t => e*(z*atom o i.val)) = e := by
  have hn : 0 ≤ nextHit t (o/(1+o)) := by
    rw [← atoms ho]
    apply sum_nonneg
    intro i _
    unfold atom
    positivity
  let e := (1+z*nextHit t (o/(1+o)))⁻¹
  have mul : e*(1+z*nextHit t (o/(1+o))) = 1 := inv_mul_cancel₀ (by positivity)
  refine ⟨e,by unfold e; positivity,mul,?_⟩
  have rep (i : Fin t) : (i.val:ℝ)*(e*(z*atom o i.val)) =
      e*(z*((i.val:ℝ)*atom o i.val)) := by ring
  unfold emptyMass
  simp_rw [rep]
  rw [← mul_sum,← mul_sum,atoms ho]
  linarith only [mul]

def future (o : ℝ) (t i : ℕ) := -((t:ℝ)-i)*bits (1+o)

theorem atom_bits {o z e : ℝ} (ho : 0 < o) (hz : 0 < z) (he : 0 < e) (t i : ℕ) :
    bits (e*(z*atom o i)/e) + future o t (i+1) =
      bits z + 2*bits o - t*bits (1+o) := by
  rw [mul_div_cancel_left₀ _ he.ne',atom,bits_mul hz (by positivity),
    bits_div (by positivity) (by positivity),bits_pow,bits_pow,Nat.cast_ofNat,future,Nat.cast_succ]
  ring

end
end RadiusL2.Plain
#print axioms RadiusL2.Plain.norm
