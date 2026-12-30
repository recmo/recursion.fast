import RadiusL2PlainScore

namespace RadiusL2.Plain
open Finset RadiusShorten RadiusHistory RadiusHistory.Deletion
open scoped Classical
noncomputable section

def price (b c r : ℝ) (_ : ℕ) : Price := ⟨c+2*b,b,0,r⟩

variable {ι : Type} [Fintype ι]

theorem star_count (b c : ℝ) (xs : History ι) :
    pay (fun _ => star b c) xs = (c+2*b)*(busy xs).card+b*extra 2 xs := by
  have rep (i : ι) : star b c (Deletion.count xs i) =
      (c+2*b)*(if 1 < Deletion.count xs i then 1 else 0) +
      b*((Deletion.count xs i-2:ℕ):ℝ) := by
    unfold star
    by_cases h : 2 ≤ Deletion.count xs i
    · rw [ite_eq_left h,ite_eq_left (show 1 < Deletion.count xs i from h),Nat.cast_sub h,
        Nat.cast_ofNat]
      ring
    simp [h,show ¬ 1 < Deletion.count xs i from h,Nat.sub_eq_zero_of_le (by omega :
      Deletion.count xs i ≤ 2)]
  unfold pay
  simp_rw [rep]
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  simp [busy,extra]

theorem trim_eq (b c r : ℝ) (xs : History ι) :
    trimPay b c r xs = Deletion.earned (price b c r) 101 xs := by
  unfold trimPay
  rw [star_count]
  induction xs with
  | nil => simp [busy,extra,Deletion.count,Deletion.earned]
  | cons s xs ih =>
    rw [busy_next,advance,Deletion.earned,Deletion.earned,← ih,(hits_eq xs s).1,(hits_eq xs s).2]
    simp only [Price.pay,latePrice,price,Nat.cast_add]
    ring

end
end RadiusL2.Plain
#print axioms RadiusL2.Plain.trim_eq
