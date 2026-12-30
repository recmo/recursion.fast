import RadiusAuxCash

namespace RadiusHistory.AuxDebit.Floor
open Finset
noncomputable section

namespace Offer

def upper (o : Offer) (c b : ℕ) : ℤ :=
  if o.t = c then 0 else o.J*(((b:ℤ)-c-1)*S+((o.t:ℤ)-b)*o.r)
def left (o : Offer) (c : ℕ) : ℤ := if o.t = c then o.J else 0
def right (o : Offer) (c : ℕ) : ℤ :=
  if o.t = c then 0 else o.J*((S:ℤ)-o.r)
def rate (o : Offer) : ℤ := S*(o.V:ℤ) + o.J*(o.r:ℤ)

theorem upper_eq (o : Offer) (c b : ℕ) :
    (o.upper c b:ℝ) = S*o.real.upper c b := by
  have p := sp
  by_cases ht : o.t = c <;> simp [upper,real,Trial.upper,ht]
  field_simp

theorem left_eq (o : Offer) (c : ℕ) : (o.left c:ℝ) = o.real.left c := by
  by_cases ht : o.t = c <;> simp [left,real,Trial.left,ht]

theorem right_eq (o : Offer) (c : ℕ) : (o.right c:ℝ) = S*o.real.right c := by
  have p := sp
  by_cases ht : o.t = c <;> simp [right,real,Trial.right,ht]
  field_simp

theorem rate_eq (o : Offer) : (o.rate:ℝ) = S*o.real.rate := by
  have p := sp
  simp [rate,real,Trial.rate]
  field_simp

end Offer

variable {ι : Type} (I : Finset ι) (q : ι → Offer) (c b s : ℕ)

def total : ℤ := ∑ i ∈ I, ((q i).J:ℤ)
def dc : ℤ := S*(∑ i ∈ I, (q i).left c) - total I q*s

theorem dc_eq :
    (dc I q c s:ℝ) = S*((∑ i ∈ I, (q i).real.left c) -
      (∑ i ∈ I, (q i).real.J)*((s:ℝ)/S)) := by
  have p := sp
  simp only [dc,total,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_sum,Offer.left_eq]
  simp only [Offer.real]
  field_simp

end
end RadiusHistory.AuxDebit.Floor
#print axioms RadiusHistory.AuxDebit.Floor.dc_eq
