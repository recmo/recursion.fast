import RadiusAuxRounded

namespace RadiusHistory.AuxDebit.Floor
open Finset
noncomputable section

def S : ℕ := 16777216
theorem sp : 0 < (S:ℝ) := by norm_num [S]

theorem divide {p q : ℤ} (hq : 0 < (q:ℝ)) :
    (↑(p/q:ℤ):ℝ) ≤ (p:ℝ)/q := by
  apply (le_div_iff₀ hq).mpr
  have pos : 0 < q := by exact_mod_cast hq
  exact_mod_cast Int.ediv_mul_le p pos.ne'

def support (m n l h z : ℕ) : ℤ :=
  if l = 0 then ((m:ℤ)*M*M)/(n*h)-M
  else (4*(m:ℤ)*M*M*(↑l+↑h-z))/(n*(↑l+↑h)^2)-M

theorem support_initial {n h : ℕ} (m : ℕ) (hn : 0 < n) (hh : 0 < h) :
    (support m n 0 h 0:ℝ) ≤ M*((m:ℝ)/n/x h-1) := by
  have p := mp
  rw [support,ite_eq_left rfl,Int.cast_sub,Int.cast_natCast]
  have d := divide (p := (m:ℤ)*M*M) (q := (n:ℤ)*h) (by positivity)
  push_cast at d
  apply le_trans (sub_le_sub_right d _)
  unfold x
  exact le_of_eq (by field_simp)

theorem support_point {n l : ℕ} (m h z : ℕ) (hn : 0 < n) (hl : 0 < l) :
    (support m n l h z:ℝ) ≤ M*(4*((m:ℝ)/n)*(x l+x h-x z)/(x l+x h)^2-1) := by
  have p := mp
  rw [support,ite_eq_right hl.ne',Int.cast_sub,Int.cast_natCast]
  have d := divide (p := 4*(m:ℤ)*M*M*(↑l+↑h-z)) (q := (n:ℤ)*(↑l+↑h)^2) (by positivity)
  push_cast at d
  apply le_trans (sub_le_sub_right d _)
  unfold x
  rw [← add_div,← sub_div]
  exact le_of_eq (by field_simp)

structure Offer where
  t : ℕ
  R : ℕ
  V : ℕ
  J : ℕ
  fee : ℤ
  r : ℕ

def Offer.real (o : Offer) : Trial :=
  ⟨o.t,o.R,o.V,o.J,value o.fee,o.r/(S:ℝ)⟩

def Offer.fixed (o : Offer) (c δ d : ℕ) : ℤ :=
  o.fee - o.J*(δ:ℤ) - if o.t = c then 0 else o.J*((o.t:ℤ)-c)*d

def Offer.coeff (o : Offer) (c : ℕ) : ℤ :=
  if o.t = c then 0 else o.J*((o.t:ℤ)-c-1)

theorem Offer.split (o : Offer) (c δ d : ℕ) (a : ℝ) :
    (o.fixed c δ d:ℝ) + (o.coeff c:ℝ)*(M*a) =
    M * o.real.cash a (x δ) (x d) c := by
  have p := mp
  by_cases ht : o.t = c <;>
    simp [fixed,coeff,real,Trial.cash,ht,x,value] <;> field_simp
  ring

structure Prices where
  p : ℕ
  y : ℕ
  h : ℕ
  l : ℕ

def Prices.real (v : Prices) : Cell.Dual :=
  ⟨S*(v.p:ℝ),S*(v.y:ℝ),S*(v.h:ℝ),S*(v.l:ℝ),by positivity,by positivity,by positivity⟩

def Prices.coeff (v : Prices) : ℤ := S*((v.l:ℤ)-v.y-v.h)

variable {ι : Type} (I : Finset ι) (q : ι → Offer) (v : Prices) (k m c δ d : ℕ)

def coeff : ℤ := S*((∑ i ∈ I, (q i).coeff c) + v.coeff)
def cash : ℤ := S*(∑ i ∈ I, (q i).fixed c δ d) + (coeff I q v c*M*k)/(m:ℤ)

theorem cash_bound (hm : 0 < m) :
    (cash I q v k m c δ d:ℝ) ≤ (S:ℝ)*M*
      ((∑ i ∈ I, (q i).real.cash (k/(m:ℝ)) (x δ) (x d) c) +
        (v.real.l-v.real.y-v.real.h)*(k/(m:ℝ))) := by
  have eq := sum_congr (s₁ := I) rfl (fun i _ => (q i).split c δ d (k/(m:ℝ)))
  rw [sum_add_distrib,← sum_mul,← mul_sum] at eq
  unfold cash
  rw [Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_sum]
  apply le_trans (add_le_add le_rfl (divide (by positivity)))
  unfold coeff Prices.coeff Prices.real
  push_cast
  simp only [div_eq_mul_inv] at eq ⊢
  linarith only [congrArg (fun z => (S:ℝ)*z) eq]

end
end RadiusHistory.AuxDebit.Floor
#print axioms RadiusHistory.AuxDebit.Floor.cash_bound
