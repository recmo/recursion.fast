import RadiusLogPrice
import Mathlib.Algebra.BigOperators.Intervals

namespace RadiusShorten.Grouped
open Finset
noncomputable section

variable {γ : Type} (len weight : γ → ℕ)

def add (acc : ℕ × ℕ) (g : γ) :=
  let rows := len g * (2*acc.1+len g-1) / 2
  (acc.1+len g,acc.2+weight g*rows)

def lookup (fallback : γ) : List γ → ℕ → γ
  | [], _ => fallback
  | g::gs, j => if j < len g then g else lookup fallback gs (j-len g)

theorem triangle (i n : ℕ) :
    n * (2*i+n-1) / 2 = ∑ j ∈ range n, (i+j) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [sum_add_distrib,sum_const,card_range,smul_eq_mul]
    have eq : (n+1)*(2*i+(n+1)-1) =
        ((n+1)*i + ∑ j ∈ range (n+1), j)*2 := by
      rw [add_mul _ _ 2,sum_range_id_mul_two,Nat.add_sub_cancel,
        show 2*i+(n+1)-1 = 2*i+n by omega]
      ring
    rw [eq,Nat.mul_div_cancel _ (by decide : 0 < 2)]

theorem account (fallback : γ) (gs : List γ) (i m : ℕ) :
    let a := gs.foldl (add len weight) (i,m)
    i ≤ a.1 ∧ a.2 = m + ∑ j ∈ range (a.1-i), (i+j)*weight (lookup len fallback gs j) := by
  induction gs generalizing i m with
  | nil => simp
  | cons g gs ih =>
    let rows := len g * (2*i+len g-1)/2
    let a := gs.foldl (add len weight) (i+len g,m+weight g*rows)
    have h : i+len g ≤ a.1 ∧ a.2 = m+weight g*rows +
        ∑ j ∈ range (a.1-(i+len g)), (i+len g+j)*weight (lookup len fallback gs j) :=
      ih _ _
    change i ≤ a.1 ∧ a.2 = m + ∑ j ∈ range (a.1-i), (i+j)*weight (lookup len fallback (g::gs) j)
    refine ⟨by omega,?_⟩
    rw [show a.1-i = len g + (a.1-(i+len g)) by omega,sum_range_add,h.2,add_assoc m]
    congr 1
    apply congrArg₂ (· + ·)
    · unfold rows
      rw [triangle,mul_comm,sum_mul]
      exact sum_congr rfl fun j hj => by rw [lookup,ite_eq_left (mem_range.mp hj)]
    · exact sum_congr rfl fun j _ => by
        rw [lookup,ite_eq_right (by omega : ¬ len g+j < len g),Nat.add_sub_cancel_left,add_assoc i]

theorem normalize (fallback : γ) (gs : List γ) {t m D : ℕ}
    (eq : gs.foldl (add len weight) (1,0) = (t,m)) (small : m < D) :
    emptyMass (fun i : Fin t => (weight (lookup len fallback gs (i.val-1)):ℝ)/D) =
      (↑(D-m:ℕ):ℝ)/D := by
  have h := account len weight fallback gs 1 0
  rw [eq] at h
  simp only [zero_add] at h
  have e : ∑ i ∈ range t, i * weight (lookup len fallback gs (i-1)) = m := by
    obtain ⟨le,rep⟩ := h
    cases t with
    | zero => omega
    | succ t =>
      rw [sum_range_succ']
      simpa [add_comm] using rep.symm
  have r : ∑ i ∈ range t, (i:ℝ) * (weight (lookup len fallback gs (i-1)):ℝ) = m := by
    exact_mod_cast e
  have pd : (0:ℝ) < D := by exact_mod_cast Nat.zero_lt_of_lt small
  unfold emptyMass
  simp_rw [← mul_div_assoc,div_eq_mul_inv]
  rw [← sum_mul,Fin.sum_univ_eq_sum_range
    (fun i => (i:ℝ)*(weight (lookup len fallback gs (i-1)):ℝ)) t,r,Nat.cast_sub small.le,
    sub_mul,mul_inv_cancel₀ pd.ne']

end
end RadiusShorten.Grouped
#print axioms RadiusShorten.Grouped.normalize
