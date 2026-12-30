import RadiusMaximum
import RadiusMidpoint
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

namespace RadiusHistory
open Finset Filter Topology
open scoped Classical
noncomputable section
variable {α ι : Type} [Fintype α] [Fintype ι]

def rootMass (s : α → Finset ι) (A H : ℕ) (x : ι → ℝ) (u : α) : ℝ :=
  ((∏ j ∈ s u, x j)^A) ^ (H : ℝ)⁻¹

variable {s : α → Finset ι} {m A B H : ℕ} {K : Set (ι → ℝ)} {x : ι → ℝ}

omit [Fintype α] [Fintype ι] in
theorem root_nonneg (hx : ∀ i, 0 ≤ x i) (u : α) :
    0 ≤ rootMass s A H x u :=
  Real.rpow_nonneg (pow_nonneg (prod_nonneg fun j _ => hx j) A) _

omit [Fintype α] [Fintype ι] in
theorem root_graph (hx : ∀ i, 0 ≤ x i) (hH : 0 < H) (u : α) :
    rootMass s A H x u ^ H = (∏ j ∈ s u, x j)^A :=
  Real.rpow_inv_natCast_pow (pow_nonneg (prod_nonneg fun j _ => hx j) A) hH.ne'

def region (K : Set (ι → ℝ)) (m : ℕ) :=
  {x ∈ K | (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = (m:ℝ)}

theorem compact_region (hK : IsClosed K) : IsCompact (region K m) := by
  apply (isCompact_Icc (a := (0 : ι → ℝ)) (b := fun _ => (m:ℝ))).of_isClosed_subset
  · change IsClosed (K ∩ ({x | ∀ i, 0 ≤ x i} ∩ {x | (∑ i, x i) = (m:ℝ)}))
    apply hK.inter
    apply IsClosed.inter
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    · exact isClosed_eq (by fun_prop) continuous_const
  · rintro x ⟨_,hx,hm⟩
    exact ⟨hx,fun i => (single_le_sum (fun j _ => hx j) (mem_univ i)).trans_eq hm⟩

def objective (s : α → Finset ι) (A H : ℕ) (x : ι → ℝ) :=
  ∑ u, rootMass s A H x u

theorem attain (s : α → Finset ι) (A H : ℕ)
    (hK : IsClosed K) (h : x ∈ region K m) :
    ∃ z ∈ region K m, IsMaxOn (objective s A H) (region K m) z := by
  apply (compact_region hK).exists_isMaxOn ⟨x,h⟩
  apply Continuous.continuousOn
  unfold objective rootMass
  apply continuous_finsetSum
  intro u _
  apply Continuous.rpow_const (by fun_prop)
  exact fun _ => Or.inr (by positivity)

structure Peak (s : α → Finset ι) (m A B : ℕ) (K : Set (ι → ℝ)) where
  x : ι → ℝ
  feasible : x ∈ region K m
  best : IsMaxOn (objective s A (m*B)) (region K m) x
  positive : 0 < objective s A (m*B) x
  size : ∀ u, (s u).card = m
  hm : 0 < m
  hA : 0 < A
  hB : 0 < B

namespace Peak
variable (P : Peak s m A B K)

def g := rootMass s A (m*B) P.x
def Z := objective s A (m*B) P.x
def w (u : α) := P.g u / P.Z
def y := frequency P.w s

theorem g0 (u : α) : 0 ≤ P.g u := root_nonneg P.feasible.2.1 u
theorem Z0 : 0 < P.Z := P.positive
theorem w0 (u : α) : 0 ≤ P.w u := div_nonneg (P.g0 u) P.Z0.le
theorem mass : ∑ u, P.w u = 1 := by
  unfold w
  simp only [div_eq_mul_inv,← sum_mul]
  rw [← div_eq_mul_inv]
  exact div_self P.Z0.ne'

theorem y0 (i : ι) : 0 ≤ P.y i := by
  apply sum_nonneg
  intro u _
  apply mul_nonneg (P.w0 u)
  simp only [mark]
  split <;> simp

theorem total : ∑ i, P.y i = (m:ℝ) := by
  unfold y frequency avg
  rw [sum_comm]
  simp_rw [← mul_sum]
  have h (u : α) : ∑ j, mark s u j = (m:ℝ) := by simp [mark,P.size]
  simp_rw [h]
  rw [← sum_mul,P.mass,one_mul]

theorem fixed (mid : (fun i => (P.x i+P.y i)/2) ∈ K) : P.x = P.y := by
  have hn := P.feasible.2.1
  have h := Nat.mul_pos P.hm P.hB
  have hmid (i : ι) : 0 ≤ (P.x i+P.y i)/2 := div_nonneg (add_nonneg (hn i) (P.y0 i)) (by norm_num)
  refine RadiusMidpoint.fixed s P.hA h hn P.y0 (P.feasible.2.2.trans P.total.symm)
    P.g0 (root_nonneg hmid) (root_graph hn h) (root_graph hmid h) P.Z0 ?_ ?_
  · apply P.best
    refine ⟨mid,hmid,?_⟩
    simp only [div_eq_mul_inv,← sum_mul]
    rw [sum_add_distrib,P.total,P.feasible.2.2]
    ring
  · intro i
    change _ = P.Z * ∑ u, P.w u * mark s u i
    rw [mul_sum]
    apply sum_congr rfl
    intro u _
    rw [← mul_assoc,w,mul_div_cancel₀ _ P.Z0.ne']
    simp [mark]

abbrev Support := {u // 0 < P.w u}

theorem restrict_sum (f : α → ℝ) (zero : ∀ u, P.w u = 0 → f u = 0) :
    ∑ u : P.Support, f u = ∑ u, f u := by
  have h := Fintype.sum_subtype_add_sum_subtype (fun u => 0 < P.w u) f
  have e : ∑ u : {u // ¬0 < P.w u}, f u = 0 :=
    sum_eq_zero fun u _ => zero u (le_antisymm (le_of_not_gt u.property) (P.w0 u))
  rw [e,add_zero] at h
  exact h

theorem hits : frequency (fun u : P.Support => P.w u) (fun u => s u) = P.y := by
  funext i
  exact P.restrict_sum (fun u => P.w u * mark s u i) (fun _ e => by rw [e,zero_mul])

theorem comparison {t : ι → ℝ} (ht : t ∈ region K m)
    (z : P.Support → ℝ) (hz : ∀ u, 0 ≤ z u)
    (hz' : ∀ u, z u^(m*B) = (∏ j ∈ s u, t j)^A) :
    ∑ u, z u ≤ P.Z := by
  let f := rootMass s A (m*B) t
  have e : z = fun u : P.Support => f u.val := by
    funext u
    exact (pow_left_inj₀ (hz u) (root_nonneg (s := s) (A := A) (H := m*B) ht.2.1 u.val) (Nat.mul_pos P.hm P.hB).ne').mp
      ((hz' u).trans (root_graph (s := s) (A := A) ht.2.1 (Nat.mul_pos P.hm P.hB) u.val).symm)
  rw [e]
  apply le_trans _ (show ∑ u, f u ≤ P.Z from P.best ht)
  rw [← Fintype.sum_subtype_add_sum_subtype (fun u => 0 < P.w u) f]
  exact le_add_of_nonneg_right (sum_nonneg fun u _ => root_nonneg (s := s) (A := A) (H := m*B) ht.2.1 u.val)

def law (eq : P.x = P.y) (near : ∀ᶠ t in 𝓝 P.y, t ∈ K) : Maximum P.Support ι where
  s u := s u
  w u := P.w u
  m := m
  A := A
  B := B
  Z := P.Z
  pos u := u.property
  mass := (P.restrict_sum P.w (fun _ e => e)).trans P.mass
  size u := P.size u
  hm := P.hm
  hA := P.hA
  hB := P.hB
  hZ := P.Z0
  graph u := by
    rw [P.hits,← eq,w,div_mul_cancel₀ _ P.Z0.ne']
    exact root_graph (s := s) (A := A) P.feasible.2.1 (Nat.mul_pos P.hm P.hB) u.val
  maximal := by
    rw [P.hits]
    exact near.mono fun t ht hn hm => P.comparison ⟨ht,hn,hm⟩

def main (Q : Peak s m A B Set.univ) : Maximum Q.Support ι :=
  Q.law (Q.fixed (Set.mem_univ _)) (Eventually.of_forall fun _ => Set.mem_univ _)

end Peak

def base (A B : ℕ) (p : ℝ) : ℝ := (p^A) ^ (B:ℝ)⁻¹

omit [Fintype ι] in
theorem uniform {p : ℝ} (hp : 0 < p) (hm : 0 < m) (hB : 0 < B)
    (size : ∀ u, (s u).card = m) :
    objective s A (m*B) (fun _ => p) = (Fintype.card α:ℝ)*base A B p := by
  have f (u : α) : rootMass s A (m*B) (fun _ => p) u = base A B p := by
    apply (pow_left_inj₀ (root_nonneg (fun _ => hp.le) u) (by unfold base; positivity)
      (Nat.mul_pos hm hB).ne').mp
    rw [root_graph (fun _ => hp.le) (Nat.mul_pos hm hB),prod_const,size]
    unfold base
    rw [Nat.mul_comm m B,pow_mul,Real.rpow_inv_natCast_pow (by positivity) hB.ne',
      ← pow_mul,← pow_mul,Nat.mul_comm m A]
  simp [objective,f]

theorem choose {p : ℝ} (hp : 0 < p) (total : (Fintype.card ι:ℝ)*p = m)
    (hK : IsClosed K) (inside : (fun _ => p) ∈ K)
    (hm : 0 < m) (hA : 0 < A) (hB : 0 < B) (size : ∀ u, (s u).card = m)
    {L : ℝ} (hL : 0 ≤ L) (many : L < Fintype.card α) :
    ∃ P : Peak s m A B K, L*base A B p < P.Z := by
  have h : (fun _ => p) ∈ region K m :=
    ⟨inside,fun _ => hp.le,by simp [total]⟩
  obtain ⟨x,hx,maximal⟩ := attain s A (m*B) hK h
  have lower := show objective s A (m*B) (fun _ => p) ≤ objective s A (m*B) x from maximal h
  rw [uniform hp hm hB size] at lower
  have b : 0 < base A B p := by unfold base; positivity
  have gt := lt_of_lt_of_le (mul_lt_mul_of_pos_right many b) lower
  exact ⟨⟨x,hx,maximal,lt_of_le_of_lt (mul_nonneg hL b.le) gt,size,hm,hA,hB⟩,gt⟩

end
end RadiusHistory
#print axioms RadiusHistory.choose
#print axioms RadiusHistory.Peak.main
