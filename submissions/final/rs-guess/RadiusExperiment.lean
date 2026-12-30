import RadiusPrefix
import RadiusReward

namespace RadiusShorten
open Finset RadiusHistory RadiusHistory.Deletion
open scoped Classical
noncomputable section

/-- All data for one trial are fixed before the sites are drawn. -/
structure Protocol where
  R : Rates
  t : ℕ
  v : ℕ → Terms
  p : ℕ → Price
  e : ℝ
  q : ℕ → ℝ
  σ : ℕ → ℝ
  P : ℝ
  F : ℝ
  c : Cap
  upper : ∀ i < t, 0 < i → (v i).upper R
  lower : ∀ i < t, 0 < i → (v i).lower R
  positive : 0 < e
  mass : emptyMass (fun i : Fin t => q i.val) = e
  nonnegative : ∀ i < t, 0 ≤ q i
  last : σ t = 0
  prices : ∀ i < t, 0 < i → Quote R (v i) (p i) P F e (q i) (σ i) (σ (i+1))
  cap : ∀ i < t, c.covers (p i)

namespace Protocol

variable (T : Protocol) {ι F V α : Type} [Fintype ι] [Field F] [Fintype F]
  [AddCommGroup V] [Module F V]

def base (n : ℕ) := n * bits T.e - (T.P*T.R.p.k+7) * (T.t-1:ℕ)

/-- Independent of any labels, target table, or distribution. -/
def bad (ι F : Type) [Fintype ι] [Field F] [Fintype F] : Finset (ι → F) :=
  univ.filter fun x => ∃ pat : ι → FirstPair T.t,
    (2:ℝ)^280 ≤ patternWeight (fun i => T.q i.val) pat * start T.R (plan T.v pat T.t) x

theorem rare (field : Fintype.card F = 2^64) :
    ((T.bad ι F).card : ℝ) * 2^280 ≤ Fintype.card (ι → F) := by
  apply experiment T.R (fun pat => plan T.v pat T.t) (fun pat => ready_plan T.v pat T.R T.upper)
    field (q:=fun i => T.q i.val) (by rw [T.mass]; exact T.positive.le)
      (fun i => T.nonnegative i i.isLt)
  exact fun _ hx => (mem_filter.mp hx).2

theorem retained {s : α → Finset ι} {f : α → Fin T.R.p.k → V} {x : ι → F}
    (field : Fintype.card F = 2^64) (safe : x ∉ T.bad ι F)
    (prep : Prepared T.R x s T.v T.t) (ok : Agrees x s f)
    (xs : List α) (len : xs.length = T.t) :
    T.base (Fintype.card ι) +
      RadiusHistory.Deletion.earned T.p T.R.p.k (retain s xs) ≤ 280 := by
  by_contra! high
  have length := (retain_length s xs).trans len
  obtain ⟨pat,h⟩ := record _ length
  obtain ⟨a,bill,large⟩ := large_score (retain s xs)
    (by rw [length]; exact T.prices) T.positive (by rw [length]; exact T.last)
    (by rw [length]; exact high.le)
  have path := realize prep ok xs len h bill
  apply safe
  refine mem_filter.mpr ⟨mem_univ _,pat,?_⟩
  have weight := h.weight length T.positive.ne' T.mass
  rw [← weight] at large
  exact large.trans (mul_le_mul_of_nonneg_left (path.initial field)
    (pattern_pos (by rw [T.mass]; exact T.positive.le) (fun i => T.nonnegative i i.isLt) pat))

theorem score_mean [Fintype α] (P : Maximum α ι) {x : ι → F} {f : α → Fin T.R.p.k → V}
    (field : Fintype.card F = 2^64) (safe : x ∉ T.bad ι F)
    (small : Fintype.card ι ≤ 12582912) (size : P.m ≤ T.R.p.k+T.R.excess)
    (aux : ∀ row ∈ T.R.p.rows, AuxBound x univ row.j row.gap row.bits)
    (ok : Agrees x P.s f) {δ : ℝ} (collision : (∑ u, P.w u^2) ≤ δ) (score : ι → ℝ)
    (lower : avg P.p score ≤ T.base (Fintype.card ι) +
      (∑ i ∈ range T.t, Deletion.slot P i T.R.p.k (T.p i)) - 280 - T.c.rate*P.m*T.t.choose 2*δ) :
    avg P.p score ≤ 0 := by
  have prep : Prepared T.R x P.s T.v T.t :=
    ⟨fun a => (P.size a).trans_le size,small,aux,T.lower⟩
  exact nonpositive P T.t _ _ _ T.cap (T.retained field safe prep ok) collision score lower

def exceptions (ι F : Type) [Fintype ι] [Field F] [Fintype F] :
    List Protocol → Finset (ι → F)
  | [] => ∅
  | T::ts => T.bad ι F ∪ exceptions ι F ts

theorem avoids {x : ι → F} {ts : List Protocol} (safe : x ∉ exceptions ι F ts)
    (mem : T ∈ ts) : x ∉ T.bad ι F := by
  induction ts with
  | nil => simp at mem
  | cons u ts ih =>
    rw [exceptions,mem_union,not_or] at safe
    rcases List.mem_cons.mp mem with rfl | m
    · exact safe.1
    · exact ih safe.2 m

theorem union_bound (ts : List Protocol) (field : Fintype.card F = 2^64) :
    ((exceptions ι F ts).card : ℝ) * 2^280 ≤ ts.length * (Fintype.card (ι → F):ℝ) := by
  induction ts with
  | nil => simp [exceptions]
  | cons u ts ih =>
    rw [exceptions,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    have h := (Nat.cast_le (α:=ℝ)).mpr (card_union_le (u.bad ι F) (exceptions ι F ts))
    rw [Nat.cast_add] at h
    apply (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (2:ℝ)^280)).trans
    rw [add_mul]
    exact add_le_add (u.rare field) ih

end Protocol
end
end RadiusShorten
#print axioms RadiusShorten.Protocol.score_mean
#print axioms RadiusShorten.Protocol.union_bound
