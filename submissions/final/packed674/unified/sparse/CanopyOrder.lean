import Init

set_option autoImplicit false

/- A challenge-independent table for a virtual folded oracle.
   This file only proves the algebraic and binding interfaces. -/
namespace CanopyOrder

variable {P F V : Type} [Add P] [Add V] [SMul F P] [SMul F V]

/-- At each input lane store projections of X^j times the lane polynomial.
    The index i is the output row. The projection includes low-part reduction,
    splitting into lanes, re-encoding and evaluating at i. -/
def shifted (project : P → V) (x : P → P) : Nat → P → V
  | 0, p => project p
  | j+1, p => shifted project x j (x p)

def folded (x : P → P) (lanes : Nat → P) : List (F × F) → Nat → P
  | [], k => lanes k
  | (a,b) :: rs, k =>
    folded x (fun l => lanes (2*l+1) + a • lanes (2*l) + b • x (lanes (2*l))) rs k

def virtual (rows : Nat → Nat → V) : List (F × F) → Nat → V
  | [], k => rows 0 k
  | (a,b) :: rs, k =>
    virtual (fun j l => rows j (2*l+1) + a • rows j (2*l) + b • rows (j+1) (2*l)) rs k

/-- Linearity is required after every shift. No commutation of low-part
    reduction and multiplication by X is assumed. -/
theorem project_fold (x : P → P) (D : Nat → P → V)
    (linear : ∀ j (p q : P) (a b : F),
      D j (p + a • q + b • x q) = D j p + a • D j q + b • D (j+1) q)
    (lanes : Nat → P) (rs : List (F × F)) (k : Nat) :
    virtual (fun j l => D j (lanes l)) rs k = D 0 (folded x lanes rs k) := by
  induction rs generalizing lanes with
  | nil => rfl
  | cons ab rs ih =>
    obtain ⟨a,b⟩ := ab
    simp only [virtual, folded, ← ih, linear]

/-- Specialize to a linear row projection and linear multiplication by X. -/
theorem derive (x : P → P) (project : P → V)
    (hx : ∀ (p q : P) (a b : F), x (p + a • q + b • x q) =
      x p + a • x q + b • x (x q))
    (hp : ∀ (p q : P) (a b : F), project (p + a • q + b • x q) =
      project p + a • project q + b • project (x q))
    (lanes : Nat → P) (rs : List (F × F)) (k : Nat) :
    virtual (fun j l => shifted project x j (lanes l)) rs k =
      project (folded x lanes rs k) := by
  apply project_fold x (shifted project x)
  intro j p q a b
  induction j generalizing p q with
  | zero => exact hp p q a b
  | succ j ih =>
    simp only [shifted, hx]
    exact ih (x p) (x q)

/-- Only shifts up to the number of folds are consumed. -/
theorem finite_reads (r s : Nat → Nat → V) (rs : List (F × F))
    (h : ∀ j k, j ≤ rs.length → r j k = s j k) (k : Nat) :
    virtual r rs k = virtual s rs k := by
  induction rs generalizing r s with
  | nil => exact h 0 k (Nat.zero_le _)
  | cons ab rs ih =>
    obtain ⟨a,b⟩ := ab
    simp only [virtual]
    apply ih
    intro j l hj
    simp only [List.length_cons] at h
    rw [h j _ (by omega), h j _ (by omega), h (j+1) _ (by omega)]

/-- Pointwise uniqueness transfers through any deterministic projection,
    including on tables outside the image of the honest encoder. -/
theorem joint_binding {Root Row A B : Type} (auth : Root → Nat → Row → Prop)
    (unique : ∀ rt i r s, auth rt i r → auth rt i s → r = s)
    (early : Row → A) (late : List (F × F) → Row → B)
    (rt : Root) (i : Nat) (rs : List (F × F)) (r s : Row)
    (hr : auth rt i r) (hs : auth rt i s) :
    (early r, late rs r) = (early s, late rs s) := by
  rw [unique rt i r s hr hs]

end CanopyOrder
