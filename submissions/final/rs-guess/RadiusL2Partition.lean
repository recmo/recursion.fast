import RadiusL2Piece

namespace RadiusL2.Numeric
open RadiusCollect Finset
noncomputable section

def joined (t : ℕ) : ℕ → List Piece → Bool
  | i, [] => decide (i = t)
  | i, P::ps => decide (P.a = i ∧ P.valid) && joined t (i+P.n) ps

def schedule : List Piece → ℕ → ℝ
  | [], _ => 1
  | P::ps, i => if i < P.a+P.n then point P.d else schedule ps i

theorem schedule_pos {t i : ℕ} {ps : List Piece} (ok : joined t i ps = true) (j : ℕ) :
    0 < schedule ps j := by
  induction ps generalizing i with
  | nil => simp [schedule]
  | cons P ps ih =>
    simp only [joined,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [schedule]
    split
    · have := ok.1.2.2.1
      unfold point D
      positivity
    exact ih ok.2

-- Keep the hot block arithmetic on kernel Nat primitives.
namespace FastBlock
local infixl:65 " +ₙ " => Nat.add
local infixl:65 " -ₙ " => Nat.sub
local infixl:70 " *ₙ " => Nat.mul
local infixl:70 " /ₙ " => Nat.div
local infixr:80 " ^ₙ " => Nat.pow

def hi (q : Fraction) := (q.a *ₙ S +ₙ q.b -ₙ 1) /ₙ q.b
def lo (q : Fraction) := q.a *ₙ S /ₙ q.b
def tail (x t : ℕ) : Fraction :=
  if t = 0 then ⟨0,1⟩ else
    ⟨D ^ₙ t -ₙ (D -ₙ x) ^ₙ (t -ₙ 1) *ₙ ((D -ₙ x) +ₙ t *ₙ x), D ^ₙ t⟩
def edge (i x : ℕ) := (D -ₙ x) ^ₙ (i -ₙ 1) *ₙ (2 *ₙ (D -ₙ x) +ₙ i *ₙ x)
def mean (x a n : ℕ) : Fraction :=
  if x = 0 ∨ a = 0 then ⟨0,1⟩ else
    let d := n *ₙ x *ₙ D ^ₙ (a +ₙ n)
    ⟨d +ₙ edge (a +ₙ n) x *ₙ D -ₙ edge a x *ₙ D ^ₙ (n +ₙ 1),d⟩

def spread (P : Piece) (x y : ℕ) :=
  Int.natAbs (Int.subNatNat (hi (tail y (P.a +ₙ P.n -ₙ 1))) (lo (tail x P.a)))

def gain (p : Bool) (N d v l h w u : ℕ) : ℕ × ℕ :=
  let bonus := if p then 48 *ₙ 590 ^ₙ 2 *ₙ (v -ₙ h) ^ₙ 2
    else 100 *ₙ 590 *ₙ 101 *ₙ (l -ₙ v) ^ₙ 2
  let k := 25 *ₙ 590 ^ₙ 2 *ₙ 20399265707270
  let a := (2 *ₙ (590 *ₙ v +ₙ 101 *ₙ S) *ₙ d *ₙ 100 *ₙ 590 *ₙ S ^ₙ 2 +ₙ
    D *ₙ ((bonus +ₙ 100 *ₙ 590 *ₙ 101 *ₙ v *ₙ S) *ₙ S +ₙ k *ₙ 8 *ₙ S *ₙ l)) *ₙ 2360 *ₙ N
  let balance := 100 *ₙ (590 *ₙ 489 *ₙ v ^ₙ 2 +ₙ 101 ^ₙ 2 *ₙ S ^ₙ 2) +ₙ 25 *ₙ 590 *ₙ 489 *ₙ w ^ₙ 2
  let b := D *ₙ ((d ^ₙ 2 *ₙ 100 *ₙ 590 ^ₙ 2 *ₙ S ^ₙ 2 +ₙ balance *ₙ S +ₙ
    k *ₙ (4 *ₙ (S ^ₙ 2 +ₙ l ^ₙ 2) +ₙ u ^ₙ 2)) *ₙ 2360 *ₙ N +ₙ
    2752512 *ₙ 100 *ₙ 590 ^ₙ 2 *ₙ S ^ₙ 3)
  (a,b)

def eval (P : Piece) (p : Bool) (N l h x y : ℕ) :=
  let g := fun v => gain p N P.d v (lo (mean l P.a P.n)) (hi (mean h P.a P.n))
    (spread P x y) (spread P l l)
  (P.n:ℤ)*minGain (g (lo (mean x P.a P.n))) (g (hi (mean y P.a P.n))) (divisor N P.d)

theorem eval_eq (P : Piece) (p : Bool) (N l h x y : ℕ) :
    eval P p N l h x y = P.value p N l h x y := by
  simp only [eval,spread,Int.subNatNat_eq_coe]
  rfl

end FastBlock

def subtotal (ps : List Piece) (p : Bool) (N l h x y : ℕ) :=
  (ps.map (fun P => FastBlock.eval P p N l h x y)).sum

def late (p : Bool) (N l h : ℕ) (z : ℝ) (i : ℕ) (d : ℝ) :=
  gain (nextHit i z) (side p) (nextHit i (point l)) (nextHit i (point h)) (error N) d

theorem slice {t i : ℕ} {ps : List Piece} (ok : joined t i ps = true)
    (value : Piece → ℤ) (f : ℕ → ℝ → ℝ)
    (bound : ∀ P : Piece, P.valid → signed (value P) ≤
      ∑ j ∈ range P.n, f (P.a+j) (point P.d)) :
    i ≤ t ∧ signed (ps.map value).sum ≤
      ∑ j ∈ range (t-i), f (i+j) (schedule ps (i+j)) := by
  induction ps generalizing i with
  | nil =>
    simp only [joined,decide_eq_true_eq] at ok
    simp [ok,signed]
  | cons P ps ih =>
    simp only [joined,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨rfl,hp⟩,rest⟩ := ok
    obtain ⟨le,ind⟩ := ih rest
    refine ⟨by omega,?_⟩
    rw [show t-P.a = P.n+(t-(P.a+P.n)) by omega,sum_range_add]
    have q (x y : ℤ) : signed (x+y) = signed x+signed y := by
      rw [signed,Int.cast_add,add_div]; rfl
    simp only [List.map_cons,List.sum_cons,q]
    apply add_le_add
    · apply (bound P hp).trans
      apply le_of_eq
      apply sum_congr rfl
      intro j hj
      rw [schedule,ite_eq_left (Nat.add_lt_add_left (mem_range.mp hj) _)]
    · apply ind.trans
      apply le_of_eq
      apply sum_congr rfl
      intro j _
      rw [← Nat.add_assoc,schedule,ite_eq_right (by omega)]

theorem subtotal_le {p : Bool} {N t l h x y : ℕ} {z : ℝ} {ps : List Piece}
    (hn : 0 < N) (ok : joined t 0 ps = true)
    (hl : l ≤ D) (hh : h ≤ D) (hx : x ≤ D) (hy : y ≤ D)
    (xz : point x ≤ z) (zy : z ≤ point y) :
    signed (subtotal ps p N l h x y) ≤
      ∑ j ∈ range t, late p N l h z j (schedule ps j) := by
  simpa only [subtotal,FastBlock.eval_eq,Nat.sub_zero,zero_add] using (slice ok
    (fun P => P.value p N l h x y) (late p N l h z)
    (fun _ hp => Piece.bound hn hp hl hh hx hy xz zy)).2

end
end RadiusL2.Numeric
#print axioms RadiusL2.Numeric.subtotal_le
