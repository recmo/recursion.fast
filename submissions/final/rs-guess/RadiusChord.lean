import Mathlib.Tactic.FieldSimp
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace RadiusChord

theorem positive {a b d u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (bound : max d 0 ^ 2 ≤ 4*a*b) :
    0 ≤ a*u^2 - d*u*v + b*v^2 := by
  have sq : (max d 0*u*v)^2 ≤ (a*u^2+b*v^2)^2 := by
    nlinarith only [sq_nonneg (a*u^2-b*v^2),
      mul_nonneg (sub_nonneg.mpr bound) (sq_nonneg (u*v))]
  have e := (pow_le_pow_iff_left₀ (by positivity) (by positivity)
    (by decide : 2 ≠ 0)).mp sq
  linarith only [e,mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left d 0) hu) hv]

def Q (c b h x : ℝ) := c+b*x-h*x^2

/-- U,V are lower endpoint values for a single concave function.
The hypotheses on the two deficits are the integer certificate test
after clearing a common positive denominator. -/
theorem below {c b h l r U V t : ℝ}
    (left : 0 ≤ U-Q c b h l) (right : 0 ≤ V-Q c b h r)
    (test : max (h*(r-l)^2-(U-Q c b h l)-(V-Q c b h r)) 0 ^ 2 ≤
      4*(U-Q c b h l)*(V-Q c b h r))
    (lo : 0 ≤ t) (hi : t ≤ 1) :
    Q c b h ((1-t)*l+t*r) ≤ (1-t)*U+t*V := by
  have ok := positive left right (sub_nonneg.mpr hi) lo test
  unfold Q at *
  linarith only [ok]


structure Row where
  c : ℕ
  b : ℕ
  h : ℕ

inductive Source where
  | second
  | tilt (flip : Bool) (j n den top : ℕ)

structure Piece where
  l : ℕ
  r : ℕ
  u : ℕ
  v : ℕ
  source : Source

def check (p : Piece) (q : Row) : Bool :=
  let L := p.u + q.h*p.l*p.l
  let R := p.v + q.h*p.r*p.r
  let X := q.c + q.b*p.l
  let Y := q.c + q.b*p.r
  let a := L-X
  let b := R-Y
  let d := q.h*(p.r-p.l)*(p.r-p.l)-a-b
  Nat.ble X L && Nat.ble Y R && Nat.ble (d*d) (4*a*b)

def chain (rows : List Row) (stop : ℕ) : ℕ → List Piece → Bool
  | start, [] => Nat.beq start stop
  | start, p::ps => Nat.beq start p.l && Nat.blt p.l p.r &&
      rows.all (check p) && chain rows stop p.r ps


theorem truncated (n m : ℕ) :
    ((n-m : ℕ) : ℝ) = max ((n:ℝ)-m) 0 := by
  rcases le_total m n with h|h
  · rw [Nat.cast_sub h,max_eq_left (sub_nonneg.mpr (by exact_mod_cast h))]
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,
      max_eq_right (sub_nonpos.mpr (by exact_mod_cast h))]

theorem check_sound {p : Piece} {q : Row} (order : p.l < p.r)
    (ok : check p q = true) {t : ℝ} (lo : 0 ≤ t) (hi : t ≤ 1) :
    Q q.c q.b q.h ((1-t)*p.l+t*p.r) ≤ (1-t)*p.u+t*p.v := by
  simp only [check,Bool.and_eq_true,Nat.ble_eq] at ok
  obtain ⟨⟨hl,hr⟩,test⟩ := ok
  have cast (c b h x v : ℕ) (e : c+b*x ≤ v+h*x*x) :
      ((v+h*x*x-(c+b*x) : ℕ) : ℝ) = v - Q c b h x := by
    rw [Nat.cast_sub e]
    push_cast
    unfold Q
    ring
  have ea := cast _ _ _ _ _ hl
  have eb := cast _ _ _ _ _ hr
  apply below _ _ _ lo hi
  · rw [← ea]
    positivity
  · rw [← eb]
    positivity
  · have bound := Nat.cast_le (α := ℝ) |>.mpr test
    simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.sub_sub] at bound
    rw [truncated, Nat.cast_add,ea,eb] at bound
    simp only [Nat.cast_mul,Nat.cast_sub order.le] at bound
    rw [sq,sq,← mul_assoc,sub_sub]
    exact bound


def Supports (x z : ℝ) (p : Piece) :=
  ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (1-t)*p.l+t*p.r = x → (1-t)*p.u+t*p.v ≤ z

def Dominates (rows : List Row) (stop : ℕ) (ps : List Piece) :=
  ∀ x z : ℝ, 0 ≤ x → x ≤ stop → (∀ p ∈ ps, Supports x z p) →
    ∀ q ∈ rows, Q q.c q.b q.h x ≤ z

theorem chain_sound {rows : List Row} {stop : ℕ} {ps : List Piece}
    (pos : 0 < stop) (ok : chain rows stop 0 ps = true) : Dominates rows stop ps := by
  intro x z hx hi good q hq
  suffices cover : ∀ l : ℕ, (l:ℝ) ≤ x → l < stop → chain rows stop l ps = true →
      Q q.c q.b q.h x ≤ z by
    exact cover 0 (by simpa) pos ok
  clear pos ok hx
  induction ps with
  | nil =>
    intro l _ lt e
    simp only [chain,Nat.beq_eq] at e
    exact (lt.ne e).elim
  | cons p ps ih =>
    intro l low _ e
    simp only [chain,Bool.and_eq_true,Nat.beq_eq,Nat.blt_eq,List.all_eq_true] at e
    obtain ⟨⟨⟨rfl',order⟩,checks⟩,tail⟩ := e
    subst l
    rcases le_or_gt x (p.r:ℝ) with h|h
    · let t := (x-p.l)/(p.r-p.l:ℝ)
      have d : 0 < (p.r:ℝ) - p.l := sub_pos.mpr (by exact_mod_cast order)
      have lo : 0 ≤ t := div_nonneg (sub_nonneg.mpr low) d.le
      have up : t ≤ 1 := (div_le_one d).mpr (by linarith)
      have eq : (1-t)*p.l+t*p.r = x := by
        unfold t
        field_simp
        ring
      have below := (check_sound order (checks q hq) lo up).trans (good p (by simp) t lo up eq)
      rwa [eq] at below
    · have lt : p.r < stop := by exact_mod_cast h.trans_le hi
      exact ih (fun a ha => good a (List.mem_cons_of_mem _ ha)) p.r h.le lt tail

end RadiusChord
#print axioms RadiusChord.chain_sound
