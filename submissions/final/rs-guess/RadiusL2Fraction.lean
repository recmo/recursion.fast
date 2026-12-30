import RadiusL2Hit
import RadiusL2GroupSum

namespace RadiusL2.Numeric
open RadiusCollect
noncomputable section

def point (x : ℕ) := (x:ℝ)/D
def unit (z : ℕ) := (z:ℝ)/S

theorem dp : 0 < (D:ℝ) := by norm_num [D]
theorem sp : 0 < (S:ℝ) := by norm_num [S]
theorem point_valid {x : ℕ} (h : x ≤ D) : point x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨by unfold point; positivity,(div_le_one dp).mpr (by exact_mod_cast h)⟩

structure Fraction where
  a : ℕ
  b : ℕ

namespace Fraction
def lo (q : Fraction) := q.a*S/q.b
def hi (q : Fraction) := (q.a*S+q.b-1)/q.b
def Exact (q : Fraction) (x : ℝ) := 0 < q.b ∧ (q.a:ℝ) = x*q.b

theorem enclose {q : Fraction} {x : ℝ} (h : q.Exact x) :
    unit q.lo ≤ x ∧ x ≤ unit q.hi := by
  obtain ⟨pos,eq⟩ := h
  have hp : (0:ℝ) < q.b := by exact_mod_cast pos
  have t : q.lo*q.b ≤ q.a*S := Nat.div_mul_le_self _ _
  have u : q.a*S+q.b-1 < q.hi*q.b+q.b := Nat.lt_div_mul_add pos
  have a : q.a*S ≤ q.hi*q.b := by omega
  have l := (Nat.cast_le (α:=ℝ)).mpr t
  have r := (Nat.cast_le (α:=ℝ)).mpr a
  push_cast at l r
  rw [eq,mul_right_comm] at l r
  exact ⟨(div_le_iff₀ sp).mpr ((mul_le_mul_iff_left₀ hp).mp l),
    (le_div_iff₀ sp).mpr ((mul_le_mul_iff_left₀ hp).mp r)⟩

theorem sub_exact {a b c : ℕ} {v : ℝ} (hp : 0 < b) (hv : 0 ≤ v)
    (e : (a:ℝ)-c = v*b) : Exact ⟨a-c,b⟩ v := by
  have le : c ≤ a := by
    exact_mod_cast (sub_nonneg.mp (e.ge.trans' (mul_nonneg hv (Nat.cast_nonneg _))))
  exact ⟨hp,(Nat.cast_sub le).trans e⟩

end Fraction

theorem next_nn (n : ℕ) {x : ℝ} (h : x ∈ Set.Icc (0:ℝ) 1) : 0 ≤ nextHit n x := by
  simpa [nextHit,firstHit] using next_mono n le_rfl h.1 h.2

def hit (x t : ℕ) : Fraction :=
  if t = 0 then ⟨0,1⟩ else ⟨D^t-miss t x (D-x),D^t⟩

theorem hit_exact {x : ℕ} (hx : x ≤ D) (t : ℕ) :
    (hit x t).Exact (nextHit t (point x)) := by
  have hD : 0 < D := by decide
  unfold hit
  split
  · subst t
    simp [Fraction.Exact,nextHit,firstHit]
  rename_i ht
  apply Fraction.sub_exact (by positivity) (next_nn t (point_valid hx))
  have p := hit_ratio (r:=x) (s:=D-x) (Nat.pos_of_ne_zero ht)
  have he : (D-x:ℕ)+x = D := Nat.sub_add_cancel hx
  have hd : (↑(D-x:ℕ):ℝ)+x = D := by exact_mod_cast he
  rw [he,hd] at p
  rw [point,p (by omega)]
  field_simp

end
end RadiusL2.Numeric
