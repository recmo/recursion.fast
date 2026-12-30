import RadiusL2BlockRound

namespace RadiusL2.Numeric
open RadiusCollect Finset
noncomputable section

structure Piece where
  a : ℕ
  n : ℕ
  d : ℕ

namespace Piece
variable (P : Piece)

def valid : Prop := 0 < P.n ∧ 0 < P.d ∧ (P.a = 0 → P.n = 1)
instance : Decidable P.valid := by unfold valid; infer_instance

def width (x y : ℕ) :=
  ((hit y (P.a+P.n-1)).hi:ℤ) - (hit x P.a).lo

def value (p : Bool) (N l h x y : ℕ) :=
  let atMean := fun v => expandedGain p N P.d v (block l P.a P.n).lo (block h P.a P.n).hi
    (P.width x y).natAbs (P.width l l).natAbs
  (P.n:ℤ) * minGain (atMean (block x P.a P.n).lo) (atMean (block y P.a P.n).hi) (divisor N P.d)

variable {P : Piece}

theorem width_ok (ok : P.valid) {x y : ℕ} (hx : x ≤ D) (hy : y ≤ D)
    (xy : point x ≤ point y) :
    (nextHit (P.a+P.n-1) (point y)-nextHit P.a (point x))^2 ≤
      (signed (P.width x y))^2 := by
  have hn := ok.1
  have le := (next_mono P.a (point_valid hx).1 xy (point_valid hy).2).trans
    (Block.grow (point_valid hy) (by omega : P.a ≤ P.a+P.n-1))
  rw [width,signed_sub]
  exact pow_le_pow_left₀ (sub_nonneg.mpr le)
    (sub_le_sub (Fraction.enclose (hit_exact hy _)).2 (Fraction.enclose (hit_exact hx _)).1) 2

theorem piece_le {p : Bool} {N l h x y : ℕ} (hn : 0 < N) (ok : P.valid)
    (hl : l ≤ D) (hh : h ≤ D) (hx : x ≤ D) (hy : y ≤ D)
    (xy : point x ≤ point y) :
    signed (P.value p N l h x y) ≤ Block.price P.a P.n (point l) (point h) (point x)
      (point y) (side p) (error N) (point P.d) := by
  have inside := (Fraction.enclose (block_exact hl ok.1 ok.2.2)).1
  have outside := (Fraction.enclose (block_exact hh ok.1 ok.2.2)).2
  have low := (Fraction.enclose (block_exact hx ok.1 ok.2.2)).1
  have high := (Fraction.enclose (block_exact hy ok.1 ok.2.2)).2
  have mono := Block.increase P.a P.n (point_valid hx).1 xy (point_valid hy).2
  have e := adjusted (N:=N) (width_ok ok hx hy xy) (width_ok ok hl hl le_rfl) rfl
  have f {v : ℝ} := rounded_le p hn ok.2.1 (x:=(block x P.a P.n).lo)
    (y:=(block y P.a P.n).hi) (v:=v) inside outside (Block.mean_le ok.1 (point_valid hl)) e
  have c (n : ℕ) (v : ℤ) : signed (n*v) = n*signed v := by
    rw [signed,Int.cast_mul,Int.cast_natCast,mul_div_assoc]; rfl
  unfold value
  dsimp only
  rw [c,minGain_eq]
  exact mul_le_mul_of_nonneg_left (le_min (f low (mono.trans high))
    (f (low.trans mono) high)) (Nat.cast_nonneg _)

theorem bound {p : Bool} {N l h x y : ℕ} {z : ℝ} (hn : 0 < N) (ok : P.valid)
    (hl : l ≤ D) (hh : h ≤ D) (hx : x ≤ D) (hy : y ≤ D)
    (xz : point x ≤ z) (zy : z ≤ point y) :
    signed (P.value p N l h x y) ≤
      ∑ i ∈ range P.n, gain (nextHit (P.a+i) z) (side p) (nextHit (P.a+i) (point l))
        (nextHit (P.a+i) (point h)) (error N) (point P.d) :=
  (piece_le hn ok hl hh hx hy (xz.trans zy)).trans
    (Block.price_le _ ok.1 (point_valid hl) (point_valid hx).1 xz zy (point_valid hy).2
      (side01 p) (by have := ok.2.1; unfold point D; positivity) _)

end Piece
end
end RadiusL2.Numeric
#print axioms RadiusL2.Numeric.Piece.bound
