import RadiusL2Fraction

namespace RadiusL2.Numeric
open RadiusCollect
noncomputable section

def edge (i x : ℕ) := (D-x)^(i-1)*(2*(D-x)+i*x)

theorem edge_exact {i x : ℕ} (hi : 0 < i) (hx : x ≤ D) :
    (edge i x:ℝ) = Block.edge i (point x)*(D:ℝ)^i := by
  have := dp
  cases i with
  | zero => omega
  | succ i =>
    unfold edge Block.edge point
    rw [Nat.succ_sub_one]
    push_cast [Nat.cast_sub hx]
    rw [show 1-(x:ℝ)/D = ((D:ℝ)-x)/D by field_simp,div_pow,pow_succ (D:ℝ)]
    field_simp
    ring

def block (x a n : ℕ) : Fraction :=
  if x = 0 ∨ a = 0 then ⟨0,1⟩ else
    let d := n*x*D^(a+n)
    ⟨d + edge (a+n) x * D - edge a x * D^(n+1),d⟩

theorem block_exact {x a n : ℕ} (hx : x ≤ D) (hn : 0 < n) (ha : a = 0 → n = 1) :
    (block x a n).Exact (Block.mean a n (point x)) := by
  unfold block
  split
  · rename_i h
    rcases h with rfl|rfl
    · simp [Fraction.Exact,point,Block.at_zero]
    ·
      rw [ha rfl]
      simp [Fraction.Exact,Block.mean,RadiusHistory.avg,nextHit,firstHit]
  rename_i h
  have hD : 0 < D := by decide
  have hp : 0 < x := by omega
  have hi : 0 < a := by omega
  have hz : 0 < point x := by unfold point; positivity
  have nn := Block.increase a n le_rfl hz.le (point_valid hx).2
  rw [Block.at_zero] at nn
  apply Fraction.sub_exact (by positivity) nn
  rw [Block.formula hi hn hz,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,edge_exact hi hx,edge_exact (by omega : 0 < a+n) hx]
  unfold point
  rw [pow_add,pow_succ]
  field_simp
  ring

end
end RadiusL2.Numeric
#print axioms RadiusL2.Numeric.block_exact
