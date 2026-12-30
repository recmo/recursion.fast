import RadiusAuxPrices
import RadiusAuxGrid

namespace RadiusHistory.AuxDebit.Floor
noncomputable section

variable {l h n : ℕ}

theorem power_bounds (hz : l ≤ M) (hn : 1 ≤ n) (size : n < 32768) :
    (curr M l n:ℝ) ≤ M*power n (x l) ∧
    M*power n (x l) ≤ (upper M (curr M l n) n:ℝ) := by
  have g := next (by decide : 0 < M) hz hn size
  refine ⟨g.lo,?_⟩
  rw [upper,Nat.cast_min,Nat.cast_add]
  exact le_min (mul_le_of_le_one_right mp.le g.cap) (by unfold x; linarith only [g.hi])

def priorHi (z n : ℕ) := upper M (prev M z n) (n-1)

theorem prev_bounds (hz : l ≤ M) (size : n < 32768) :
    (↑(n*prev M l n:ℕ):ℝ) ≤ M*n*power (n-1) (x l) ∧
    M*n*power (n-1) (x l) ≤ (↑(n*priorHi l n:ℕ):ℝ) := by
  have g := enclosure (by decide : 0 < M) hz (show n-1 < 32768 by omega)
  rw [Nat.cast_mul,Nat.cast_mul,mul_comm (M:ℝ),mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_left g.1 (Nat.cast_nonneg _),
    mul_le_mul_of_nonneg_left g.2 (Nat.cast_nonneg _)⟩

structure Raw where
  p : ℤ
  P : ℤ
  s : ℤ
  S : ℤ
  a : ℤ
  A : ℤ
  b : ℤ
  B : ℤ

def raw (l h n : ℕ) : Raw :=
  ⟨(curr M l n:ℤ)-upper M (curr M h n) n,
   (upper M (curr M l n) n:ℤ)-curr M h n,
   (lowSum M l n:ℤ)-highSum M h n,
   (highSum M l n:ℤ)-lowSum M h n,
   ↑(n*prev M l n:ℕ),↑(n*priorHi l n:ℕ),
   ↑(n*prev M h n:ℕ),↑(n*priorHi h n:ℕ)⟩

def inputs (C : Cell) (cl : C.l = x l) (ch : C.h = x h)
    (pl : 0 < l) (lh : l ≤ h) (hm : h ≤ M) (hn : 1 ≤ n) (size : n < 32768) :
    C.Inputs n M := by
  let f := raw l h n
  have p := power_bounds (lh.trans hm) hn size
  have q := power_bounds hm hn size
  have s := sums (by decide : 0 < M) (lh.trans hm) pl hn size
  have r := sums (by decide : 0 < M) hm (pl.trans_le lh) hn size
  have a := prev_bounds (lh.trans hm) size
  have b := prev_bounds hm size
  refine ⟨f.p,f.P,f.s,f.S,f.a,f.A,f.b,f.B,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    simp only [f,raw,Int.cast_sub,Int.cast_natCast,Cell.diff,cl,ch,mul_sub]
  · exact sub_le_sub p.1 q.2
  · exact sub_le_sub p.2 q.1
  · exact sub_le_sub s.1 r.2
  · exact sub_le_sub s.2 r.1
  · exact a.1
  · exact a.2
  · exact b.1
  · exact b.2

end
end RadiusHistory.AuxDebit.Floor
#print axioms RadiusHistory.AuxDebit.Floor.inputs
