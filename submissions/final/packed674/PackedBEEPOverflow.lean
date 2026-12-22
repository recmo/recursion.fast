import PackedBEEPFactors
import PackedExtExpand

namespace Packed674.BEEP
open Lvm Lvm6.Subfield32.Whir LeanVM.Parameters Polynomial Lvm6.Balanced
set_option maxHeartbeats 450000
set_option maxRecDepth 5000
noncomputable section

def atom (z : E2) (i : Nat) : E2 :=
  ((novel i).map (algebraMap K E2)).eval z

theorem atom_zero (z : E2) : atom z 0 = 1 := by simp [atom,novel]

theorem atom_add (z : E2) {v i : Nat} (hv : v < 64) (hi : i < 2^v) :
    atom z (2^v+i) = atom z i * factorVal z v := by
  rw [atom,Lvm6.Subfield32.X.novel_two_pow_add hv hi,Polynomial.map_mul,eval_mul]
  rfl

theorem message_at (z : E2) (n : Nat) (a : Nat → E2) :
    (Basis.message n a).eval z = ∑ i ∈ Finset.range n, a i * atom z i := by
  simp only [Basis.message,eval_finsetSum,eval_mul,eval_C,atom]

theorem overflow_spec (z : FE2) (i : Nat) (hi : i < 16) (v : Array FE2) :
    (overflow (factors z) i v).toE2 = factorVal z.toE2 i *
      (Basis.message 4 (fun j => v[j]!.toE2)).eval z.toE2 := by
  have a1 : atom z.toE2 1 = factorVal z.toE2 0 := by
    simpa only [atom_zero,one_mul,Nat.reducePow,Nat.add_zero] using atom_add z.toE2 (v:=0) (i:=0) (by decide) (by decide)
  have a2 : atom z.toE2 2 = factorVal z.toE2 1 := by
    simpa only [atom_zero,one_mul,Nat.reducePow,Nat.add_zero] using atom_add z.toE2 (v:=1) (i:=0) (by decide) (by decide)
  have a3 : atom z.toE2 3 = factorVal z.toE2 0 * factorVal z.toE2 1 := by
    exact (atom_add z.toE2 (v:=1) (i:=1) (by decide) (by decide)).trans (congrArg (· * _) a1)
  simp only [overflow,FE2.toE2_add,FE2.fe2_mul_eq,factors_spec z i hi,
    factors_spec z 0 (by decide),factors_spec z 1 (by decide),message_at,Finset.sum_range_succ,
    Finset.sum_range_zero,atom_zero,a1,a2,a3]
  ring

end
end Packed674.BEEP
