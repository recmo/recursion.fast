import PackedLateBad

namespace Packed674.Late
open RecursionFast Finset Layer Lvm.Bip Multiproof.TruncatedMerkle
open scoped Classical NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 5000

def band (l : Layer) :=
  (range (2*l.count)).filter fun i => 0 < i ∧ i.log2 ≤ l.height ∧ l.width i < 31

theorem band_mem {l : Layer} {i : Nat} (hi : 0 < i) (top : i < 2*l.count) (short : l.width i < 31) :
    i ∈ band l := by
  refine mem_filter.mpr ⟨mem_range.mpr top,hi,?_,short⟩
  have p := ((Nat.log2_eq_iff hi.ne').mp rfl).1
  by_contra! h
  have hn := Nat.pow_le_pow_right (by decide : 0 < 2) (show l.height+1 ≤ i.log2 by omega)
  have hc : 2*l.count ≤ 2^(l.height+1) := by cases l <;> decide
  omega


-- Charging every passing ground request covers raw queries between continuation
-- answers. Even the shortest label supports this entire pool.
def load (l : Layer) (_ : Nat) := passing l

theorem load_price {l : Layer} {i : Nat} (_hi : i ∈ band l) :
    load l i.log2 * 2^139 ≤ 1893 * 2^(8 * l.width i) := by
  have hw : 29 ≤ l.width i := by cases l <;> simp only [width] <;> split_ifs <;> decide
  have h : passing l * 2^139 ≤ 1893 * 2^(8*29) := by cases l <;> decide +kernel
  exact h.trans (Nat.mul_le_mul_left 1893 (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left 8 hw)))

theorem fiber_price {l : Layer} {i : Nat} (hi : i ∈ band l)
    (s : Finset Digest) (bound : s.card ≤ load l i.log2) :
    (satisfying fun a => trimMchg (l.width i) a ∈ s).card * 2^139 ≤ 1893 * 2^256 := by
  have hw : 23 ≤ l.width i ∧ l.width i ≤ 32 := by
    cases l <;> simp only [width] <;> split_ifs <;> decide
  have h := card_filter_mem_le (trimMchg (l.width i)) s _ (card_trimMchg_fiber hw.1)
  have he : 8*l.width i + 8*(32-l.width i) = 256 := by omega
  apply (Nat.mul_le_mul_right _ (h.trans (Nat.mul_le_mul_right _ bound))).trans
  rw [Nat.mul_right_comm]
  apply (Nat.mul_le_mul_right _ (load_price hi)).trans
  rw [Nat.mul_assoc,←pow_add,he]

theorem fiber_rate {l : Layer} {i : Nat} (hi : i ∈ band l)
    (s : Finset Digest) (bound : s.card ≤ load l i.log2) :
    ((satisfying fun a => trimMchg (l.width i) a ∈ s).card : ℝ≥0) ≤
      (1893 * (2 : ℝ≥0)⁻¹ ^ 139) * 2^256 := by
  rw [inv_pow,←div_eq_mul_inv,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  exact_mod_cast fiber_price hi s bound

end
end Packed674.Late
