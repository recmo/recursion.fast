"""Specialize the packed release's active 29/32 sponge proof to the joint trace."""
from pathlib import Path
import sys

HERE = Path(__file__).parent
source = Path(sys.argv[1]).read_text()

def section(a, b):
    p = source.index(a)
    return source[p:source.index(b, p)]

def fragment(name):
    return (HERE / f"{name}.lean.inc").read_text().rstrip() + "\n\n"

print(source[:source.index('/-- Combined continuation rows')])
print(fragment('placement'))
print(section('/-- **`SP-NO-SEG0` virtual Keccak', '/-- Component 3 (`m = 0`'))
print(section('private theorem eqPt_bits3_boolPt', 'private theorem spBotWtStream1_sum'))
print(fragment('windows'))
print(fragment('defs'))
print("""
noncomputable def spFrobWtB_bot (claim : KClaim E2) (k : Fin 32) (pt : List E2) : E2 :=
  spBotWtHi5 claim k pt + spBotWtYCont claim k pt + spBotWtStream claim k pt +
    spBotWtX 2752 60 448 claim k pt + spBotWtX 3200 1019 2 claim k pt
""")
print(section('theorem isMA_spFrobWtB_bot', '  have h3 : IsMA 21 (spBotWtStream1'))
print("""  have hx (r s n : ℕ) : IsMA 21 (spBotWtX r s n claim k) :=
    hma_sum _ _ fun _ _ ↦ hma_sum _ _ fun _ _ ↦ hma_sum _ _ fun _ _ ↦ (isMA_eqPt _ 21).smul _
  exact (((h1.add h2).add (isMA_spBotWtStream claim k)).add (hx 2752 60 448)).add (hx 3200 1019 2)
""")

print(fragment('stream'))
print(section('theorem spFrobWtB_bot_sum', '  rw [frob32_add_wt'))
print("""  rw [frob32_add_wt, frob32_add_wt, frob32_add_wt, frob32_add_wt,
    spBotWtHi5_sum q32 claim hshape hlow,
    spBotWtYCont_sum q32 claim hlow,
    spBotWtStream_sum q32 claim hlow,
    spBotWtX_sum 2752 60 448 (by decide) q32 claim hlow,
    spBotWtX_sum 3200 1019 2 (by decide) q32 claim hlow]""")
print(section('  -- Expand RHS `claimSumB`', '      (eqAtF (claim.point.drop 12) 0 *\n        ∑ x ∈ range 1590').replace('the 4 disjoint ranges!', 'the active input windows.'))
terms = [
    ('2752', 'x', 'streamWord q (17*x+l)'),
    ('448', '(2752 + x)', 'xOfB q (60 + x) l'),
    ('2', '(3200 + x)', 'xOfB q (1019 + x) l'),
]

def summands(factor):
    prefix = 'eqAtF (claim.point.drop 12) 0 *\n        ' if factor else ''
    return ' +\n      '.join(f"""      ({prefix}∑ x ∈ range {n}, eqAtF (claim.point.take 12) {row} *
          ∑ l ∈ range 17, ∑ z ∈ range 64, claim.weights.getD (64 * l + z) 0 *
            bitF (({word}).toBitVec.getLsbD z))""" for n, row, word in terms)
print(summands(True) + ' := by')
print(section('    have hsplit_add :', '        (∑ x ∈ range 1590, eqAtF'))
print(summands(False) + ' := by')
print("""      rw [show (3712 : ℕ) = 3202 + 510 from rfl, Finset.sum_range_add,
          show (3202 : ℕ) = 3200 + 2 from rfl, Finset.sum_range_add,
          show (3200 : ℕ) = 2752 + 448 from rfl, Finset.sum_range_add]
      have pad : ∑ x ∈ range 510, eqAtF (claim.point.take 12) (3202 + x) *
          ∑ l ∈ range 17, ∑ z ∈ range 64, claim.weights.getD (64 * l + z) 0 *
            bitF ((msgB29 q (3202 + x) l).toBitVec.getLsbD z) = 0 := by
        apply Finset.sum_eq_zero
        intro x _

        have hb0 (z : ℕ) : (0 : K).toBitVec.getLsbD z = false := by
          show (BF64.ofBitVec 0).toBitVec.getLsbD z = false
          rw [BF64.toBitVec_ofBitVec]; simp
        have no (l : ℕ) : msgB29 q (3202 + x) l = 0 := by
          rw [msgB29, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        simp only [no, hb0, bitF, Bool.false_eq_true, if_false, mul_zero, Finset.sum_const_zero]
      rw [show (3200 : ℕ) + 2 = 3202 by rfl, pad, add_zero]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
      all_goals
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have h := Finset.mem_range.mp hx
        refine congrArg (_ * ·) (Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_)
      · rw [msgB29, if_pos h]
      · rw [msgB29, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
      · rw [msgB29, if_neg (by omega), if_neg (by omega), if_pos (by omega),
          show 2752 + 448 + x - 3200 = x by omega]""")
print(source[source.index('    rw [hsplit_add, hmsg3712]'):])
