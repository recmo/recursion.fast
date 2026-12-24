"""Generate the executable FE2 twin of the joint sponge and its equivalence proof."""
from pathlib import Path
import sys

source = Path(sys.argv[1]).read_text()

def section(a, b):
    p = source.index(a)
    return source[p:source.index(b, p)]

print(source[:source.index('/-! ## Fast `O(1)` 6-component')].replace(
    '`O(1)` 6-component', 'joint'))
print("""/-- Input rows for the signature and the two final statement hashes. -/
def jointXWindow {F : Type} [Field F] (r12 y9 : List F) (row src n : ℕ) : F :=
  ∑ j ∈ range n, eqAtF r12 (row + j) * eqAtF y9 (src + j)

def xChunkFactor {F : Type} [Field F] (r12 y9 : List F) (copyBit : ℕ) : F :=
  if copyBit = 1 then jointXWindow r12 y9 3200 507 2 else jointXWindow r12 y9 2752 60 448

theorem toE2_xChunkFactor (r12 y9 : List FE2) (copyBit : ℕ) :
    FE2.toE2 (xChunkFactor r12 y9 copyBit) = xChunkFactor (r12.map FE2.toE2) (y9.map FE2.toE2) copyBit := by
  unfold xChunkFactor jointXWindow
  split_ifs <;> simp only [← coe_tE, map_sum, map_mul, map_eqAtF]
""")
print(Path(__file__).with_name('faststream.lean.inc').read_text())
print(section('def spFrobWtB_botF ', '  -- 3. Stream1'))
print(section('  let lX :=', '  tHi5 + tY + tS1').replace('y9 12', 'y9 1').replace('y9 25', 'y9 0'))
print("  tHi5 + tY + spBotWtStreamF claim k pt + tX0 + tX1\n")
print(section('theorem toE2_spFrobWtB_botF ', '  -- Helper for Stream0'))
print("""  have hX : ∀ (row src n copyBit : ℕ), src + n ≤ 512 →
      eqAtF (ptK.drop 12) 0 *
        jointXWindow (ptK.take 12) ((pt.drop 1).take 9) row src n *
        eqPt (bitsF copyBit 1) ((pt.drop 10).take 1) *
        (eqPt (bitsF 0 1) (pt.take 1) * (∑ l ∈ range 17, eqPt (bitsF (992 + l) 10) (pt.drop 11) * SPB.encK wtK l 0) +
         eqPt (bitsF 1 1) (pt.take 1) * (∑ l ∈ range 17, eqPt (bitsF (992 + l) 10) (pt.drop 11) * SPB.encK wtK l 1)) =
      SPB.spBotWtX row (src + 512 * copyBit) n claim.dec k pt := by
    intro row src n copyBit hsrc
    unfold SPB.spBotWtX jointXWindow; dsimp only""")
print(section('    have h2 : eqPt (bitsF 0 1) (pt.take 1) * (∑ l ∈ range 17, eqPt', '    rw [Finset.mul_sum (s := range 512)'))
print("""    rw [Finset.mul_sum (s := range n), Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj0 := Finset.mem_range.mp hj
    have hj'' : src + j < 2 ^ 9 := by omega
    rw [Finset.mul_sum (s := range 17), Finset.mul_sum (s := range 17)]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [show src + 512 * copyBit + j = src + j + 512 * copyBit by omega]""")
print('\n'.join(line[2:] for line in section('      have hbits10 :', '    · rw [ite_eq_right h60').replace("j' + 512", "(src + j) + 512").replace("bitsF j' 9", "bitsF (src + j) 9").replace("hsplit 9 j'", "hsplit 9 (src + j)").splitlines()))
print("""  unfold spFrobWtB_botF SPB.spFrobWtB_bot
  dsimp only
  simp only [toE2_add']
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_) ?_""")
print(section('  · -- 1. Hi5', '  · -- 3. Stream1'))
print('  · exact toE2_spBotWtStreamF claim k pt')
for args in ['2752 60 448 0', '3200 507 2 1']:
    print('  · rw [← hX ' + args + ' (by decide)]')
    print(section("    simp only [toE2_mul', toE2_add', toE2_eqAtF, toE2_eqPtF, toE2_xChunkFactor", '  · -- 6. X0'))
print('end Lvm6.V')
