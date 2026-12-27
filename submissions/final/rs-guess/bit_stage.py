"""Generate bit-level graded modules from the shared whole-byte package."""
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent


def between(src, start, stop, replacement):
    a = src.index(start)
    b = src.index(stop, a)
    return src[:a] + replacement + src[b:]


def reader(s):
    s = 'import BitGrade\n' + s
    s = between(s, '  if d = 0 then 32', 'def header', '''  if d = 0 then 32 else BitGrade.grade l.idx r

theorem width_ok (l : Layer) (i : Nat) :
    (7 ≤ width l i ∧ width l i < 23) ∨ width l i = 31 ∨ width l i = 32 := by
  unfold width
  dsimp only
  split
  · exact .inr (.inr rfl)
  · exact (BitGrade.range _ _).imp_right Or.inl

''')
    s = s.replace('then 224 else 240', 'then 160 else 128').replace(
        '(32 - width l id)', 'mchgDropBits (width l id)')
    wire = (HERE / 'BitPaths.lean').read_text()
    wire = wire[wire.index('def wordAt'):wire.index('end Packed674.Columns14.BitPaths')]
    wire = wire.replace('sibling (width l i)', 'sibling (mchgBitWidth (width l i))')
    s = between(s, 'open Layer (Live sibling little)', 'def positions',
                'open Layer (Live little)\nopen Lvm6.CompactB\n' + wire)
    return s.replace('live c.path).bind', 'live (8*c.path)).bind')


def binding(s):
    s = 'import BitGrade\n' + s
    s = between(s, '  if d = 0 then 32', 'def classify', '''  if d = 0 then 32 else BitGrade.grade t (height t - d)

theorem bytes_ok (t d : Nat) :
    (7 ≤ bytes t d ∧ bytes t d < 23) ∨ bytes t d = 31 ∨ bytes t d = 32 := by
  unfold bytes
  split
  · exact .inr (.inr rfl)
  · exact (BitGrade.range _ _).imp_right Or.inl

''')
    s = between(s, '  unfold bytes at *', 'end Packed674.JointBinding', '''  rw [bytes,if_neg (by omega)] at eq
  rw [bytes]
  split
  · decide
  · rw [show height t - (d-1) = height t - d + 1 by omega,BitGrade.top _ _ eq]

''')
    s = between(s, '      have hbw_bounds :', '      set term', '''      obtain ⟨hbw32,hbwMin,hbwMax⟩ := BitGrade.limits (bytes_ok tree d)
''')
    s = s.replace('        have hge23 : 23 ≤ bytes tree d := by omega\n','')
    s = s.replace('card_filter_mem_le _ _ _ (card_trimMchg_fiber hge23)',
                  'card_filter_mem_le _ _ _ (card_trimMchg_any_fiber hbw32)')
    s = s.replace('              rw [show 8 * (32 - bytes tree d) = 256 - 8 * bytes tree d by omega]\n','')
    s = s.replace('8 * (32 - bytes tree d)', 'mchgDropBits (bytes tree d)')
    for a in ('bytes tree d', 'bytes p.1 p.2'):
        s = s.replace('8 * ' + a, 'mchgBitWidth (' + a + ')')
    return s


def price(s):
    s = between(s,'def width (k : Fin 3)', 'theorem draw_bound', '''def width (k : Fin 3) (r : Nat) := BitGrade.grade k r

''')
    s = s.replace('2^(8 * width k r)', '2^(Lvm.Bip.mchgBitWidth (width k r))')
    return between(s, '  have h : r < 14', 'theorem ticket_reserve', '''  have h : r < 16 := by
    by_contra! h
    simp [width,BitGrade.grade,not_lt.mpr h] at short
  revert short; fin_cases k <;> interval_cases r <;> decide +kernel

''')


def late(s):
    s = between(s, '    load l i.log2 * 2^139', 'theorem fiber_price', '''    load l i.log2 * 2^139 ≤ 54 * 2^(mchgBitWidth (Columns14.Trial.width l i)) := by
  have hw := (BitGrade.limits (Columns14.Trial.width_ok l i)).2.1
  have h : passing l * 2^139 ≤ 54 * 2^232 := by cases l <;> decide +kernel
  exact h.trans (Nat.mul_le_mul_left 54 (Nat.pow_le_pow_right (by decide) hw))

''')
    return between(s, '  have hw : 23 ≤ Columns14.Trial.width', '  apply (Nat.mul_le_mul_right _ (h.trans', '''  obtain ⟨hw,_,hiw⟩ := BitGrade.limits (Columns14.Trial.width_ok l i)
  have h := card_filter_mem_le (trimMchg (Columns14.Trial.width l i)) s _ (card_trimMchg_any_fiber hw)
  have he : mchgBitWidth (Columns14.Trial.width l i) + mchgDropBits (Columns14.Trial.width l i) = 256 := by
    unfold mchgDropBits
    omega
''')


def replay(s):
    s = s.replace('open Layer (Live sibling query_inv)', 'open Layer (Live query_inv)')
    return between(s,'    · by_cases hb : k+w ≤ buf.size','theorem ascend_valid', '''    · simp [sibling,hj,guard] at e
      split at e <;> simp_all

''')


def resize_lookup(s):
    # The bit-aware mask computes both words in 33 primitives, down from 34 (two machine instructions).
    return (s.replace('lookMchgDynSize 0 = 370', 'lookMchgDynSize 0 = 368')
             .replace('lookMchgDynCost 0 = 7612', 'lookMchgDynCost 0 = 7610')
             .replace('lookMchgDynCost l.sortLeaf = 7612', 'lookMchgDynCost l.sortLeaf = 7610'))


def unified(s):
    # The legacy machine also contains 281 dynamic lookups. Its exact
    # size is recomputed by the existing terminal_size kernel proof.
    old = 'if Layer.first.payloadSize = 224 then 456461 else 456437'
    if s.count(old) != 1:
        raise ValueError('unexpected legacy terminal size expression')
    return s.replace(old, '455899')


def pipeline(s):
    s = s.replace('469844', '469282').replace('1030579', '1030017')
    return resize_lookup(s).replace('then 224 else 240) + (32 - Columns14.Trial.width l i)',
                     'then 160 else 128) + mchgDropBits (Columns14.Trial.width l i)')


def hits(s):
    return s.replace('by unfold bytes; split_ifs <;> omega',
                     '''by
    rw [bytes,if_neg (by omega)]
    have := BitGrade.range l.idx (height l.idx - i.log2)
    omega''')


def legacy(s):
    return s.replace('  unfold ansWMchg\n  rw [hHdr, ansW_entry4', '''  have low : (hdr5Word (l.nodeTag i) (l.idx * 2^29 + i)).toNat % 256 = (l.nodeTag i).toNat := by
    unfold hdr5Word
    have := UInt8.toNat_lt (l.nodeTag i)
    have hlt : (l.nodeTag i).toNat + 256 * ((l.idx * 2^29+i) % 2^32) < 2^64 := by omega
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    omega
  have mask : mchgMask64Byte ((l.nodeTag i).toNat) = mchgMask64 (mchgWidthCode (l.width i)) := by
    unfold nodeTag
    split <;> rcases hw with h | h | h | h <;> rw [h] <;> decide
  unfold ansWMchg
  rw [hHdr, ansW_entry4''',1).replace('rw [hmod16, wordLabelMchg2_eq_mask', 'rw [low, mask, hmod16, wordLabelMchg2_eq_mask',1)


def path_proof(s):
    s = s.replace('  rw [mchgHdr5OfQuery,mchgWidthOfQuery,trial_index_parts',
                  '  delta mchgWidthOfQuery\n  rw [mchgHdr5OfQuery,trial_index_parts')
    s = between(s,'  have hw : (Columns14.Trial.width', 'theorem trial_leaf_depth', '''  have hw := Columns14.Trial.width_ok l i
  dsimp only
  unfold trialTag
  generalize Columns14.Trial.width l i = w at hw ⊢
  rcases hw with ⟨lo,hi⟩ | rfl | rfl
  · interval_cases w <;> split <;> decide
  · split <;> decide
  · split <;> decide

''')
    return between(s, '  have hw : (Columns14.Trial.width', '-- The old metadata', '''  have hw := Columns14.Trial.width_ok l i
  have good : Columns14.Trial.width l i < 23 ∨ Columns14.Trial.width l i = 31 ∨
      Columns14.Trial.width l i = 32 := by omega
  have low : (hdr5Word (l.trialTag i) (l.idx * 2^29 + i)).toNat % 256 = (l.trialTag i).toNat := by
    unfold hdr5Word
    have := UInt8.toNat_lt (l.trialTag i)
    have hlt : (l.trialTag i).toNat + 256 * ((l.idx * 2^29+i) % 2^32) < 2^64 := by omega
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    omega
  have mask : mchgMask64Byte ((l.trialTag i).toNat) =
      (BitVec.ofNat 64 0xFFFFFFFFFFFFFFFF) <<< mchgDropBits (Columns14.Trial.width l i) := by
    unfold trialTag
    generalize Columns14.Trial.width l i = w at hw ⊢
    rcases hw with ⟨lo,hi⟩ | rfl | rfl
    · interval_cases w <;> split <;> decide
    · split <;> decide
    · split <;> decide
  have early (b : Nat) (v : Word) :
      wordLabelMchg2 (Columns14.Trial.width l i) v = v &&& mchgMask2_64 b := by
    rw [wordLabelMchg2,if_neg (by omega)]
    have same : mchgMask2_64 b = BitVec.allOnes 64 := by
      unfold mchgMask2_64
      split <;> decide
    rw [same,BitVec.and_allOnes]
  unfold ansWMchg
  rw [hHdr, ansW_entry4 c π L hs hq ht hk, ← lanesLabelMchg_1bit_digest good]
  unfold lanesLabelMchg mchgMask2Word mchgMaskWord
  rw [low,mask,wordLabelMchg_1bit_eq_mask good,← early]
  rfl

''')


def stage(base, out):
    out.mkdir(exist_ok=True)
    for name in ('BipartiteIndex','BipartiteMerkle'):
        shutil.copyfile(base / (name+'.lean'), out / (name+'.lean'))
    subprocess.run(['patch','--batch','--fuzz=0','-p1','-i',str(HERE/'bit_index.patch')],cwd=out,check=True)
    shutil.copyfile(HERE/'BitGrade.lean',out/'BitGrade.lean')
    for name, f in [('PackedBundle0318', resize_lookup), ('PackedBundle0352', resize_lookup),
                    ('UnifiedCertificate', unified), ('ColumnInputs', resize_lookup), ('SharedChain', resize_lookup),
                    ('TrialReader',reader), ('JointBinding',binding), ('JointPrice',price),
                    ('SharedLate',late), ('SharedPipeline',pipeline), ('SharedReplay',replay),
                    ('SharedHits',hits), ('PackedBundle0303',legacy), ('SharedPath',path_proof)]:
        path = name + '.lean'
        (out/path).write_text(f((base/path).read_text()))


if __name__ == '__main__':
    stage(Path(sys.argv[1]),Path(sys.argv[2]))
