"""Generate the terminal 7-variable dot product for the joint trace."""
from pathlib import Path
import re
import sys

source = Path(sys.argv[1]).read_text()

def section(a, b):
    p = source.index(a)
    return source[p:source.index(b, p)]

def fragment(name):
    return Path(__file__).with_name(name + '.lean.inc').read_text().rstrip() + '\n\n'

def replace(s, a, b, fresh=''):
    p = s.index(a)
    return s[:p] + fresh + s[s.index(b, p):]

def copy_bits(s):
    # The upper nine-bit window is now used only for the two statement hashes.
    return re.sub(r'(xChunkFactorB? [^\n]*?)\b(12|25)(?= [*s]|\) sX| else |\) \*)',
                  lambda m: m[1]+('1' if m[2]=='12' else '0'), s)

print(source[:source.index('  unfold xChunkFactor\n')])
print("""  unfold xChunkFactor jointXWindow
  split_ifs <;> simp only [frobFE2_sum, frobFE2_mul, frobFE2_eqAtF]
""")
print(section('private theorem frobFE2_contShiftF', '  let u12 := m2B (rHi5.getD 12'))
print("""  let u21 := m2B (rHi5.getD 21 0) (dotGFArr rLo7P eqLo7P 1 0 63)
  let u24 := m2B (rHi5.getD 24 0) (dotGFArr rLo7P eqLo7P 80 79 31)
  let yFold := Array.ofFn (n := 4) fun s2 =>
    let base := 32 * s2.1
    (sumRangeFE2 21 fun u => m2B (uVal u) (sKA.getD (base + u) 0)) +
    m2B u21 (sKA.getD (base + 21) 0) +
    m2B u24 (sKA.getD (base + 24) 0)""")
print(section('  m2B m0 (sumRangeFE2 25 fun l =>', 'private def spBotStreamsGo'))
print(fragment('factx'))
print(copy_bits(section('private def spBotX10Go', '/-- Fast `O(1)` factored `spBot`')))
print(fragment('factstream'))
print(section('def spBotDot7U6 ', '  spBotStreams m0').replace('  let encP := prepareGather 17 fun l => encArr.getD l 0\n', ''))
print("""  spBotStreamJoint r12 m0 wt1P sigKP eqLo7K hiTabK sKA encArr +
  spBotX10 r12 m0 loK hiTabK sKAP encArr
""")
print(section('private theorem eqAtF_r12_75 ', '/-- Helper: `eqAtF r11'))
print(section('private theorem sum_contBlock ', 'private theorem cmTabF_4l_eq '))
print(section("private theorem list_range'_eq_map ", 'private theorem spBotStreams_row_eq'))
print(copy_bits(section('private theorem spBotX10Go_step', '           let tab1 := cmTabF')).rsplit('        frobFE2 k (', 1)[0])
print("""        frobFE2 k (spBotWtStreamF sp ⟨k, hk⟩ (lo ++ cubePtF 7 j ++ hi) * s.getD j 0) +""")
print(copy_bits(section('           let tab0 := cmTabF', '    have hcontSum :').split(' * s.getD j 0) +\n', 1)[1]).replace('Stream1+Stream0', 'Joint stream'))
cont = section('    have hcontSum :', '  · -- Components 3 & 4: Stream1')
cont = replace(cont, ' +\n        (∑ d ∈ range 9', '      intro s2 _', ' := by\n')
cont = replace(cont, '      have h1162 :', '      have h1996 :')
cont = replace(cont, '      have h3660 :', '      simp only [Nat.add_sub_cancel] at h1589')
cont = replace(cont, '        have h9 : ∑ d ∈ range 9', '        ring\n      · intro s2', '''        rw [h12, h53, h31, hrHi 12 (by omega), hrHi 15 (by omega)]
''')
cont = cont.replace('        have h10 := hsumA 10 (by omega)\n','')
cont = cont.replace('h1996, h1162, h3660]; ring', 'h1996]').replace(' and 1162 = 9 * 128 + 10', '')
for old, new in [('1589','2751'), ('1996','3152'), ('53','63'), ('76','80'), ('75','79'), ('15','24'), ('12','21')]:
    cont = re.sub(r'(?<!sp\.point\.drop )(?<!\w)h?' + old + r'\b', lambda m:m[0].replace(old,new), cont)
print(cont)
print(fragment('factstreamproof'))
print('  · -- Signature and statement windows')
print(copy_bits(section('    unfold spBotX10; dsimp only', '/- Split the 7-bit equality kernel at bit 3.')))
tail = source[source.index('/-- Horner-accumulated 32-conjugate'):].replace('spBotDot7Split ', 'spBotDot7U6 ')
print(replace(tail, '    rw [spBotDot7Split_eq', 'hbot, htop, hw]', '    rw ['))
