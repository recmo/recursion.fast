"""Generate aligned proof reads from #901's packed tape readers."""
from pathlib import Path
here = Path(__file__).parent
cert = (here.parent / 'lean' / 'CombinedCert.lean').read_text()
def block(a, b):
    start = cert.index(a)
    return cert[start:cert.index(b,start)]
text = '''import PackedExtHigh

-- Adapted from #901 CombinedCert by ext_input.py.
namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 10000

'''
text += block('def packedCell (k q : Nat)', 'def tapeStart (l : Fin 3)')
text = text.replace('Header.read3','readAt').replace('readAt,Header.align,readAt', 'readAt')
text = text.replace('1492','2847').replace('12082','22776')
text = text.replace('(packBytes (π.data.toList.drop 3)).getD','(packBytes π.data.toList).getD')
text = text.replace('Header.wf_read3 _ _ (by decide)','by simp [readAt,WF,Prim.dst,rA]')
text = text.replace('Header.lo_read3 _ _ (by decide)','by simp [readAt,Lo,Prim.dst,rA,regs]')
i = text.index('  · have he := ')
j = text.index('  · intro z hr hn', i)
text = text[:i] + '''  · have he := (readAt_sem I s hs 212 (5+k) (by decide) (by decide) (by decide) (by omega)).1
    refine he.trans ?_
    unfold I crTape
    rw [getD_toArray, tape_getD_proof c π log (by omega), ← List.getD_eq_getElem _ 0]
''' + text[j:]
text = text.replace('= 25 ∧', '= 12 ∧').replace('t = 24)', 't = 11)')
text = text.replace('1+26*n','1+13*n').replace('1+25*n','1+12*n')
(here / 'PackedExtInput.lean').write_text(text + 'end Packed674.Machine\n')
