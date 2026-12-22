"""Generate packed extractor conversion from #901's kernel-checked XIR proofs."""
from pathlib import Path
import re
p = Path(__file__).resolve().parent
src = (p.parent/'lean/CombinedCert.lean').read_text().splitlines()

def part(i,j):
    return '\n'.join(src[i-1:j])+'\n'

def write(name, parent, body):
    print(name,len(body.splitlines()), 'lines',len(re.findall(r'^(?:private )?theorem ',body,re.M)), 'theorems')
    (p/(name+'.lean')).write_text(''.join('import '+m+'\n' for m in parent.split()) +
      '\n-- Adapted from #901 CombinedCert by ext_transform.py.\n'+body)

write('PackedExtGrid','PackedCoefficients Subfield32Frame Subfield32NTT',part(10282,10577))
write('PackedExtBasis','PackedExtGrid',part(10579,10756))
s=part(10758,10911).replace('if l = 0 then 16 else if l = 1 then 12 else 8',
                             'if l = 0 then 15 else if l = 1 then 11 else 7')
s=s.replace('open Decoder (Recovered target)','open Decoder (Recovered)').replace('Fin (2^rounds l) → Polynomial E2','Nat → K[X]').replace('(target l P i hi)', '(P i)').replace('(target l P k hk)','(P k)').replace('(hd : DegLE (degree l) P)','(hd : ∀ a < width l, (P a).natDegree ≤ degree l)').replace('(Solver.component_deg _ _).trans (hd _)','hd k hk')
write('PackedExtTransform','PackedExtBasis',s)
write('PackedExtExpand','PackedExtTransform PackedEligibility',
      part(11361,11458)+part(11500,11689).replace('RowFold.terms l = dim l + RowFold.rounds l','RowFold.terms l = dim l + RowFold.rounds l + (if l = 0 then 2 else 0)'))
write('PackedExtReverse','PackedExtExpand',
      part(12523,12703).replace('terms Table Ready','terms Table')+'end Lvm6.Balanced.Basis\n')
write('PackedExtShift','PackedExtReverse',part(12731,13066))
write('PackedExtPasses','PackedExtShift',part(13068,13229))
write('PackedExtWalk','PackedExtPasses',part(13231,13433))
write('PackedExtForward','PackedExtWalk',
      part(13435,13518).replace('open RowFold (Ready)','def lowBase : Nat := 2^33+2^22')+part(13550,13642)+'end Lvm6.Balanced.Basis\n')
