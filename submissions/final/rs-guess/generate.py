"""Emit a Lean certificate to stdout. The generated grid is untrusted."""
from math import ceil, comb
from fractions import Fraction
from pathlib import Path
import re
import json
import sys
import width
from check import read, fitted, score, S, G, n, k, d, profiles, parameters

BONUS = 3*S//2


def emit_band(index, band, names, M, e, N, W, *, individual=True):
    H, B, J, lo, hi, tests = band
    charge = 0
    entries = []
    for t, w, a, b, v, K, lx, lu in tests:
        assert b <= 0
        name = names[t, a, b, v]
        fee = ceil(K*(Fraction(t*k*e,1000000) + Fraction(M*comb(t,2),N)))
        cost = fee - lu*n - lx*(t-1)*k
        charge += w*(264*S+cost)
        entries.append(f'⟨{name},{fee},{t},{w},{a},{b},{v},{cost}⟩')
    D = (M*S*S-J*W*S-H*k*S-B*S*(d+Fraction(M-d,N))-charge)//n

    assert D >= 0

    def cells(pre, j, end):
        out = []
        while j < end:
            total = sum(score(j,pre,test,BONUS) for test in tests)
            h = (D+J*S*pre+B*S*j*j//(G*G)+total)//((S-H*pre)*(S//G))
            assert j < h, (index, j)
            j = min(h, end)
            out.append(j)
        return out

    print(f'def band{index} : RawBand := ⟨{D},{J},{H},{B},{lo},{hi},'
          f'[{",".join(entries)}],{cells(True,lo,G)},{cells(False,0,hi)}⟩')
    if individual:
        print(f'theorem ok{index} : band{index}.check layer widthCap = true := by decide +kernel')


def covers():
    for bits in profiles:
        M, _, e, _, N = parameters(bits)
        yield f'B{bits}', M, e, N, n, [(H,B,0,l,h,t) for H,B,l,h,t in fitted(bits)]
    trials = [t for band in read() for t in band[-1]]
    data = json.loads(width.weights.read_text())
    for (W,N,loss),rows in zip(width.regimes(), data, strict=True):
        bands = []
        for H,B,J,l,h,terms in rows:
            tests = [(trials[i][0],w,*trials[i][2:]) for i,w in terms]
            bands.append((H,B,J,l,h,tests))
        yield f'W{W}', width.m, int(loss*10**6), N, W, bands


def main():
    print('''import Dual
namespace Lvm6.Balanced.Adaptive.DensePrefix.Guess
set_option maxHeartbeats 10000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 32768
noncomputable section''')

    width_only = '--width' in sys.argv
    names = {}
    for line in Path(__file__).with_name('grid.txt').read_text().splitlines():
        if width_only:
            line = line.replace('test0_', 'testWidth_')
        if line.startswith('def test'):
            print(line)
        for entry in re.findall(r'⟨(test[^⟩]+)⟩',line):
            ref, _, t, _, a, b, v, _ = entry.split(',')
            names[tuple(map(int,(t,a,b,v)))] = ref
    for name,M,e,N,W,bands in covers():
        if name.startswith('W') != width_only:
            continue
        print(f'namespace {name}')
        print(f'def layer : Layer := ⟨{n},{d},{M},{N},{e}⟩')
        print(f'def widthCap : Nat := {W}')
        for i, band in enumerate(bands):
            emit_band(i,band,names,M,e,N,W)
        print('def rows := [' + ','.join(f'band{i}' for i in range(len(bands))) + ']')
        print('theorem covered : bandsOK rows = true := by decide +kernel')
        print('theorem checked : rows.all (fun b => b.check layer widthCap) = true := by')
        print('  simp only [rows,List.all_cons,List.all_nil,Bool.and_self,' +
              ','.join(f'ok{i}' for i in range(len(bands))) + ']')
        print('def certifiedCover := layerCover layer widthCap rows covered checked')
        print(f'end {name}')
    print('''end
end Lvm6.Balanced.Adaptive.DensePrefix.Guess''')


if __name__ == '__main__':
    main()
