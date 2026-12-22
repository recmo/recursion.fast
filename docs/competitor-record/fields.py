"""Numerical field sensitivity. Keep the checkout's seed path parameters fixed."""
from fractions import Fraction as F
import re
from math import comb,log2
from bands import source

def mass(bits,d,L,cuts,g):
    Q=2**bits
    result=F(0)
    for m,c in enumerate(reversed(cuts)):
        t=(c+2)*Q
        k=6+len(cuts)-1-m
        seed=F(Q**2*(Q**2-1)*(Q**2-2)*L**3*(d+1+m)**k,t*(t-1)*(t-2*Q)*Q**k)
        result=seed+result*Q/g
    return result*Q/g

for i,d,L,cuts,g in [(0,32773,65,[1395,2955,6261,13265],6889),
                     (1,2051,66,[9,26,81,257],128),(2,131,70,[2,4,10,28],11)]:
    rows=re.findall(rf'def test{i}_\d+ : RawTrial := (.*)',source)
    bad=0
    for row in rows:
        t=int(row[1:].split(',')[0])
        assert t<=2**[18,23,22][i]
        z,x,rho,r=[F(int(x),int(y)+1) for x,y in re.findall(r'⟨(\d+),(\d+)⟩',row)]
        y,a,b=map(int,re.findall(r'⟨(\d+),(\d+),(\d+)⟩',row)[-1])
        lu=F(y*2**a,2**(100+b))
        # Nonnegative omitted terms. Sufficient to show this witness fails.
        bad+=lu*(1+comb(t,2)*z*(x+F(d,2**32))+rho*comb(t,3)*r**3)>1
    print(i,'GF32 point witness failures at least',bad,'/',len(rows))
    ratios=[mass(b,d,2**L,cuts,g) for b in (64,96,128,256)]
    print('log2(seed mass / reserve)',[round(log2(v),2) for v in ratios])
    assert ratios[2]<=1
