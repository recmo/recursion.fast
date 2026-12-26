"""Exact integer checks for the L0 dual, including all 64 frequency bands."""
import re
from fractions import Fraction as F
from pathlib import Path
from math import comb

S, G = 2**48, 2**30
n, d = 2**23, 32773
k = d + 1
# list bits -> agreement, pruning power, loss in millionths
profiles = {65: (132000, 7, 49118), 57: (135000, 6, 56684), 44: (139937, 4, 81951)}


def parameters(bits):
    m, p, e = profiles[bits]
    r = (n*k+m-1)//m
    retained = (2**bits+1)*k**(p+1)//r**(p+1)
    return m, p, e, r, retained


def lower(y, p, q):
    """48 bits of log2, rounded down after each squaring."""
    assert 2**100 <= y < 2**101
    a = p - q
    for _ in range(48):
        y = y*y >> 100
        bit = y >= 2**101
        y >>= bit
        a = 2*a + bit
    return a


def read():
    logs = {}
    bands = []
    for line in Path(__file__).with_name('grid.txt').read_text().splitlines():
        name = line.split()[1]
        if name.startswith('test'):
            t = int(line.split('⟨')[1].split(',')[0])
            rows = [tuple(map(int, x.split(','))) for x in re.findall(r'⟨([0-9,]+)⟩', line)]
            z, x, g, r = (F(a, b+1) for a,b in rows[:4])
            assert 3 <= t and z >= 16 and 0 < x <= 1 and g > 0 and r > 0
            pairs = comb(t, 2)
            mass = 1 + pairs*z*(x+F(d,2**64)) + g*((1+r)**t-1-t*r-pairs*r*r)
            for (y,p,q), lim in zip(rows[4:], (r/x,g*x,1+z,x,1/mass), strict=True):
                assert F(y*2**p,2**(100+q)) <= lim
            logs[name] = t, *[lower(*row) for row in rows[4:]]
        else:
            _, H, B, lo, hi = map(int,line.split('⟨')[1].split(',')[:5])
            assert H <= 0 <= B and 0 <= lo < hi <= G
            tests = []
            for entry in re.findall(r'⟨(test[^⟩]+)⟩',line):
                ref, _, t, w, a, b, v, _ = entry.split(',')
                t,w,a,b,v = map(int,(t,w,a,b,v))
                assert (t,a,b,v) == logs[ref][:4]
                K = max(a,v,3*a+b-v)
                assert w > 0 and K >= 3*S//2 and a >= 0 and v >= 0
                tests.append((t,w,a,b,v,K,*logs[ref][4:]))
            assert tests
            bands.append((H,B,lo,hi,tests))
    assert len(bands)==32 and bands[0][2]==0 and bands[-1][3]==G
    assert all(x[2] <= y[3] for y,x in zip(bands,bands[1:]))
    return bands


def score(j, pre, test, bonus):
    # Binomial probabilities for 0 through 3. Two lower bounds on E[max].
    t,w,a,b,v,*_ = test
    y = G-j
    f = y**(t-2)
    den = G**t
    p0, p1, p2 = f*y*y, f*t*j*y, f*comb(t,2)*j*j
    pair = v*(den-p0-p1) + bonus*(den-p0-p1-p2)
    p3 = comb(t,3)*j**3*y**(t-3)
    pair += S*(den-p0-p1-p2-p3)
    star = a*(t*j*(den//G)-p1-2*p2) + b*(den-p0-p1-p2) + v*p2
    return w*(max(pair,star) if pre else pair)//den


def check(band, m, bonus, N, e, *, width=0, J=0, tail=264):
    H,B,lo,hi,tests = band
    charge = 0
    for t,w,a,b,v,K,lx,lu in tests:
        loss = F(t*k*e,1000000) + F(m*comb(t,2),N)
        charge += w*(tail*S-lu*n-lx*(t-1)*k+K*loss)
    D = (m*S*S-J*width*S-H*k*S-B*S*(d+F(m-d,N))-charge)//n
    for pre,j,end in ((False,0,hi),(True,lo,G)):
        while j < end:
            total = sum(score(j,pre,test,bonus) for test in tests)
            h = (D+J*S*pre+B*S*j*j//(G*G)+total)//((S-H*pre)*(S//G))
            if h <= j:
                return False
            j = h
    return True


def verify(bands, bits, bonus=3*S//2):
    m,p,e,r,N = parameters(bits)
    assert k <= m and N*r**(p+1) <= (2**bits+1)*k**(p+1)
    assert F(p**p,(p+1)**(p+1)) + F(1,k) <= F(e,1000000)
    return [i for i,band in enumerate(bands) if not check(band,m,bonus,N,e)]


def fitted(bits):
    import json
    original = read()
    trials = [t for band in original for t in band[-1]]
    data = json.loads(Path(__file__).with_name('weights.json').read_text())[str(bits)]
    out = []
    for H,B,lo,hi,terms in data:
        assert 0<=lo<hi<=G and H<=0<=B and terms
        tests = []
        for i,w in terms:
            assert w>0 and trials[i][0] <= parameters(bits)[-1]
            t,_,*rest = trials[i]
            tests.append((t,w,*rest))
        out.append((H,B,lo,hi,tests))
    assert 0<len(out)<=64 and out[0][2]==0 and out[-1][3]==G
    assert all(x[2]<=y[3] for y,x in zip(out,out[1:]))
    return out


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run without -O so the input checks are enabled")
    for bits in profiles:
        bands = fitted(bits)
        failures = verify(bands, bits)
        if failures:
            raise SystemExit(f"{bits} bits failed bands {failures}")
        print(f"{bits} bits, {parameters(bits)[0]} agreements passed all {len(bands)} bands")
