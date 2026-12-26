"""Width-sensitive pruning experiment. Only --fit requires SciPy."""
import json
from pathlib import Path
from fractions import Fraction as F
from check import G, S, n, k, read, check

m = 130000
r = (n*k+m-1)//m
weights = Path(__file__).with_name("width.json")


def regimes():
    # Width potential w^5 max(w, 3k)^5. At w >= 3.5k the
    # low-width competing subsets pay an extra factor (6/7)^5.
    low, high = F(81951,10**6), F(38773,10**6)
    assert F(4**4,5**5)+F(1,k) <= low
    assert F(9**9,10**10)+F(1,k) <= high
    assert low*F(6,7)**5 <= high
    for start, end, loss in [(k,2*k,low),(2*k,7*k//2,low),(7*k//2,n,high)]:
        N = (2**65+1)*start**5*max(start,3*k)**5//r**10
        yield end, N, loss


def search(width, N, loss):
    from fit import fit, trials

    def split(lo, hi):
        cost, row = fit(lo, hi, m, N, float(loss), width=width)
        if cost < (127800 if width < n else 129680):
            H, B, J, _, _, terms = row
            # Spend most of the slack on a larger pointwise margin.
            # The resulting certified cells can span many more grid points.
            factor = 1 + .8 * (m / cost - 1)
            H, B, J = (round(factor*x) for x in (H, B, J))
            terms = [[i, round(w*factor)] for i,w in terms if round(w*factor)] or [[0,1]]
            tests = [(trials[i][0], w, *trials[i][2:]) for i,w in terms]
            if check((H,B,lo,hi,tests), m, 3*S//2, N, loss*10**6, width=width, J=J):
                return [[H,B,J,lo,hi,terms]]
        mid = (lo + hi)//2
        assert lo < mid < hi, (cost,lo,hi)
        return split(lo,mid) + split(mid,hi)

    return split(0,G)


def verify():
    trials = [t for band in read() for t in band[-1]]
    assert k <= m and r >= 3*k and n*k <= r*m
    for (width, N, loss), rows in zip(regimes(), json.loads(weights.read_text()), strict=True):
        assert 0 < len(rows) <= 64
        end = 0
        for H,B,J,l,h,terms in rows:
            assert H <= 0 <= min(J,B) and 0 <= l <= end and l < h <= G and terms
            end = h
            tests = []
            for i,w in terms:
                t,_,*rest = trials[i]
                assert w > 0 and t <= N
                tests.append((t,w,*rest))
            assert check((H,B,l,h,tests),m,3*S//2,N,loss*10**6,
                         width=width,J=J,tail=264), (width,l,h)
        assert end == G
        print(f"Width <= {width}, retained >= {N}, {len(rows)} bands passed")


if __name__ == "__main__":
    import sys
    if "--fit" in sys.argv:
        weights.write_text(json.dumps([search(*args) for args in regimes()]))
    if not __debug__:
        raise RuntimeError("Run without -O to enable exact checks")
    verify()
