"""Directed L2 band bounds using one mean per block of predecessor counts."""
from functools import lru_cache
from heapq import heappop, heappush
import json
from math import comb
from pathlib import Path

from radius_arithmetic import D, S, U, log, power, up

ROOT = Path(__file__).parent

N, M, K = 2752512, 590, 101
TARGET = 134734  # in thousandths
Q, R, X = 2**64, 82772439736412144, 942879540
B, BONUS, COST = 13186891, 1443457336, 20399265707270
UNIT = D*S*U
SLOPE = {c: log(c+1, c-1) for c in range(2, 17)}


@lru_cache(maxsize=60000)
def hit(x, t):
    if t < 2:
        return 0, 0
    a, b = power(x, t-1)
    f = D+(t-1)*x
    return max(0, S-up(b*f, D)), S-a*f//D


@lru_cache(maxsize=60000)
def site(x, t):
    lo, hi = hit(x, t)
    per = t*(S-power(x, t-1)[1])
    tail, bonus = lo, 0
    for c in range(2, min(t, 17)):
        mass = up(power(x, t-c)[1]*comb(t, c)*x**c, D**c)
        tail = max(0, tail-mass)
        bonus += tail*SLOPE[c]
    return lo, hi, per, bonus


@lru_cache(maxsize=120000)
def block(x, a, b):
    """Mean of the second-hit probabilities on [a,b), with boundary values."""
    if not x:
        return 0, 0, 0, 0
    left, right = power(x, a-1), power(x, b-1)
    f, g = 2*D+(a-2)*x, 2*D+(b-2)*x
    size = x*(b-a)
    low = S-up(left[1]*f-right[0]*g, size)
    high = S-(left[0]*f-right[1]*g)//size
    return max(0, low), min(S, high), hit(x, a)[0], hit(x, b-1)[1]


def partition(t, ds, groups):
    draws = [d for count, d in ds for _ in range(count)]
    assert len(draws) == t-1 and min(draws) > 0 and groups > 0
    g = min(t-1, groups)
    edges = sorted({1+((t-1)*i*i+g*g//2)//(g*g) for i in range(g+1)})
    for a, b in zip(edges, edges[1:]):
        yield a, b, sum(draws[a-1:b-1])//(b-a)


def grouped(t, ds, lo, hi, count, groups):
    err = up(N*S, 4*M*count)
    rows = []
    # Predecessor count zero contributes the same constant on both sides.
    for a, b, d in [(0, 1, K*D//M), *partition(t, ds, groups)]:
        l, _, start, end = block(lo, a, b) if a else (0,)*4
        u = block(hi, a, b)[1] if a else 0
        debit = err*S+up(COST*(4*(S-l)**2+(end-start)**2), 4*S)
        rows.append((a, b, d, l, u, debit))

    def subtotal(x, y, inside):
        total = 0
        for a, b, d, l, u, debit in rows:
            v, _, first, _ = block(x, a, b) if a else (0,)*4
            _, w, _, last = block(y, a, b) if a else (0,)*4
            # The numerator of the variance and hinge corrections uses 100 M².
            fixed = 100*M*M*debit+25*M*(M-K)*(last-first)**2

            def endpoint(z):
                saving = (48*M*M*max(0, z-u)**2 if inside else
                          100*M*K*max(0, l-z)**2)
                loss = fixed+100*((M*z-K*S)**2+K*M*z*(S-z))-saving
                return ((M*z+K*S)//(2*M)-up(d*S, 4*D)
                        -up(D*loss, 400*d*S*M*M))

            total += (b-a)*min(endpoint(v), endpoint(w))
        return total

    return subtotal


def trial(term, lo, hi, count, groups):
    weight, kind, t, *args = term
    c = comb(t, 2)
    assert t >= 2 and weight > 0
    if kind == "t":
        w, q, r, ds = args
        high = S-S*(D-r)**(t-1)*(D+(t-1)*r)//D**t
        factor, odds = log(Q, 101+w), log(r, D-r)
        pair = factor+log(q*S, (D-q)*high)+2*odds+t*log(D-r, D)-2*B
        clip = factor+odds-B
        assert min(clip, pair) >= 0
        fixed = N*log(D-q, D)+K*(t-1)*log(w, Q)
        loss = 132
        subtotal = grouped(t, ds, lo, hi, count, groups)
    elif kind == "i":
        w, g, q, z = args
        pair = log(Q*z, (101+w)*100*c)
        price = log(g*(100+z), 100*(D-g))+t*log(D-q, D)+log(w, Q)
        assert price < 0 and lo > 0
        fixed = N*log(100*(D-g), D*(100+z))+t*K*log(q, D-q)+K*log(Q, w)+t*BONUS
        loss = 65
    else:
        assert kind == "p"
        r, f, g = args
        z = N*10000
        pair = log(Q*R*100*M*t*f, (101*R+Q)*z*c)
        fixed = N*log(z, z+100*M*t*(f+g))-X*K*(t-1)-up(X*t*3341*K, 10000)
        loss = 83
        rates = [(log(R*a, b), log(M*t*g*j, z)+t*log(b, a+b)-X)
                 for a, b, j in ((r, D-r, 84), (D+r, D-r, 9), (D-1, 1, 7))]
        assert all(a > 0 and b < 0 for a, b in rates)
    assert pair >= 0
    fixed -= 280*U+up(loss*M*c*U, count)

    def evaluate(x, y, inside):
        if kind == "i" and inside:
            gain = price*S*D//x
        elif kind == "t":
            gain = pair*hit(x, t)[0]*D//y + B*t*(S-power(x, t-1)[1])
            gain += clip*subtotal(x, y, inside)
        else:
            low, _, per, bonus = site(x, t)
            gain = (pair*low+bonus)*D//y
            if inside and x:
                upper = up(hit(y, t)[1]*D, x)
                gain = max(gain, *(a*per+b*upper for a, b in rates))
        return weight*(S*fixed+M*gain)//((t-1)*K)


    def chord(x, y):
        # Curvature of frequency times payoff, divided by t(t-1).
        if kind == "t":
            curv = pair + 2*B + 3*clip
        else:
            assert pair >= 2*U
            curv = up(pair*power(x, t-2)[1], S)
        return up(weight*M*curv*t*(y-x)**2*S, K*8*D*x)
    return evaluate, chord


def cover(row, count, groups=16):
    """Return both certified integer floors and the right endpoints of each cover.

    Each heap partitions its side. Only the cell with the lowest bound
    on either side can change the final margin. Point evaluations choose
    which side to refine and never enter that margin.
    """
    lo, hi, dual, *rest = row
    fee = rest[0] if len(rest) == 2 else 0
    assert 0 <= lo < hi <= D and min(dual, fee) >= 0
    checks = [trial(t, lo, hi, count, groups) for t in rest[-1]]

    def bound(x, y, side):
        if not side and y > x > 0:
            return min(coarse(x, x, side), coarse(y, y, side))-sum(c(x, y) for _, c in checks)
        return coarse(x, y, side)

    @lru_cache(maxsize=2048)
    def coarse(x, y, side):
        value = dual*S*U*(M*D-N*y)//(N*y)
        value += fee*S*U*(1000*M*D*side-2*TARGET*y)//(1000*M*y)
        return value+sum(f(x, y, side) for f, _ in checks)

    def shorten(x, heap, side):
        limit = heap[0][0]
        end = D if side else hi
        result = []
        while x < end:
            low, high = x, end+1
            if bound(x, end, side) >= limit:
                result.append(end)
                break
            while high-low > max(1, (low-x)//50):
                mid = (low+high)//2
                if bound(x, mid, side) >= limit:
                    low = mid
                else:
                    high = mid
            if low == x:
                return limit, sorted(y for _, _, y in heap)
            x = low
            result.append(x)
        return limit, result

    heaps = [[], []]
    best = [10**80]*2

    def add(x, y, side):
        heappush(heaps[side], (bound(x, y, side), x, y))
        best[side] = min(best[side], bound(y, y, side))

    add(0, hi, 0)
    add(lo, D, 1)
    masses = (1000*M-TARGET, TARGET)
    while True:
        margin = sum(h[0][0]*w for h, w in zip(heaps, masses))
        if margin > 0:
            return [shorten(0, heaps[0], 0), shorten(lo, heaps[1], 1)]
        options = [i for i in range(2) if heaps[i][0][2]-heaps[i][0][1] > 1]
        assert options, (lo, hi, margin)
        side = max(options, key=lambda i: masses[i]*(best[i]-heaps[i][0][0]))
        _, x, y = heappop(heaps[side])
        mid = (x+y)//2
        add(x, mid, side)
        add(mid, y, side)


def certify(row, count, groups=16):
    (o, outside), (i, inside) = cover(row, count, groups)
    return ((1000*M-TARGET)*o+TARGET*i)/(1000*M*UNIT), len(outside)+len(inside)


if __name__ == "__main__":
    _, narrow, _, small, wide, large = json.loads((ROOT/"radius_cut2.json").read_text())
    for count, bands in ((narrow, small), (wide, large)):
        for row in bands:
            print(count, row[0], *certify(row, count), flush=True)
