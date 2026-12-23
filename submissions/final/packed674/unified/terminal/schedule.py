"""Model the 21-bit terminal wire, its ragged multiproofs and nonce selection."""
from collections import Counter
import math
from pathlib import Path
from random import Random
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / 'joint'))
from size import grid, ceildiv

# Keep the release degrees, four folds per level, list parameters and widths.
FRONT = 6208
FEES = 11416 - 6224
WIDTH = (256, 256, 240)
SHORT = (6, 3, 2)
SHORTEST = (3, 0, 0)
TARGET = 40960
FULL = (1 << 23, 1 << 22, 1 << 22)
BASE = (FULL[0], FULL[1], 9 << 18)
Q = (18, 13, 10)
BUDGET = (16, 5, 6)
DEN = 1 << 64


def threshold(i, n, m, draws):
    delta = 7 * ((1 << SHORT[i]) - 1) + 31 * ((1 << SHORTEST[i]) - 1)
    bad = (m + delta + 20) * ceildiv(1 << 40, n)
    t = (1 << (64 + 40 * draws - 130)) // bad ** draws
    height = (n - 1).bit_length()
    if not (0 < t < DEN and (n + delta)**draws <= 2 * n**draws):
        return None
    for k in range(SHORT[i]):
        div = 32 << (height - k)
        load = ceildiv(33*12*(1<<56)*t, div) + ceildiv(33*12*4*(33*(1<<51)*t+4440), div) + 8880
        if load << 139 > 1893 << (232 if k < SHORTEST[i] else 240):
            return None
    return t


def path_functions(i, n):
    height = (n - 1).bit_length()
    full = 1 << height
    deep = 2*n - full
    widths = [31] * (height - SHORT[i]) + [30] * (SHORT[i] - SHORTEST[i]) + [29] * SHORTEST[i]
    prefix = [0]
    for width in widths:
        prefix.append(prefix[-1] + width)

    def cost(draws):
        # A shallow leaf maps to its leftmost descendant one level down.
        total = 0
        last = None
        for p in sorted(set(draws)):
            pos = p if p < deep else 2*p - deep
            total += prefix[height - (p >= deep)]
            if last is not None:
                common = height - (pos ^ last).bit_length()
                total -= prefix[common] + 2 * widths[common]
            last = pos
        return total

    def heap(draws):
        # Independent check using the native tree::path traversal.
        nodes = {full + p if p < deep else n + p - deep for p in draws}
        total = 0
        while nodes:
            node = max(nodes)
            nodes.remove(node)
            if node == 1:
                break
            if node ^ 1 in nodes:
                nodes.remove(node ^ 1)
            else:
                total += widths[node.bit_length() - 2]
            nodes.add(node // 2)
        return total

    return cost, heap


def path_draws(i, n, q, repeats):
    rng = Random(674 + i)
    cost, heap = path_functions(i, n)
    deep = 2*n - (1 << (n - 1).bit_length())
    for test in [[0]*q, [0,1,n-1], [deep-1, min(n-1,deep), n-1]]:
        assert cost(test) == heap(test)
    counts = Counter()
    for j in range(repeats):
        ps = [rng.getrandbits(40) * n >> 40 for _ in range(q)]
        x = cost(ps)
        if j < 80:
            assert x == heap(ps)
        counts[x] += 1
    return counts


def best(paths, t, budget):
    # The window is followed by the first eligible draw if it was empty.
    # P(best <= x) = 1 - (1-p*F(x))^window + (1-p)^window*F(x).
    total = sum(paths.values())
    p = t / DEN
    empty = math.exp(budget * math.log1p(-p))
    count = 0
    prev = 0.0
    prob = {}
    for value, freq in sorted(paths.items()):
        count += freq
        f = count/total
        cdf = -math.expm1(budget * math.log1p(-p*f)) + empty*f
        if cdf > prev:
            prob[value] = cdf - prev
        prev = cdf
    assert abs(sum(prob.values()) - 1) < 1e-10
    return prob, budget + empty/p


def quantile(prob, level):
    s = 0.0
    for value, mass in sorted(prob.items()):
        s += mass
        if s >= level:
            return value
    raise ValueError(level)


def forecast(scenarios, repeats):
    paths = {}
    for name, domains, qs, ts, budgets in scenarios:
        fixed = FRONT + FEES + sum(q*w for q,w in zip(qs, WIDTH))
        pmf = {fixed:1.0}
        attempts = 0
        for i,(n,q,t,b) in enumerate(zip(domains,qs,ts,budgets)):
            key = i,n,q
            if key not in paths:
                paths[key] = path_draws(*key, repeats)
            p,work = best(paths[key], t, b*10**6)
            out = Counter()
            for u,pu in pmf.items():
                for v,pv in p.items():
                    out[u+v] += pu*pv
            pmf = out
            attempts += work
        assert abs(sum(pmf.values()) - 1) < 1e-9
        print(name, fixed, *(quantile(pmf,k) for k in (.05,.5,.95)),
              f'{sum(p for x,p in pmf.items() if x<TARGET):.4%}', f'{attempts/1e6:.1f}M', flush=True)


def plans(source):
    f = [grid(source, i, False) for i in range(3)]
    def params(domains, qs):
        return tuple(threshold(i,n,f[i](n),q) for i,(n,q) in enumerate(zip(domains,qs)))
    assert [f[i](n) for i,n in enumerate(FULL)] == [139937,11748,1331]
    assert params(FULL,(17,12,9)) == (20807050464,54181661054,316062102884)
    assert params(BASE,Q) == (1241277175149,19231137994910,21333302637708)
    for name, domains, qs, budgets in [
        ('release', BASE,Q,BUDGET),
        ('window', BASE,Q,(256,80,96)),
        ('same-domain', BASE,(17,12,10),(900,400,96)),
        ('last', FULL,(18,13,9),(256,80,96)),
        ('middle', FULL,(18,12,9),(256,400,96)),
        ('all', FULL,(17,12,9),(900,400,96)),
        ('large', FULL,(17,12,9),(3600,1600,384)),
    ]:
        ts = params(domains,qs)
        assert all(ts)
        yield name,domains,qs,ts,budgets


if __name__ == '__main__':
    source = Path(sys.argv[1]).read_text()
    print('schedule fixed p05 p50 p95 under-40-KiB mean-attempts')
    forecast(plans(source), int(sys.argv[2]) if len(sys.argv)>2 else 100000)
