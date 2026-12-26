"""Search a column count and agreement target. Run from this directory."""

import check as c, fit as f, json, sys
from fractions import Fraction as F
from math import ceil
from column_trials import make

cols = int(sys.argv[1])
k = {13: 26630, 14: 24838}[cols]
m = int(sys.argv[2])
c.k = f.k = k
c.d = f.d = k - 1
r = ceil(F(c.n * k, m))
f.trials = make(k)


def solve(lo, hi, depth=0):
    cost, row = f.fit(lo, hi, m, N, e / 1e6, width=W)
    if cost < m - 35:
        H, B, J, _, _, terms = row
        factor = 1 + 0.55 * (m / cost - 1)
        H, B, J = (round(factor * x) for x in (H, B, J))
        terms = [[i, round(w * factor)] for i, w in terms if round(w * factor)] or [
            [0, 1]
        ]
        tests = [(f.trials[i][0], w, *f.trials[i][2:]) for i, w in terms]
        if all(t[0] <= N for t in tests) and c.check(
            (H, B, lo, hi, tests), m, 3 * c.S // 2, N, e, width=W, J=J
        ):
            return [[H, B, J, lo, hi, terms]]
    if depth >= 16:
        raise ValueError((lo / c.G, hi / c.G, cost))
    mid = (lo + hi) // 2
    return solve(lo, mid, depth + 1) + solve(mid, hi, depth + 1)


def compact(rows):
    # Replace a triple by two checked intervals where possible.
    while len(rows) > 64:
        for i in range(len(rows) - 2):
            lo, hi = rows[i][3], rows[i + 2][4]
            for j in [5, 4, 6, 3, 7, 2, 8]:
                mid = lo + (hi - lo) * j // 10
                if mid == rows[i][4] or mid == rows[i + 1][4]:
                    continue
                try:
                    new = solve(lo, mid, 16) + solve(mid, hi, 16)
                except ValueError:
                    continue
                rows[i : i + 3] = new
                break
            else:
                continue
            break
        else:
            raise ValueError("could not compact to 64 bands")
    return rows


if not __debug__:
    raise RuntimeError("Enable assertions")
data = []
last, power = (40, 11) if m == 107500 else (20, 10)
cut = 460 if last == 40 else 225
for a, b, p in [
    (10, 14, 4),
    (14, 20, 4),
    (20, 26, 4),
    (26, 37, 4),
    (37, 60, 6),
    (60, 82, 6),
    (82, cut, 9),
    (cut, 3400, power),
]:
    l = a * k // 10
    W = min(c.n, b * k // 10)
    N = (
        (2**65 + 1)
        * l**5
        * max(3 * k, l) ** 2
        * max(7 * k, l) ** 3
        * max(last * k, l) ** (power - 9)
        // r ** (power + 1)
    )
    e = ceil((F(p**p, (p + 1) ** (p + 1)) + F(1, k)) * 10**6)
    try:
        rows = compact(solve(0, c.G))
        print(k, m, W, N, e, len(rows), "bands", flush=True)
        data.append(rows)
    except ValueError as ex:
        print("FAIL", W, ex, flush=True)
if len(data) == 8:
    print("total", sum(map(len, data)))
    open(f"fit-{cols}-{m}.json", "w").write(json.dumps(data))
else:
    sys.exit(1)
