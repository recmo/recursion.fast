"""Small exact example for RadiusQuadratic.md, using GF(64)."""
from functools import reduce
from itertools import product
from operator import xor


def times(a, b):
    value = 0
    while b:
        if b & 1:
            value ^= a
        a = 2*a ^ (67 if a & 32 else 0)  # X^6 + X + 1
        b >>= 1
    return value


M = [[times(a, b) for b in range(64)] for a in range(64)]
inv = [0] + [M[a].index(1) for a in range(1, 64)]


def dot(x, y):
    return reduce(xor, (M[a][b] for a, b in zip(x, y, strict=True)), 0)


def kernel(mat, n):
    pivots = {}
    for row in mat:
        for i, basis in pivots.items():
            row = [x ^ M[row[i]][y] for x, y in zip(row, basis, strict=True)]
        j = next((i for i, a in enumerate(row) if a), None)
        if j is not None:
            pivots[j] = [M[inv[row[j]]][a] for a in row]
    for i in range(n):
        if i not in pivots:
            x = [int(i == j) for j in range(n)]
            for j, basis in reversed(pivots.items()):
                x[j] = dot(basis, x)
            yield x


# Homogeneous points over the subfield GF(4) and prescribed lines.
points = [(0,1,3), (1,0,0), (1,0,1), (0,1,0), (1,1,3), (1,3,1),
          (1,3,3), (1,2,0), (1,2,2), (0,1,1), (1,2,1), (1,3,2)]
sites = [(3,2,10,5), (3,8,11), (9,2,11), (3,1,7), (0,8,5),
         (3,4,6), (7,10,8), (9,1,8,6), (5,11,6), (2,4,8),
         (9,4,7,5), (0,1,4,10)]


def chart(rows):
    a = next(i for i in range(64) if M[i][i] == i ^ 1)
    sub = (0, 1, a, a ^ 1)
    out = []
    for p in points:
        u, v, w = [dot(r, [sub[i] for i in p]) for r in rows]
        if not w:
            return
        out.append((M[u][inv[w]], M[v][inv[w]]))
    if len(set(out)) != len(points):
        return
    xs = []
    for i, j, *rest in sites:
        b = out[i][1] ^ out[j][1]
        if not b:
            return
        x = M[out[i][0] ^ out[j][0]][inv[b]]
        assert len({dot(out[h], (1, x)) for h in (i, j, *rest)}) == 1
        xs.append(x)
    if len(set(xs)) == len(xs):
        return out, xs


def check(rows):
    f, xs = chart(rows)
    triples = [(x, i, j, h) for x, (i, j, *rest) in zip(xs, sites, strict=True)
               for h in rest]
    # Fix the first four points as a projective frame.
    for i, j, h in product(range(4), repeat=3):
        if i < j < h:
            assert M[f[i][0]^f[j][0]][f[i][1]^f[h][1]] != M[f[i][1]^f[j][1]][f[i][0]^f[h][0]]

    def terms(vec, frozen=True):
        v = ([(0, 0)]*4 if frozen else []) + list(zip(vec[::2], vec[1::2], strict=True))
        linear, quadratic = [], []
        for x, i, j, h in triples:
            ratio = M[f[h][1]^f[i][1]][inv[f[j][1]^f[i][1]]]
            shift = M[dot(v[j], (1,x))^dot(v[i], (1,x))][inv[f[j][1]^f[i][1]]]
            def test(values):
                return values[h] ^ values[i] ^ M[ratio][values[j]^values[i]]
            linear.append(test([dot(row, (1,x)) for row in v]))
            quadratic.append(M[shift][test([row[1] for row in v])])
        return linear, quadratic

    cols = [terms([int(i == j) for j in range(16)])[0] for i in range(16)]
    v, = kernel(zip(*cols), 16)
    lam, = kernel(cols, 16)
    linear, quadratic = terms(v)
    for i in range(24):
        col, _ = terms([int(i == j) for j in range(24)], frozen=False)
        assert dot(col, lam) == 0
    assert not any(linear) and dot(lam, quadratic)
    weighted = dot(lam, [M[x][q] for (x, *_), q in zip(triples, quadratic, strict=True)])
    assert [i for i, w in enumerate(lam) if not w] == [5, 8]
    reduced = [set() for _ in sites]
    for (x, i, j, h), w in zip(triples, lam, strict=True):
        if w:
            reduced[xs.index(x)].update((i, j, h))
    assert sum(map(bool, reduced)) == 11
    assert [sum(i in g for g in reduced) for i in range(12)] == [1,3,3,4,4,3,3,3,3,3,3,3]
    assert (dot(lam, quadratic), weighted, M[weighted][inv[dot(lam, quadratic)]]) == (52, 41, 22)
    print("weighted obstruction", weighted, "effective site", M[weighted][inv[dot(lam, quadratic)]])
    print('sites', xs, 'nullity', 1, 'obstruction', dot(lam, quadratic))


if __name__ == '__main__':
    check([[18, 62, 37], [22, 21, 33], [20, 4, 55]])
    for k, copies, sites_used, loss in [(21734,77,10041108,836759), (1362,436,3562992,296916)]:
        assert k % 4 == 2 and copies*k//2 == loss
        assert sites_used == len(sites)*loss
    for k, m, n, copies, used, loss in [
        (21734,48902,14155776,64,13909952,695488),
        (1362,3065,4980736,364,4958772,247884),
    ]:
        D = k//2
        needs = [m - u*D for u in [1,3,3,4,4,3,3,3,3,3,3,3]]
        assert copies % 2 == 0 and copies//2 >= 4
        assert min(needs) >= 0 and max(needs) <= 4*D
        assert used == copies*(11*D+sum(needs)//2) <= n
        assert loss == copies*D
        print('regular', copies*12, 'labels', m, 'marks', used, 'sites', loss, 'loss')
