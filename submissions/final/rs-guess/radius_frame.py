"""Finite checks for RadiusFrame.md. Run with assertions enabled."""
from itertools import product
from math import comb

from radius_quadratic import M, inv, kernel, dot
from radius_blend import log, U


def chart():
    # Projective chart on the affine plane over the four-element subfield.
    sub = [i for i in range(64) if M[i][M[i][M[i][i]]] == i]
    assert len(sub) == 4
    points = list(product(sub,sub))
    chart_rows = [[24,60,60],[50,19,29],[19,49,1]]
    assert not list(kernel(chart_rows,3))
    f = []
    for a,b in points:
        u,v,w = (dot(row,(a,b,1)) for row in chart_rows)
        assert w
        f.append((M[u][inv[w]],M[v][inv[w]]))
    assert len(set(b for a,b in f)) == 16
    rows, xs, linear = [], [], []
    for slope,offset in points:
        i,j,*others = [idx for idx,(a,b) in enumerate(points)
                       if b == (M[slope][a]^offset)]
        assert len(others) == 2
        div = inv[f[i][1]^f[j][1]]
        x = M[f[i][0]^f[j][0]][div]
        xs.append(x)
        for h in others:
            row = [0]*16
            row[h] = 1
            row[j] = M[f[h][1]^f[i][1]][div]
            row[i] = 1^row[j]
            rows.append(row)
            assert all(dot(row,col)==0 for col in zip(*f))
            linear.append([M[y][z] for y in row for z in (1,x)])
    assert len(set(xs)) == 16
    base = [[1]*16] + list(map(list,zip(*f)))
    assert not list(kernel(zip(*base),3))
    small = list(kernel(rows[:16],16))
    assert len(small) == 4
    extra = next(v for v in small if any(dot(row,v) for row in rows[16:]))
    assert all(dot(row,extra) for row in rows[16:24])
    assert len(list(kernel(linear,32))) == 8
    # Six affine variations and two changes of denominator.
    projective = [[M[c][z] for c,pair in zip(col,f) for z in pair]
                  for col in base[1:]]
    affine = [[M[c][int(i==j)] for c in col for j in range(2)]
              for i in range(2) for col in base]
    basis = affine + projective
    assert not list(kernel(zip(*basis),8))
    assert all(dot(row,v)==0 for row in linear for v in basis)


def check(n,k,m,t,s,threshold):
    copies,free = divmod(t,16)
    d = k-1
    r = m-2*d-1
    assert 0<r<=d and 4*r>=k+2
    sites = copies*4*m
    assert sites>=s and sites+free*m<=n
    K = (t-1)*k
    T = 2*sites
    H = copies*(3*k+2)+(free-1)*k
    rank = K-H
    assert T>K and rank == copies*(13*k-2)
    flat = 3*copies+free-1
    assert k==1362 or flat<threshold
    block_bits = bound(n,k,16,4*m,3)
    bits = bound(n,k,t,s,threshold)
    print(k,"blocks",copies,"free",free,"occupied",sites,"T",T,
          "H",H,"stresses",T-rank,"affine rank at most",flat,
          "excluded below",threshold,"bits",bits,"block",block_bits)


def bound(n,k,t,s,threshold):
    d = k-1
    # Union over a basis of labels, s sites, and one pair per site.
    r = threshold-1
    dim = r*(k+t-1-r)
    assert 0<dim<s and r<min(t,k)
    bits = ((s-dim)*log(2**64,d) + s*log(1,comb(t,2)))//U
    bits -= t+min(n, s*(-log(s,3*n))//U+1)+s+dim
    assert bits>=280
    return bits


if __name__ == '__main__':
    chart()
    check(14155776,21734,48902,934,11300000,285)
    check(4980736,1362,3065,5242,4000000,323)
