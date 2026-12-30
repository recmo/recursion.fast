"""Directed check for RadiusJetGlobal.md, using only the prefix part of RadiusBlend."""
import json
from pathlib import Path
import radius_blend as b


def check(row, expected):
    layer, h, m, exponent, price, N, bands = row
    n, k0, cap, target = [
        (14155776, 21734, 77, 48902),
        (4980736, 1362, 77, 3065),
        (2490368, 101, 76, 228),
    ][layer]
    assert (layer, h, m) == expected
    k = b.up(k0, h)
    assert k < m <= target and 1 < N
    u = int(2*exponent)
    assert u == 2*exponent and u in (7, 8, 10, 12)
    loss = {7:1233, 8:1055, 10:820, 12:670}[u]
    assert 4*(u-2)**(u-2)*10000**2 <= loss**2*u**u
    bits = next(j for j in range(cap+1) if N**2*n**u <= (1 << (2*j))*m**u)
    assert (51*2**64)**5 >= (100*k)**5 * 2**price and price > 0
    assert all(term[1]=='p' for band in bands for term in band[-1])
    # Prefix functions in radius_blend use these five global parameters.
    b.n, b.k, b.m, b.price, b.X = n, k, m, price, price*b.U//5
    count = b.check_region(bands, b.D, N, loss)
    num = (target-m+1)*((1 << (cap-bits))-1)
    den = target << (cap-bits)
    print('layer',layer,'h',h,'bits',bits,'trials',count,
          'deletion per mille >=',num*1000//den,flush=True)
    return count


if __name__ == '__main__':
    data = json.loads(Path(__file__).with_suffix('.json').read_text())
    cases = [(0,4,32000), (0,8,16800), (1,4,2350), (1,8,1350),
             (2,4,225), (2,8,132)]
    total = sum(check(row,case) for row,case in zip(data,cases,strict=True))
    assert total < 2**12
    print(total,'trials')
