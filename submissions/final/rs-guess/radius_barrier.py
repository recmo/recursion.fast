"""Exact obstruction to fitting the original star/pair dual. See RadiusBarrier.md."""
CASES = [(15204352, 24838, 78859), (3801088, 1556, 4622),
         (2752512, 101, 256), (15204352, 24838, 52605), (3801088, 1556, 2354)]


def verify(n, k, m):
    w = n*k // m
    assert k < w < n and k*m <= (k-1)*w
    assert (1 << 64) >= (k-1) << 40
    D = 65 - (k-1).bit_length()
    assert (k-1) << D >= 1 << 64
    # For t*k/w >= 32, L >= 6 and A <= t*k/w, B <= 1.
    assert 64*(17*k*(1 << 20) + 16*w) <= 16*w*(1 << 20)
    assert 32*6*w > D*(n-w+k)
    scale = 1 << 100
    low = high = scale
    h = 0
    peak = 0
    for t in range(1, (32*w+k-1)//k):
        prev_low, old_high = low, high
        low = low*(w-k)//w
        high = (high*(w-k)+w-1)//w
        if t < 3:
            continue
        # h/4 <= -log2(p + 2/t + 2^-20)
        numerator = ((t*k + 2*w) << 20) + t*w
        denominator = t*w << 20
        while numerator**4 << (h+1) <= denominator**4:
            h += 1
        assert numerator**4 << h <= denominator**4
        # Upper bounds on A, B and lower bound on A+B in units of 1/(w*scale).
        a = (t*k-w)*scale + w*high
        b = w*scale - w*low - t*k*prev_low
        ab = t*k*(scale-old_high)
        lhs = w*(4*D*a - h*ab) + (n-w)*(4*D-2*h)*b
        rhs = 4*D*(t-1)*k*w*scale
        assert lhs < rhs, (n,k,m,t)
        peak = max(peak, (1000000*lhs+rhs-1)//rhs)
    return peak


if __name__ == '__main__':
    for case in CASES:
        print(case, verify(*case), 'ppm on finite range')
