"""Exact expected sibling bytes at the first eligible draw for any heap size."""
from fractions import Fraction
import windows as w


def numerator(n, q, widths, bits=40):
    """Sum sibling bytes over every ordered tuple of q input words.

    Widths start at the root. At each parent, the indicator for a missing
    sibling equals the two child emptiness indicators minus twice the
    parent emptiness indicator. A uniform run of adjacent subtrees with
    s leaves has either floor(s*2^bits/n) or ceil(s*2^bits/n) words per
    subtree, with multiplicities determined by the two outer boundaries.
    Only the parent straddling the deep/shallow boundary needs a direct
    calculation. This takes O(log n) integer operations.
    """
    if n < 1 or q < 0 or bits < 0 or len(widths) != (n-1).bit_length():
        raise ValueError("invalid tree shape or draw count")
    words = 1 << bits
    full = 1 << len(widths)
    deep = 2*n - full

    def boundary(slot):
        leaves = slot if slot <= deep else (slot + deep)//2
        return (leaves*words+n-1)//n

    def empty(start, count, span, leaves):
        small = leaves*words//n
        big_count = boundary(start+count*span) - boundary(start) - count*small
        assert 0 <= big_count <= count
        return (count-big_count)*(words-small)**q + big_count*(words-small-1)**q

    answer = 0
    for level, width in enumerate(widths):
        span = full >> level
        half = span//2
        before, residue = divmod(deep, span)
        start = (before+bool(residue))*span
        after = (full-start)//span if half > 1 else 0
        count = 0
        for offset, length, leaves in ((0,before,span), (start,after,half)):
            if length:
                count += empty(offset,2*length,half,leaves//2) - 2*empty(offset,length,span,leaves)
        if residue:
            left = start-span
            a,b,c = (boundary(left+i*half) for i in range(3))
            count += (words-b+a)**q + (words-c+b)**q - 2*(words-c+a)**q
        answer += width*count
    return answer


def expected(n, q, widths, bits=40):
    return Fraction(numerator(n,q,widths,bits), 1 << (bits*q))


def layer(i, n, q):
    widths = [31 - (d < w.model.SHORT[i]) - (d < w.model.SHORTEST[i])
              for d in reversed(range((n-1).bit_length()))]
    return expected(n, q, widths)


if __name__ == "__main__":
    costs = [layer(i,n,q) for i,(n,q) in enumerate(zip(w.model.BASE,w.QUERIES))]
    print("first eligible sibling bytes", [float(c) for c in costs])
    print("mean proof bytes", float(w.FIXED+sum(costs)))
    print("mean trials, p95 trials, p99 trials", w.work((0,0,0))[1:])
