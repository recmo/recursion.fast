"""Exact sibling-byte counts for ordered draws in the sparse Merkle trees.

Every key is a byte length. Divide its count by 2**(bits*q) to obtain the
probability before ticket filtering or selection across nonce windows.
"""

from decimal import Decimal, localcontext, Inexact, Rounded
from functools import lru_cache
from math import comb, gcd
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "terminal"))
import schedule


def leaf_weight(p, n, bits=40):
    """Number of words u with floor(u*n/2**bits) = p."""
    d = 1 << bits
    return ((p + 1)*d + n - 1)//n - (p*d + n - 1)//n


def _convolve(dest, lhs, rhs, factor):
    """Add factor*lhs*rhs as ordinary polynomials indexed by byte count."""
    if len(lhs)*len(rhs) < 40000:
        for x, a in lhs.items():
            scale = factor*a
            for y, b in rhs.items():
                dest[x+y] = dest.get(x+y, 0) + scale*b
        return

    # Kronecker substitution. A digit block strictly exceeds the *sum* of
    # all product coefficients, so multiplication cannot carry into adjacent
    # blocks. Decimal uses fast multiplication even for very large operands.
    digits = len(str(sum(lhs.values())*sum(rhs.values())))

    def pack(poly):
        return Decimal(''.join(str(poly.get(i, 0)).zfill(digits)
                               for i in range(max(poly), min(poly)-1, -1)))

    with localcontext() as ctx:
        ctx.prec = (max(lhs)-min(lhs)+max(rhs)-min(rhs)+1)*digits
        ctx.Emax = max(ctx.Emax, ctx.prec)
        ctx.traps[Inexact] = ctx.traps[Rounded] = True
        raw = str(pack(lhs)*pack(rhs))
    first = min(lhs)+min(rhs)
    for i, end in enumerate(range(len(raw), 0, -digits)):
        coeff = int(raw[max(0, end-digits):end])
        if coeff:
            dest[first+i] = dest.get(first+i, 0) + factor*coeff


def _merge(left, right, q, width):
    """Combine the two subtree histograms for each possible number of draws."""
    out = [{0: 1}] + [{} for _ in range(q)]
    same = left is right
    for j in range(1, q+1):
        dest = out[j]
        # Exactly one child visited. Transmit the other child's digest.
        for x, a in left[j].items():
            dest[x+width] = a
        for y, b in right[j].items():
            dest[y+width] = dest.get(y+width, 0) + b
        # Both visited. Pick the slots assigned to the left child. Repeated
        # draws still have distinct slots, even if they reach the same leaf.
        for k in range(1, (j//2 if same else j-1)+1):
            factor = comb(j, k)
            if same and 2*k != j:
                factor *= 2
            _convolve(dest, left[k], right[j-k], factor)
    return out


def counts(n, q, widths, *, bits=40):
    """Count all ordered q-tuples of independent uniform words of length bits.

    Widths are indexed from the root, one per parent depth. The heap has
    n leaves in left-to-right order, with the short leaves on the right.
    """
    if n < 1 or q < 0 or bits < 0:
        raise ValueError("require n >= 1, q >= 0 and bits >= 0")
    height = (n-1).bit_length()
    if len(widths) != height or any(w < 0 for w in widths):
        raise ValueError("one nonnegative sibling width per parent depth required")
    if q == 0:
        return {0: 1}
    full = 1 << height
    # The release trees have periods 1, 1 and 9. For uniform leaves the
    # arithmetic can use unit weights and restore the per-word factor once.
    period = n // gcd(n, 1 << bits)

    @lru_cache(maxsize=None)
    def visit(span, deep, phase):
        # Span counts slots at full depth. Two slots outside the deep prefix
        # represent one shallow leaf. Phase is the first actual leaf index
        # modulo the period of the sequence of multiply-shift preimage counts.
        if span == 1 or (span == 2 and deep == 0):
            w = 1 if period == 1 else leaf_weight(phase, n, bits)
            return [{0: 1}] + [{0: w**j} if w else {} for j in range(1, q+1)]
        half = span//2
        a = min(half, deep)
        left = visit(half, a, phase)
        right = visit(half, deep-a, (phase + (half+a)//2) % period)
        return _merge(left, right, q, widths[height-(span.bit_length()-1)])

    try:
        hist = visit(full, 2*n-full, 0)[q]
        if period == 1:
            factor = ((1 << bits)//n)**q
            hist = {x: a*factor for x, a in hist.items()}
        if sum(hist.values()) != 1 << (bits*q):
            raise ArithmeticError("lost probability mass in Merkle recursion")
        return dict(sorted(hist.items()))
    finally:
        visit.cache_clear()


def path_counts(i, n, q, *, bits=40):
    """Drop-in integer histogram for schedule.path_draws, with no sampling."""
    if not 0 <= i < len(schedule.SHORT):
        raise ValueError("invalid schedule layer")
    short, shortest = schedule.SHORT[i], schedule.SHORTEST[i]
    height = (n-1).bit_length()
    widths = [31 - (d < short) - (d < shortest) for d in reversed(range(height))]
    return counts(n, q, widths, bits=bits)


def sparse_counts():
    """Raw sibling-byte histograms of the 17/12/10 sparse schedule."""
    return tuple(path_counts(i, n, q) for i, (n, q) in enumerate(zip(schedule.BASE, (17, 12, 10))))


if __name__ == "__main__":
    for i, hist in enumerate(sparse_counts()):
        mean = sum(x*w for x, w in hist.items()) / sum(hist.values())
        print(f"layer {i}: {len(hist)} lengths, range {min(hist)}..{max(hist)}, mean {mean:.6f} bytes")
