"""First-eligible transport estimates. This does not change the release codec.

Probabilities assume independent uniform tickets and distinct transcript
prefixes. Bit allocations are exact integers. Reported ideal-model tail
probabilities and expected lengths use binary64. No optional search windows.
"""
import argparse
from fractions import Fraction
from math import comb, exp, expm1, fsum, log1p, log2
from pathlib import Path

from slots import NONCES, TABLE
from windows import QUERIES, TICKETS, model

WORDS = 1 << 64
PATHS = 21224
FRONT_GRINDS = ([6] + [2]*15 + [3]*10 + ([2]*24 + [3])*2
                + [1]*20 + [2]*43)
FRONT = [1 << (64-g) for g in FRONT_GRINDS] + [1350901668993603]
FRONT_BITS = [g+5 for g in FRONT_GRINDS] + [20]
# Seed, lambda, four folds, next seed and draw. The final layer has no
# next seed. Prices match stage_open.py's native balanced folding protocol.
PRICES = ((6889, 4, 8286, 9846, 13152, 13267, 128),
          (26, 139, 156, 211, 259, 11), (21, 15, 17, 23, 30))
OPEN = []
for prices, ticket in zip(PRICES, TICKETS, strict=True):
    OPEN.extend((1895 << 53)//v for v in prices)
    OPEN.append(ticket)
OPEN_BITS = [w for _, w in NONCES]
assert len(FRONT) == 140 and sum(FRONT_BITS) == 989 and len(OPEN) == len(NONCES)


def log_tail(t, bits):
    return log1p(-t/WORDS)*(1 << bits)


def union(tickets, widths):
    return fsum(exp(log_tail(t, w)) for t, w in zip(tickets, widths, strict=True))


def entropy(tickets):
    # Entropy of the number of failures before a geometric success.
    return fsum(-log2(p) - (1-p)*log1p(-p)/(p*log1p(1))
                for p in (t/WORDS for t in tickets))


def allocations(tickets, cap):
    """Maximize probability of fitting at every bit count.

    A field of width w overflows with probability f. One extra bit makes
    this f^2, so the probability of fitting increases by a factor 1+f.
    This factor decreases with w, making greedy allocation optimal.
    """
    widths = [1]*len(tickets)
    if not len(widths) <= cap <= 63*len(widths):
        raise ValueError("invalid bit budget")
    while True:
        yield tuple(widths)
        if sum(widths) == cap:
            return
        i = max((i for i,w in enumerate(widths) if w < 63),
                key=lambda i: log_tail(tickets[i], widths[i]))
        widths[i] += 1


def fit_failure(tickets, widths):
    return -expm1(fsum(log1p(-exp(log_tail(t,w)))
                       for t,w in zip(tickets, widths, strict=True)))


def two_modes(tickets, current, raw):
    """One-bit selector plus a compact table, or raw bytes on overflow."""
    best = None
    for widths in allocations(tickets, 8*current-1):
        if (sum(widths)+1) % 8:
            continue
        count = (sum(widths)+1)//8
        fallback = fit_failure(tickets, widths)
        saved = current - (count + fallback*(raw+1-count))
        if best is None or saved > best[0]:
            best = saved, count, fallback, widths
    return best


def bounded_rice(tickets, available):
    """Estimate a different, bounded parser. No changes to the static slots.

    Read up to 32 quotient bits. A terminator after j ones is followed by
    k remainder bits. After 32 ones, read a literal u64 instead. Use a single
    global mode bit to select raw u64s if the stream would not fit in the
    available holes. Track lengths modulo eight for exact byte rounding.
    """
    assert 8*len(tickets)+1 <= available
    bits = 1.0
    residues = [0.,1.] + [0.]*6
    base = 1
    escape = 0.
    for t in tickets:
        def cost(k):
            logf = log_tail(t, k)
            return k + expm1(32*logf)/expm1(logf) + (64-k)*exp(32*logf)
        k = min(range(63), key=cost)
        logf = log_tail(t, k)
        bits += cost(k)
        base += 32+k
        escape = max(escape, exp(32*logf))
        poly = [0.]*8
        for j in range(32):
            poly[(k+1+j)%8] += -expm1(logf)*exp(j*logf)
        poly[0] += exp(32*logf)
        residues = [fsum(x*poly[(i-j)%8] for j,x in enumerate(residues))
                    for i in range(8)]
    rounded = (bits + fsum(p*((-i)%8) for i,p in enumerate(residues)))/8
    # Without escaped literals the stream is at most base bits. Each escape
    # adds at most 64. Use independence and a union bound over subsets.
    needed = 1 + (8*available-base)//64
    assert 0 < needed <= len(tickets)
    log2_raw_bound = log2(comb(len(tickets), needed)) + needed*log2(escape)
    return rounded, log2_raw_bound


class OpeningCodec:
    """Reference two-mode transport, preserving all logical hash inputs.

    This is an analysis tool only. An integrated version would need separate
    verified slot plans for the two branches. No control flow depends on a
    private oracle reply. The mode comes from the proof before any replay.
    """
    def __init__(self):
        _, self.size, _, self.widths = two_modes(OPEN, 48, 168)
        self.rows = [TABLE+256*i for i in range(17)]
        self.compact = [p for p, _ in NONCES]  # 21 words available for spill

    def holes(self, raw):
        if not raw:
            for p in self.compact:
                yield p, 8
        used = 1 if raw else self.size
        yield TABLE+used, 64-used
        for p in self.rows[1:]:
            yield p, 64

    def encode(self, logical):
        if len(logical) < PATHS or any(any(logical[p:p+64]) for p in self.rows):
            raise ValueError("short proof or nonzero suffix")
        table = 0
        bit = 1
        for p, w in zip(self.compact, self.widths, strict=True):
            x = int.from_bytes(logical[p:p+8], "little")
            if x >= 1 << w:
                break
            table |= x << bit
            bit += w
        raw = bit != 8*self.size
        saved = sum(n for _, n in self.holes(raw))
        if len(logical) < PATHS+saved:
            raise ValueError("short path")
        out = bytearray(logical[:-saved])
        if raw:
            out[TABLE] = 1
        else:
            out[TABLE:TABLE+self.size] = table.to_bytes(self.size, "little")
        i = len(out)
        for p, n in self.holes(raw):
            out[p:p+n] = logical[i:i+n]
            i += n
        return bytes(out)

    def decode(self, physical):
        if len(physical) < PATHS:
            raise ValueError("short proof")
        raw = physical[TABLE] & 1
        if raw and physical[TABLE] != 1:
            raise ValueError("nonzero reserved bits")
        out = bytearray(physical)
        for p, n in self.holes(raw):
            out.extend(physical[p:p+n])
        for p in self.rows:
            out[p:p+64] = bytes(64)
        if not raw:
            data = int.from_bytes(physical[TABLE:TABLE+self.size], "little") >> 1
            for p, w in zip(self.compact, self.widths, strict=True):
                out[p:p+8] = (data % (1 << w)).to_bytes(8, "little")
                data >>= w
        return bytes(out)


def duplicate_bytes(n, q, size):
    """Expected bytes for repeated positions with exact 40-bit projection."""
    d = 1 << 40
    a, r = divmod(d, n)
    unique = sum(num*(1-Fraction(d-w, d)**q) for num,w in ((n-r,a),(r,a+1)))
    return size*(q-unique)


def row_audit(logical):
    """Check all columns of the three opened row arrays, before transport."""
    if len(logical) < PATHS:
        raise ValueError("short logical proof")
    for start, q, width, sent in zip((7424,12808,18824), QUERIES,
                                     (256,256,240), (192,256,240), strict=True):
        rows = [logical[start+i*width:start+(i+1)*width] for i in range(q)]
        constant = [i for i,col in enumerate(zip(*rows)) if len(set(col)) == 1]
        if constant != list(range(sent, width)) or any(any(r[sent:]) for r in rows):
            raise ValueError(f"unexpected constant columns at {start}: {constant}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--logical", type=Path, help="offline logical terminal.bin")
    args = parser.parse_args()
    if args.logical:
        logical = args.logical.read_bytes()
        row_audit(logical)
        codec = OpeningCodec()
        physical = codec.encode(logical)
        assert codec.decode(physical) == logical
        print("opening two-mode fixture bytes", len(physical), "raw", physical[TABLE] & 1)
        print("constant columns verified in fixture: 64 zero bytes at L0 only")
    for label, tickets, widths in [("front", FRONT, FRONT_BITS), ("opening", OPEN, OPEN_BITS)]:
        print(label, "bits", sum(widths), "entropy", entropy(tickets),
              "log2 union bound", log2(union(tickets, widths)))
    for exponent in (40, 128, 210):
        for widths in allocations(OPEN, 384):
            if sum(widths)%8 == 0 and union(OPEN, widths) <= 2**-exponent:
                print("opening", exponent, "bits", sum(widths),
                      "save", 48-sum(widths)//8, "log2 bound", log2(union(OPEN,widths)), widths)
                break
    print("last slot alone, 24 bits, log2 bound", log2(union([OPEN[-1]], [24])))
    for label, tickets, current in (("opening", OPEN, 48), ("combined", FRONT+OPEN, 174)):
        gain, count, fail, widths = two_modes(tickets, current, len(tickets)*8)
        print(label, "two-mode expected saving", gain, "compact bytes", count,
              "fallback probability", fail)
    print("bounded Rice combined expected bytes and log2 raw-mode bound",
          bounded_rice(FRONT+OPEN, 126+168+17*64))
    print("expected duplicate row bytes", [float(duplicate_bytes(n,q,w))
          for n,q,w in zip(model.BASE, QUERIES, (192,256,240), strict=True)])


if __name__ == "__main__":
    main()
