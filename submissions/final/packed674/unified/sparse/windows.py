"""Sparse 17/12/10 path-size and nonce-work forecasts. Standard library only."""
import argparse
from bisect import bisect_left
from collections import Counter
from itertools import accumulate
from math import exp, expm1, log1p, prod, sqrt
from pathlib import Path
from random import Random
from statistics import stdev
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "terminal"))
import schedule as model
from slots import NONCES, TABLE

QUERIES = (17, 12, 10)
TICKETS = (20_807_050_464, 54_181_661_054, 21_333_302_637_708)
DRAW_SLOTS = (7, 14, 20)
BATCH = 1 << 18
LOGICAL = model.FRONT + model.FEES + sum(q*w for q, w in zip(QUERIES, model.WIDTH))
SAVED = QUERIES[0]*64 + 8*len(NONCES) - sum(w for _, w in NONCES)//8
FIXED = LOGICAL - SAVED
WINDOWS = (
    (0, 0, 0), (0, 0, 96), (0, 0, 500),
    (900, 400, 96), (400, 900, 96), (600, 500, 296), (400, 500, 496),
    (900, 400, 384), (900, 400, 1200), (1200, 600, 384),
    (1800, 800, 192), (900, 900, 900), (3600, 1600, 384),
)


def verify_fixture(directory):
    """Recover positions from the actual query headers and check in-place transport."""
    logical = (directory / "terminal.bin").read_bytes()
    physical = (directory / "inplace.bin").read_bytes()
    trace = (directory / "terminal.trace").read_bytes()
    pos = [[], [], []]
    start = entries = 0
    while start < len(trace):
        n = int.from_bytes(trace[start:start+8], "little")
        query = trace[start+8:start+8+n]
        start += 8 + n + 32
        entries += 1
        if n != 261 or query[-5] not in (0xE2, 0xE3):
            continue
        i, node = divmod(int.from_bytes(query[-4:], "little"), 1 << 29)
        size = model.BASE[i]
        full = 1 << (size-1).bit_length()
        assert size <= node < 2*size
        pos[i].append(node-full if node >= full else node+size-full)
    assert start == len(trace) and tuple(map(len, pos)) == QUERIES
    paths = []
    for i, draws in enumerate(pos):
        fast, heap = model.path_functions(i, model.BASE[i])
        paths.append(fast(draws))
        assert paths[-1] == heap(draws)
    assert LOGICAL + sum(paths) == len(logical)
    assert FIXED + sum(paths) == len(physical)
    rebuilt = bytearray(physical)
    for off, _ in NONCES:
        rebuilt.extend(physical[off:off+8])
    for i in range(QUERIES[0]):
        off = TABLE + 256*i
        rebuilt.extend(physical[off+(48 if i == 0 else 0):off+64])
        rebuilt[off:off+64] = bytes(64)
    packed = int.from_bytes(physical[TABLE:TABLE+48], "little")
    for off, width in NONCES:
        rebuilt[off:off+8] = (packed % (1 << width)).to_bytes(8, "little")
        packed >>= width
    assert packed == 0 and rebuilt == logical
    print(f"fixture queries={entries} paths={paths} logical={len(logical)} wire={len(physical)}")


def work(windows):
    """Include the whole terminal fallback batch, even when its first ticket qualifies."""
    logs = [log1p(-t/model.DEN) for t in TICKETS]
    empty = [exp(w*l) for w, l in zip(windows, logs)]
    miss = [exp(BATCH*l) for l in logs]
    base = sum(windows)
    mean = base + BATCH*sum(e/(1-r) for e, r in zip(empty, miss))
    # Extra batches are zero with probability 1-e, otherwise geometric on 1,2,...
    # Partial fractions of the product PGF give P(extra > k) = sum_i c_i*r_i**k.
    coeff = [e*prod(1-empty[j]+empty[j]*(1-s)/(r-s)
                    for j, s in enumerate(miss) if i != j)
             for i, (e, r) in enumerate(zip(empty, miss))]
    fallback = 1-prod(1-e for e in empty)
    assert abs(sum(coeff)-fallback) < 1e-10

    def tail(k):
        return sum(c*r**k for c, r in zip(coeff, miss))

    def percentile(t):
        lo, hi = -1, 1
        while tail(hi) > 1-t:
            hi *= 2
        while hi-lo > 1:
            mid = (lo+hi)//2
            if tail(mid) > 1-t:
                lo = mid
            else:
                hi = mid
        return base+BATCH*hi

    return fallback, mean, percentile(.95), percentile(.99)


def prefix_work(prob, window):
    """Trials sent until a hit, with exact partial final batch and fixed upper limit."""
    if not prob:
        return window
    whole, last = divmod(window, BATCH)
    log_miss = BATCH*log1p(-prob)
    return BATCH*expm1(whole*log_miss)/expm1(log_miss) + last*exp(whole*log_miss)


def size(paths, windows, quantiles=False):
    """Convolve the first two layers, using the last layer's CDF for strict cutoffs."""
    best = [model.best(hist, t, w)[0] for hist, t, w in zip(paths, TICKETS, windows)]
    pair = Counter()
    for x, px in best[0].items():
        for y, py in best[1].items():
            pair[FIXED+x+y] += px*py
    z, pz = zip(*sorted(best[2].items()))
    cdf = [0., *accumulate(pz)]

    def below(limit):
        return sum(p*cdf[bisect_left(z, limit-x)] for x, p in pair.items())

    def percentile(t):
        lo, hi = min(pair)+min(z), max(pair)+max(z)
        while lo < hi:
            mid = (lo+hi)//2
            if below(mid+1) >= t:
                hi = mid
            else:
                lo = mid+1
        return lo

    hit = below(model.TARGET)
    if not quantiles:
        return hit
    # For a fixed two-layer prefix, the final path fits iff one of the window's
    # eligible tickets is short enough, or the window is empty and its fallback fits.
    # Stopping after the first successful batch therefore preserves the hit event.
    last = sorted(paths[2])
    freq = [0, *accumulate(paths[2][b] for b in last)]
    ticket = TICKETS[2]/model.DEN
    budget = windows[2]
    empty = exp(budget*log1p(-ticket))
    early = via_prefix = 0.
    for prefix, mass in pair.items():
        f = freq[bisect_left(last, model.TARGET-prefix)]/freq[-1]
        early += mass*prefix_work(ticket*f, budget)
        via_prefix += mass*(-expm1(budget*log1p(-ticket*f)) + empty*f)
    assert abs(hit-via_prefix) < 1e-10
    return hit, (percentile(.50), percentile(.95), percentile(.99)), budget-early


def sample(i, count, seed):
    if seed == 0:
        return model.path_draws(i, model.BASE[i], QUERIES[i], count)
    rng = Random(674+i+seed*1009)
    n = model.BASE[i]
    cost, heap = model.path_functions(i, n)
    hist = Counter()
    for j in range(count):
        draws = [rng.getrandbits(40)*n >> 40 for _ in range(QUERIES[i])]
        length = cost(draws)
        if j < 8:
            assert length == heap(draws)
        hist[length] += 1
    return hist


def self_check():
    for probability in (0., 1e-14, 1e-9, 1e-6):
        for count in (0, 3, BATCH, BATCH+9, 10*BATCH):
            expected = sum(min(BATCH, count-i)*exp(i*log1p(-probability))
                           for i in range(0, count, BATCH))
            assert abs(prefix_work(probability, count)-expected) < 1e-7
    for delta in (-1, 0, 1):
        wire = model.TARGET+delta
        hist = [Counter([9147]), Counter([6567]), Counter([wire-FIXED-9147-6567])]
        hit, q, _ = size(hist, (900_000_000, 400_000_000, 96_000_000), True)
        assert hit == float(delta < 0) and q == (wire,)*3


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fixture", type=Path)
    parser.add_argument("--count", type=int, default=25000, help="paths per layer per batch")
    parser.add_argument("--batches", type=int, default=8)
    args = parser.parse_args()
    assert LOGICAL == 21224 and SAVED == 1208 and FIXED == 20016
    assert args.batches >= 2 and args.count >= 100
    self_check()
    if args.fixture:
        verify_fixture(args.fixture)
    print(f"{args.batches} batches x {args.count} paths/layer, fixed={FIXED}")
    groups = [[sample(i, args.count, k) for i in range(3)] for k in range(args.batches)]
    paths = [sum(layer, Counter()) for layer in zip(*groups)]
    print("windows_M hit_pct MC_SE_pp bytes50 bytes95 bytes99 fallback_pct mean_M p95_M p99_M early_mean_M")
    for plan in WINDOWS:
        windows = tuple(w*10**6 for w in plan)
        assert all(w+BATCH < (1 << NONCES[i][1]) for w, i in zip(windows, DRAW_SLOTS))
        hit, q, saved = size(paths, windows, True)
        err = stdev(size(group, windows) for group in groups)/sqrt(len(groups))
        fallback, *trials = work(windows)
        print("/".join(map(str, plan)), f"{100*hit:.3f} {100*err:.3f}", *q,
              f"{100*fallback:.3f}", *(round(t/1e6, 1) for t in trials),
              round((trials[0]-saved)/1e6, 1))


if __name__ == "__main__":
    main()
