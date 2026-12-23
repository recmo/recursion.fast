"""Model deterministic early stopping for the half-stack opening schedule."""
from math import log1p
from random import Random
from statistics import median, mean

from size import TARGET, WIDTH, estimate

# Domains, counts, thresholds, windows, short and shortest label depths.
PLAN = [
    (2**22, 18, 1134996289374, 256_000_000, 6, 3),
    (2**21, 13, 17405812801712, 80_000_000, 3, 0),
    (2**21, 9, 204501735875, 96_000_000, 2, 0),
]
FIXED = 11416 - 1024 + sum(layer[1]*w for layer, w in zip(PLAN, WIDTH))


def max_path(n, draws, _, window, short, shortest):
    """The most dispersed leaves maximize the number of opened subtrees."""
    height = (n-1).bit_length()
    assert n == 2**height
    widths = [31]*(height-short) + [30]*(short-shortest) + [29]*shortest
    # At depth k, the siblings count is twice the occupied parents minus
    # the occupied children. Internal occupancy has positive net weight.
    return sum((2*min(draws, 2**k) - min(draws, 2**(k+1))) * w
               for k, w in enumerate(widths))


def simulate(rng, limits):
    # A window with no hit must continue until the first eligible nonce.
    # A missed size target keeps the smallest opening found in the window.
    size, work = FIXED, 0
    for (n, draws, threshold, window, short, shortest), limit in zip(PLAN, limits):
        if limit is None:
            limit = TARGET - 1 - size - max_path(*PLAN[-1])
        log_fail = log1p(-threshold / 2**64)
        tried, best = 0, None
        while True:
            tried += 1 + int(log1p(-rng.random()) / log_fail)
            if tried > window and best is not None:
                work += window
                break
            # A zero search budget samples just one uniform opening.
            path, = estimate.sample(rng, n, draws, threshold, 0, short, shortest)
            best = path if best is None else min(best, path)
            if best <= limit or tried >= window:
                work += tried
                break
        size += best
    return size, work


if __name__ == '__main__':
    estimate.RUNS = 1
    for limits in [(0, 0, 0), (9200, 6300, 20471), (9300, None, 20471), (9400, None, 20471), (9500, None, 20471)]:
        rng = Random(674)
        results = [simulate(rng, limits) for _ in range(5000)]
        sizes = sorted(size for size, _ in results)
        attempts = sorted(work for _, work in results)
        print(limits, 'median/p95 bytes', median(sizes), sizes[4750],
              'below target', sum(size < TARGET for size in sizes),
              'mean/p95 attempts', round(mean(attempts)), attempts[4750], flush=True)
