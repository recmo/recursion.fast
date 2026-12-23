"""Screen the existing three opening layers using the staged numerical bands.

This is a size forecast. Each candidate still needs the entire Lean certificate.
The 3200-row layout preserves the 12-bit sponge index and existing stack size.
"""
from pathlib import Path
from random import Random
from statistics import median
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import estimate

S = 2**48
TARGET = 40 * 1024
WIDTH = [256, 256, 240]


def ceildiv(x, y):
    return -(-x // y)


def grid(source, i, half):
    n0, degree, minimum, retained, loss = map(int, re.search(
        rf'def layer{i} : Layer := ⟨(.*?)⟩', source)[1].split(','))
    # Recover the two rounded logarithms in each numerical trial.
    logs = {}
    for key, row in re.findall(rf'def (test{i}_\d+) : RawTrial := (.*)', source):
        values = []
        for args in re.findall(r'⟨(\d+),(\d+),(\d+)⟩', row):
            y, p, q = map(int, args)
            value = p - q
            for _ in range(48):
                y = y * y >> 100
                bit = y >= 2**101
                value = value * 2 + bit
                y >>= bit
            values.append(value)
        logs[key] = values
    bands = []
    for params, tests in re.findall(rf'def band{i}_\d+ : RawBand := ⟨(.*?),\[(.*?)\],\[', source):
        d, h, b, _, _ = map(int, params.split(','))
        entries = []
        for raw in re.findall('⟨(.*?)⟩', tests):
            key, *args = raw.split(',')
            fee, t, w, a, beta, v, cost = map(int, args)
            aa, bb, vv, lx, lu = logs[key]
            assert (aa, bb, vv) == (a, beta, v)
            assert cost == -lu*n0 - lx*(t-1)*(degree+1) + fee
            entries.append((t, w, max(a, v, 3*a+beta-v), lx, lu))
        assert entries
        bands.append((d, h, b, entries))
    assert len(bands) == [32, 29, 29][i]

    if half:
        degree = [16389, 1027, 67][i]
        p = [7, 4, 3][i]
        loss = max(loss, ceildiv(1000*(p**p*(degree+1)+(p+1)**(p+1)), (p+1)**(p+1)*(degree+1)))

    def passes(n, m):
        for d, h, b, entries in bands:
            total = n*d + h*(degree+1)*S
            for t, w, k, lx, lu in entries:
                fee = ceildiv(k*(t*loss*(degree+1)*retained + m*(t*(t-1)//2)*1000), 1000*retained)
                total += w*(-lu*n - lx*(t-1)*(degree+1) + fee + 261*S)
            if total*retained + b*S*(degree*retained+m-degree) > m*S*S*retained:
                return False
        return True

    def agreement(n):
        low, high = degree, n
        while low + 1 < high:
            m = (low + high) // 2
            if passes(n, m):
                high = m
            else:
                low = m
        # The retained-list bound is also necessary at the chosen bits.
        k = degree + 1
        p = [7, 4, 3][i]
        bits = [65, 66, 70][i]
        while retained * ceildiv(n*k, high)**(p+1) > (2**bits+1)*k**(p+1):
            high += 1
        return high

    if not half:
        assert passes(n0, minimum) and agreement(n0) <= minimum
    return agreement


def search(source, i, half=False, multiplier=1):
    agreement = grid(source, i, half)
    _, _, _, budget, short, shortest = estimate.LAYERS[i]
    budget *= multiplier
    delta = 7*(2**short-1) + 31*(2**shortest-1)
    best = None
    for units in range([16, 8, 6][i], [65, 41, 33][i]):
        n = units * 2**18
        m = agreement(n)
        bad = (m + delta + 20) * ceildiv(2**40, n)
        for draws in range(7, 24):
            threshold = 2**(64 + 40*draws) // (2**130 * bad**draws)
            # At least one admissible nonce on average in the fixed window.
            if threshold * budget < 2**64:
                continue
            if threshold >= 2**64 or threshold * budget > 100 * 2**64:
                break
            height = (n-1).bit_length()
            for depth in range(height-short+1, height+1):
                width = 29 if height-depth < shortest else 30
                passing = 33*2**51*threshold+4440
                load = ceildiv(33*12*2**56*threshold, 32*2**depth)
                load += ceildiv(33*12*4*passing, 32*2**depth) + 8880
                if 2**139*load > 1893*2**(8*width):
                    break
            else:
                layer = (n, draws, threshold, budget, short, shortest)
                paths = estimate.sample(Random(939+i), *layer)
                score = median(paths) + draws*WIDTH[i]
                if best is None or score < best[0]:
                    best = score, layer, m
    return best


def forecast(layers, half=False):
    rng = Random(939)
    fixed = 11416 - (1024 if half else 0) + sum(layer[1]*w for layer, w in zip(layers, WIDTH))
    paths = [estimate.sample(rng, *layer) for layer in layers]
    sizes = sorted(fixed + sum(p) for p in zip(*paths))
    print('fixed, median, p95, below 40 KiB, p95 bytes still needed',
          fixed, median(sizes), sizes[4750], sum(n < TARGET for n in sizes), max(0, sizes[4750]-TARGET+1))


if __name__ == '__main__':
    source = Path(sys.argv[1]).read_text()
    estimate.RUNS = 200
    best = [search(source, i) for i in range(3)]
    print(best, flush=True)
    estimate.RUNS = 5000
    forecast(estimate.LAYERS)
    forecast([x[1] for x in best])

    # Counterfactual only. Halving the packed stack would also halve the
    # low part of the terminal polynomial from 128 to 64 extension elements.
    estimate.RUNS = 200
    small = [search(source, i, True) for i in range(3)]
    print('hypothetical half stack', small, flush=True)
    estimate.RUNS = 5000
    forecast([x[1] for x in small], True)

    # Sensitivity to local and service hashing cost. Keep the same
    # per-query constraints. These larger windows have not been timed.
    for factor in [4, 16, 64]:
        estimate.RUNS = 200
        plan = [search(source, i, True, factor) for i in range(3)]
        print('hypothetical half stack, nonce factor', factor, plan, flush=True)
        if all(plan):
            estimate.RUNS = 5000
            forecast([x[1] for x in plan], True)
