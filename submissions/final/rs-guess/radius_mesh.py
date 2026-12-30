"""Directed shortening bounds for the 63,000-mark search."""
import json
from functools import lru_cache
from pathlib import Path

from radius_dual import check, extend, first
from radius_lift import U, choose, refined_chain, stats, tilt_gain


@lru_cache(None)
def mesh():
    base = refined_chain()
    cases = list(extend(base))
    total = 0
    for row in json.loads(Path(__file__).with_suffix('.json').read_text()):
        cap, trials = check(row, base)
        cases.append((*row[:2], cap))
        total += trials
        stats.cache_clear()
        first.cache_clear()
    assert len(cases) == 56 and total == 709
    return tuple(cases)


@lru_cache(None)
def lines(k, g, cases):
    """Use one eligible row per interval, chosen independently of odds."""
    out = []
    eligible = [(h, j, b) for h, j, b in cases if h < g and j < k]
    for end in sorted({h for h, _, _ in eligible} | {g}):
        j, neg_cap = max([(j, -b) for h, j, b in eligible if h < end] + [(0, 0)])
        old = choose(k+end, k)
        short = choose(k+end, k-j) + neg_cap*U
        entry = choose(k, j) + neg_cap*U
        out.append((end, old, j, short, entry))
    return out


def slope(k, g, R, theta, cases, loss):
    """Lower bound by the ordinary and one selected shortening chord."""
    assert 0 < theta < U and loss >= 0
    best = 10*U
    for h, old, j, short, entry in lines(k, g, cases):
        value = old
        if j and theta*(entry-j*R) >= (U-theta)*555*U:
            mixed = ((U-theta)*(old-555*U)+theta*(short-j*R))//U
            value = max(old, mixed + tilt_gain(k, j, theta))
        best = min(best, (value+loss*U)//h)
    return best


if __name__ == "__main__":
    from radius_blend import log
    k, g = 24838, 38162
    cases = mesh()
    for rate in (2, 4, 8, 16):
        for loss in (0, 5000):
            print(rate, loss, *(10000*slope(k, g, -log(1000-rate, rate),
                                           48*U//49, cases[:limit], loss)//U
                               for limit in (45, 48, 56)))
