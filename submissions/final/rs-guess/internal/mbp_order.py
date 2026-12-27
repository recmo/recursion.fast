"""Global ordering for a single transcript core with independent live entries.

An axis is one alpha, the 97-way polynomial selector or the lambda power.
The coefficient core can appear anywhere. A partial address on the side
away from the core occupies one state iff it has a live completion. For
independent coefficients the corresponding slices have disjoint support
in the coefficient axis, so all occupied states are necessary. Actual
transcript correlations can lower the ranks.
"""
from functools import cache
from pathlib import Path

from projection_ranks import routing


BAND = 1 << 12
POWER = 1 << 13
ALL = 2 * POWER - 1


def solve(tiles):
    # Rows and conjugates are Cartesian factors. Tabulate the remaining
    # 32 projection sizes directly from the Lean routing blocks.
    counts = {}
    for mask in range(16):
        for band in [0, BAND]:
            counts[mask | band] = len({(l & mask, b if band else 0) for l, b in tiles})

    def width(mask):
        return counts[mask & (15 | BAND)] * (1 << (mask & 4080).bit_count()) * (
            4 if mask & POWER else 1)

    @cache
    def path(mask):
        if not mask:
            return 0, ()
        cost, order = min((cost, order + (i,))
                          for i in range(14) if mask & (1 << i)
                          for cost, order in [path(mask ^ (1 << i))])
        return cost + width(mask), order

    # Width is monotone from either end. Every possible split is covered
    # up to reflection by placing the band on the left.
    def score(m):
        n = ALL ^ m
        return (max(width(m), width(n)), path(m)[0] + path(n)[0],
                width(m) * width(n), path(m)[1], path(n)[1])

    best = min(score(m) for m in range(ALL + 1) if m & BAND)
    print("peak, sum of widths, entries, orders from outside in", best)
    for order in best[3:]:
        mask = 0
        widths = []
        for axis in order:
            mask |= 1 << axis
            widths.append(width(mask))
        print("widths", widths)
    return best


if __name__ == "__main__":
    source = Path(__file__).resolve().parents[2] / "lean" / "ColumnTiles.lean"
    destinations = [p >> 11 for p in routing(source)]
    tiles = [(d % 2 + d // 64 % 4 * 2 + d // 1024 * 8,
              d // 2 % 32 + d // 256 % 4 * 32) for d in destinations]
    result = solve(tiles)
    assert result == (1352, 2913, 1384448, (1, 2, 3, 0, 12), (*range(4, 12), 13))
