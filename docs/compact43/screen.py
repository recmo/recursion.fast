"""Compact43 Fast opening arithmetic. No claim about list decodability."""
from math import expm1, log1p

# height, row bytes, folds, agreement floor, threshold, glue, draws, log K
levels = [(23, 208, 6, 252000, 160000000000000, 66, 22, 16),
          (22, 256, 4, 23500, 300000000000000, 48, 15, 12),
          (22, 256, 4, 2080, 54000000000000, 0, 10, 8)]


def payload(h, width, q):
    # Expected occupied nodes at depth d, root at zero, sampling with replacement.
    occupied = [1.] + [-2**d * expm1(q * log1p(-2.**-d)) for d in range(1, h+1)]
    siblings = sum(2*a-b for a, b in zip(occupied, occupied[1:]))
    return width * occupied[-1], 32 * siblings


def threshold(h, f, a, g, q):
    n = 2**h
    # CombinedCert.lean, OpeningDraw.frozen_budget.
    return (2022 * 2**64 * n**q) // (2048 * ((a+f+14)**q * 2**128 + g*n**q))


def max_floor(h, f, t, g, q):
    lo, hi = 0, 2**h
    while lo+1 < hi:
        mid = (lo+hi)//2
        if threshold(h, f, mid, g, q) >= t:
            lo = mid
        else:
            hi = mid
    return lo


if __name__ == '__main__':
    for i, (h, w, f, a, t, g, q, k) in enumerate(levels):
        assert threshold(h, f, a, g, q) >= t
        print('layer', i, 'mean row and sibling bytes', payload(h, w, q))
        print('height draws max_floor floor/K min_mean_trials_at_old_floor')
        for height in (h, h-1):
            for count in range(q+1, q-5, -1):
                floor = max_floor(height, f, t, g, count)
                cap = threshold(height, f, a, g, count)
                print(height, count, floor, round(floor/2**k, 3),
                      round(2**64/cap) if cap else 'infeasible')
    for heights, counts in [((23,22,22),(22,15,10)), ((23,22,22),(21,14,9)),
                            ((23,22,21),(21,14,10)), ((23,21,22),(21,14,10)),
                            ((23,21,21),(21,14,10)), ((23,21,21),(20,13,9)),
                            ((22,22,22),(22,14,10)), ((23,22,21),(21,14,11)), ((23,22,21),(22,15,11))]:
        size = 12082
        floors = []
        for h, q, (_, w, f, a, t, g, _, k) in zip(heights, counts, levels):
            size += sum(payload(h, w, q))
            floors.append(max_floor(h, f, t, g, q))
        print(heights, counts, round(size), floors)
    print('Compromise: max integer threshold, chosen threshold, expected trials')
    for (_, _, f, _, _, g, _, _), h, q, a, t in zip(
            levels, (23, 22, 21), (21, 14, 11), (230000, 19000, 2080),
            (33*10**12, 34*10**12, 53*10**12)):
        cap = threshold(h, f, a, g, q)
        assert t <= cap
        print(cap, t, round(2**64/t))
