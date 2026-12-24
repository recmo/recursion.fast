"""Estimate packed proof sizes under uniform draws and Poisson nonce hits.

The search tests a fixed number of candidates, continuing until the first hit
if the window is empty. This models path costs only, not soundness or time.
"""
from random import Random
from statistics import median

RUNS = 5000
LAYERS = [
    # domain, draws, acceptance threshold, nonce budget, 30- and 29-byte depths
    (2**23, 18, 1241277175149, 16_000_000, 6, 3),
    (2**22, 13, 19231137994910, 5_000_000, 3, 0),
    (2359296, 10, 21333302637708, 6_000_000, 2, 0),
]


def sample(rng, n, draws, threshold, budget, short, shortest):
    height = (n - 1).bit_length()
    deep = 2 * n - 2**height
    widths = [31] * (height - short) + [30] * (short - shortest) + [29] * shortest
    prefix = [0]
    for width in widths:
        prefix.append(prefix[-1] + width)

    def path_size():
        total = 0
        # Put shallow leaves at their leftmost descendant on the deepest level.
        for j, index in enumerate(sorted(set(rng.randrange(n) for _ in range(draws)))):
            position = index if index < deep else 2 * index - deep
            total += prefix[height - (index >= deep)]
            if j:
                common = height - (previous ^ position).bit_length()
                total -= prefix[common] + 2 * widths[common]
            previous = position
        return total

    def best():
        mean = threshold * budget / 2**64
        arrival = rng.expovariate(1)
        result = path_size()
        while arrival < mean:
            arrival += rng.expovariate(1)
            if arrival < mean:
                result = min(result, path_size())
        return result

    return [best() for _ in range(RUNS)]


if __name__ == '__main__':
    rng = Random(939)
    paths = [sample(rng, *layer) for layer in LAYERS]
    fixed = 11416 + sum(layer[1] * width for layer, width in zip(LAYERS, [256, 256, 240]))
    assert fixed == 21752
    sizes = sorted(fixed + sum(parts) for parts in zip(*paths))
    print('p05, median, p95:', sizes[RUNS // 20], median(sizes), sizes[19 * RUNS // 20])
    print('below 44,000 bytes:', sum(x < 44000 for x in sizes) / RUNS)
