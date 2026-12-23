"""Prover reliability estimate under independent uniformly distributed ticket lanes."""
from math import exp, log2

from slots import NONCES
from windows import BATCH, DRAW_SLOTS, WINDOWS


def threshold(price):
    return (1895 << 53) // price


tickets = [
    *map(threshold, (6889, 4, 8286, 9846, 13152, 13267, 128)),
    20807050464,
    *map(threshold, (26, 139, 156, 211, 259, 11)),
    54181661054,
    *map(threshold, (21, 15, 17, 23, 30)),
    21333302637708,
]
assert len(tickets) == len(NONCES)
# Cover the largest configured window in each layer, including the
# 1,200-million terminal ceiling used by the native stopping rule.
for i, trials in zip(DRAW_SLOTS, zip(*WINDOWS, strict=True), strict=True):
    window = max(trials) * 1_000_000
    # A full batch has 2^18 trials. Preserve room for rounding up.
    assert window + BATCH < 2 ** NONCES[i][1]
    print(f"draw at {NONCES[i][0]} has window {window:,} and capacity {2**NONCES[i][1]:,}")

# For a first-hit search with per-trial success probability p, the
# chance that no legal nonce fits w bits is (1-p)^(2^w) ≤ exp(-p * 2^w).
# The best-of-window search returns an index inside the window if any
# trial qualifies. Otherwise it continues to the first qualifying index.
bound = sum(exp(-t / 2**(64-w)) for t, (_, w) in zip(tickets, NONCES))
print(f"ideal-model union bound ~ 2^({log2(bound):.3f})")
assert log2(bound) < -210
