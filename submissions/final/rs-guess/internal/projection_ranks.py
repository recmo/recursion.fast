"""Exact binary cut ranks of the ColumnTiles routing tensor.

Every supported address pair has coefficient one. Extension of scalars
from GF(2) preserves these ranks in the verifier's binary extension field.
The polynomial coefficients and transcript-dependent computations are
outside this tensor. Run with the path to ColumnTiles.lean.
"""
from pathlib import Path
import re
import sys


def routing(path):
    body = path.read_text().split('def blocks : List Block := [')[1].split(']')[0]
    triples = re.findall(r'⟨(\d+),\s*(\d+),\s*(\d+)⟩', body)
    points = []
    for triple in triples:
        bits, src, dst = map(int, triple)
        for i in range(1 << bits):
            points.append(((src << bits) + i, (dst << bits) + i))
    assert len({s for s, _ in points}) == len(points) == 1352
    assert {d for _, d in points} == {d for d in range(2048)
                                      if (d % 2 + d // 64 % 4 * 2 + d // 1024 * 8) < 14
                                      and (d // 2 % 32 + d // 256 % 4 * 32 < 96 or
                                           (d // 2 % 32 + d // 256 % 4 * 32 == 96 and d < 1024))}
    return [s | d << 11 for s, d in points]


def rank(points, mask):
    # Compress only the occupied column labels before bitset elimination.
    columns, rows, basis = {}, {}, {}
    for pair in points:
        r = pair & mask
        c = columns.setdefault(pair ^ r, len(columns))
        rows[r] = rows.get(r, 0) ^ (1 << c)
    for row in rows.values():
        while row:
            pivot = row.bit_length()
            if pivot not in basis:
                basis[pivot] = row
                break
            row ^= basis[pivot]
    return len(basis)


def paired(points):
    # One four-valued symbol per source bit and matching destination bit.
    # Complementary cuts are transposes.
    full = 2047
    ranks = [rank(points, m | m << 11) for m in range(1024)]
    ranks += ranks[::-1]
    return ranks


def optimize(ranks):
    # Minimize peak width, then dense transfer size under that peak.
    full = 2047
    peak = [1]
    for m in range(1, full + 1):
        peak.append(max(ranks[m], min(peak[m ^ (1 << b)] for b in range(11) if m >> b & 1)))
    best = {0: (0, [])}
    for m in range(1, full + 1):
        if ranks[m] > peak[-1]:
            continue
        choices = [(best[p][0] + 4 * ranks[p] * ranks[m], best[p][1] + [b])
                   for b in range(11) if m >> b & 1 and (p := m ^ (1 << b)) in best]
        if choices:
            best[m] = min(choices)
    return best[full][1]


def compile_cores(points, order):
    """Factor each residual relation into a basis of suffix functions."""
    states = [set(points)]
    cores = []
    for b in order:
        bit = 1 << b
        mask = bit | bit << 11
        basis, pivots, rows = [], {}, []
        for state in states:
            parts = [set() for _ in range(4)]
            for p in state:
                symbol = ((p >> b) & 1) + 2 * ((p >> (b+11)) & 1)
                parts[symbol].add(p & ~mask)
            weights = []
            for part in parts:
                weight = 0
                while part:
                    pivot = max(part)
                    if pivot not in pivots:
                        pivots[pivot] = len(basis)
                        basis.append(part.copy())
                    k = pivots[pivot]
                    weight ^= 1 << k
                    part ^= basis[k]
                weights.append(weight)
            rows.append(weights)
        states = basis
        cores.append(rows)
    assert states == [{0}]
    return cores


def check_packed(points, order, cores):
    """Evaluate every Boolean address pair in parallel using integer bitsets."""
    states = [1]
    full = 1
    for rows in reversed(cores):
        n = len(rows)
        new = [0] * n
        for i, row in enumerate(rows):
            for symbol, weights in enumerate(row):
                while weights:
                    bit = weights & -weights
                    new[i] ^= states[bit.bit_length()-1] << (symbol * full)
                    weights ^= bit
        states, full = new, 4 * full
    assert len(states) == 1 and full == 1 << 22
    expected = bytearray(full // 8)
    for p in points:
        idx = 0
        for b in order:
            idx = 4 * idx + ((p >> b) & 1) + 2 * ((p >> (b+11)) & 1)
        expected[idx // 8] |= 1 << (idx % 8)
    assert states[0].to_bytes(len(expected), 'little') == expected
    return sum(c.bit_count() for rows in cores for row in rows for c in row)


def report(points):
    ranks = paired(points)
    order = optimize(ranks)
    # For well-formed 97-coefficient openings, split the coefficient
    # table by its seven band digits. The other four destination digits
    # carry a product of one-bit weights, with no additional rank.
    bands = [(i % 32 << 1) | (i // 32 << 8) for i in range(97)]
    counts = [len({b & m for b in bands}) for m in range(2048)]
    bounds = [min(1 << min(m.bit_count(), 11 - m.bit_count()),
                  r * min(counts[m], counts[2047 ^ m])) for m, r in enumerate(ranks)]
    weighted_order = optimize(bounds)
    print('Separated source/destination rank', rank(points, 2047))
    for label, bits in [('Low first', list(range(11))), ('Optimal paired', order),
                        ('Coefficient-aware', weighted_order)]:
        m, widths, weighted = 0, [1], [1]
        for b in bits:
            m |= 1 << b
            widths.append(ranks[m])
            weighted.append(bounds[m])
            assert ranks[m] == rank(points, m | m << 11)
        entries = sum(4 * a * b for a, b in zip(widths, widths[1:]))
        cores = compile_cores(points, bits)
        assert [len(rows) for rows in cores] + [1] == widths
        nonzero = check_packed(points, bits, cores)
        print(label, bits, 'ranks', widths, 'dense entries', entries, 'nonzero', nonzero)
        print('  After lane and coefficient contraction, upper bounds', weighted)


if __name__ == '__main__':
    report(routing(Path(sys.argv[1])))
