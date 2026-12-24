"""Reprice nine.py's 17/12/9 wire for first-eligible draws on larger domains.

Run immediately after nine.py (and draw_price.py on Lean). Apply page_lanes,
fast_open, fast_word, rs130/stage and rs/by_band as on eleven130. Omit
tight_l0.py: this pass already encodes the 130000 agreement and its price.
"""
import argparse
from pathlib import Path
import eleven_domain as base
from eleven_domain import once
from schedule_screen import DEN, K, ticket, ceildiv, static_bounds

SCHEDULE = ((8388608, 130000, 678, 17), (8388608, 16903, 69, 12), (4194304, 1438, 41, 9))
RETAINED = (17, 21, 23)
NEW = tuple(ticket(i, n, m, q) for i, (n, m, _, q) in enumerate(SCHEDULE))
NONCE_WIDTHS = {7416: 36, 12800: 34, 18816: 36}


def verify():
    ingest = 0
    for i, (n, m, delta, q) in enumerate(SCHEDULE):
        static_bounds(i)
        groups = 1 << (21 if i < 2 else 20)
        assert n <= 4*groups and 5*groups <= 2**24
        deep = 2*n - (1 << (n-1).bit_length())
        tile = 8 << (15-4*i)
        assert deep % tile == (n-deep) % tile == 0
        assert NEW[i]*(m+delta)**q*ceildiv(2**40, n)**q <= 1895 << (40*q-75)
        assert NEW[i] << tuple(NONCE_WIDTHS.values())[i] >= 140*DEN
        quota = K[i]+8
        ingest += 78+n*(187503+44*K[i]+10*quota)+quota*185215
    assert 250000000000000 + ingest <= 272981392768776
    return ingest


def stage(directory, kind):
    verify()
    old = base.SCHEDULE, base.RETAINED, base.NEW
    try:
        base.SCHEDULE, base.RETAINED, base.NEW = SCHEDULE, RETAINED, NEW
        if kind == 'native':
            path = directory/'mod.rs'
            text = base.native(path.read_text())
            text = once(text, '[1 << 23, 1 << 23, 12 << 18]', '[1 << 23, 1 << 23, 1 << 22]')
            if 'const BUDGET: [usize; 3] = [0, 0, 0];' not in text:
                raise ValueError('use UNIFIED_SEARCH=first')
            path.write_text(text)
            return
        names = ('UnifiedFinish', 'PackedBundle0301', 'PackedBundle0303Part1', 'PackedDomainLog',
                 'PackedBundle0318', 'PackedBundle0320', 'PackedBundle0343', 'PackedBandLayer1', 'PackedBandLayer2')
        changes = {}
        for name in names:
            path = directory/f'{name}.lean'
            text = base.lean(name, path.read_text())
            if name in ('PackedBundle0301', 'PackedBundle0320'):
                text = once(text, '3145728', '4194304')
            if name == 'PackedBundle0320':
                text = once(text, '16903 else 1238', '16903 else 1438')
                text = once(text, '21 else 24 : Nat', '21 else 23 : Nat')
            if name == 'PackedBundle0343':
                text = once(text, '139937+658+20', '130000+658+20')
                text = once(text, '1238+21+20', '1438+21+20')
            changes[path] = text
        for path, text in changes.items():
            path.write_text(text)
    finally:
        base.SCHEDULE, base.RETAINED, base.NEW = old


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('kind', choices=('lean', 'native'))
    parser.add_argument('directory', type=Path)
    args = parser.parse_args()
    stage(args.directory, args.kind)
    print(f'17/12/9 thresholds {NEW}, expected trials {sum(DEN/x for x in NEW):,.0f}, ingest {verify()}')
