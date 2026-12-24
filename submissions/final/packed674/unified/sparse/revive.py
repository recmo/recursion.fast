"""Reprice 17/11/9 without changing any wire offsets or domain sizes.

Apply after eleven130 and both marked-family proofs. The integer checks
here mirror the draw bounds. Lean independently checks the complete entry.
"""
import argparse
from pathlib import Path
from eleven_domain import once
from schedule_screen import DEN, ticket
import width_l0 as old

SCHEDULE = (old.SCHEDULE[0], (8388608, 12000, 69, 11), (3145728, 1000, 41, 9))
NEW = tuple(ticket(i, n, m, q) for i, (n, m, _, q) in enumerate(SCHEDULE))


def check():
    for (n, m, delta, q), limit, bits in zip(SCHEDULE, NEW, old.NONCE_WIDTHS.values(), strict=True):
        assert limit * ((m + delta) * ((2**40+n-1)//n))**q <= 1895 << (40*q-75)
        assert limit << bits >= 140 * DEN
    return sum(DEN/x for x in NEW)


def stage(directory, kind):
    check()
    target = directory / ('mod.rs' if kind == 'native' else 'PackedBundle0301.lean')
    text = target.read_text()
    if kind == 'native' and 'const BUDGET: [usize; 3] = [0, 0, 0];' not in text:
        raise ValueError('fast11 requires first-eligible search')
    edits = {}
    if kind == 'lean':
        marked = (directory / 'PackedBundle0320.lean').read_text()
        if 'if l = 0 then 130000 else if l = 1 then 12000 else 1000' not in marked:
            raise ValueError('stage the new marked-family covers first')
        path = directory / 'PackedBundle0343.lean'
        bounds = path.read_text()
    for i in (1, 2):
        text = once(text, str(old.NEW[i]), str(NEW[i]))
        if kind == 'lean':
            suffix = ('', '+49+20', '+21+20')[i]
            bounds = once(bounds, str(old.SCHEDULE[i][1])+suffix, str(SCHEDULE[i][1])+suffix)
    if kind == 'lean':
        edits[path] = bounds
    edits[target] = text
    for path, text in edits.items():
        path.write_text(text)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('kind', choices=('lean', 'native'))
    parser.add_argument('directory', type=Path)
    args = parser.parse_args()
    stage(args.directory, args.kind)
    print(f'17/11/9 thresholds {NEW}, expected first hit work {check():,.0f}')
