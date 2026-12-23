"""Stage the 17/12/9 opening on a *copy* of candidate 29's unbundled Lean
directory or native src/terminal. Also apply draw_price.stage to Lean before
bundling. The domain sizes, front, roots, virtual slots and high offsets stay
fixed. Only the last opening shortens, so no earlier replay offset moves.
"""
import argparse
import ast
from pathlib import Path

OLD = (20807050464, 54181661054, 21333302637708)
NEW = (77010469981, 200535640034, 37817565423)
SCHEDULE = ((8388608, 139937, 678, 17), (4194304, 11748, 69, 12), (2359296, 1089, 41, 9))
NONCE_WIDTHS = {7416: 36, 12800: 34, 18816: 36}
TABLE = 7616
BASE = Path(__file__).with_name('holes.rs')


def tickets():
    # 1895 / 2^139 per draw. delta includes the full domain-query allowance.
    for n, agreement, delta, draws in SCHEDULE:
        bad = (agreement + delta) * ((2**40 + n - 1) // n)
        yield (1895 << (64 + 40*draws - 139)) // bad**draws


def nonce_layout():
    text = BASE.read_text().split(' = [', 1)[1].split('];', 1)[0]
    old = ast.literal_eval('[' + text + ']')
    new = [(off, NONCE_WIDTHS.get(off, width)) for off, width in old]
    assert len(new) == 21 and sum(w for _, w in old) == sum(w for _, w in new) == 384
    assert tuple(tickets()) == NEW
    return old, new


def once(text, old, new, count=1):
    if text.count(old) != count:
        raise ValueError(f'expected {count} occurrence(s) of {old!r}, found {text.count(old)}')
    return text.replace(old, new)


def thresholds(text):
    for a, b in zip(OLD, NEW, strict=True):
        text = once(text, str(a), str(b))
    return text


def slots(text):
    old, new = nonce_layout()
    before = after = TABLE*8
    for (p, a), (_, b) in zip(old, new, strict=True):
        if p == 18816:
            text = once(text, f'(8*7616+{before-TABLE*8},{a})', f'(8*7616+{after-TABLE*8},{b})')
        elif (before, a) != (after, b):
            text = once(text, str((before, a, 1)), str((after, b, 1)))
        before += a
        after += b
    assert before == after == TABLE*8 + 384
    return text


def lean(name, text):
    expected = {'PackedBundle0301': 1, 'PackedBundle0353': 4,
                'PackedExtCascadeTerminal': 1, 'SparseFast': 2}
    if name in expected:
        text = once(text, '21224', '20984', expected[name])
    if name == 'PackedBundle0301':
        text = once(text, '| .last => 10', '| .last => 9')
        text = thresholds(text)
    elif name == 'PackedBundle0349':
        text = once(text, 'u.k+2112+8+10*240', 'u.k+2112+8+9*240')
    elif name == 'PackedExtChainSlots':
        text = slots(text)
    elif name == 'SparseFast':
        text = once(text, '(8*7616+352) 32', '(8*7616+348) 36', 2)
        text = once(text, '(8*7616+352,32)', '(8*7616+348,36)')
        text = once(text, 'by decide : 32 < 64', 'by decide : 36 < 64')
    return text


def native(name, text):
    if name == 'mod':
        text = once(text, '10,\n        21333302637708', '9,\n        21333302637708')
        text = thresholds(text)
    elif name == 'wire':
        text = once(text, '21_224', '20_984')
        text = once(text, '18_824 + 10 * 240', '18_824 + 9 * 240')
    elif name == 'compact_wire':
        for a, b in zip(*nonce_layout(), strict=True):
            if a != b:
                text = once(text, str(a), str(b))
        for a, b in [('17/12/10', '17/12/9'), ('21224', '20984'),
                     ('20943 - prior', '21183 - prior'), ('20944 - prior', '21184 - prior')]:
            text = once(text, a, b)
    return text


def stage(root, kind='lean'):
    root = Path(root)
    if kind == 'lean':
        names = ('PackedBundle0301', 'PackedBundle0349', 'PackedBundle0353',
                 'PackedExtCascadeTerminal', 'PackedExtChainSlots', 'SparseFast')
        rewrite, suffix = lean, '.lean'
    elif kind == 'native':
        names = ('mod', 'wire', 'compact_wire')
        rewrite, suffix = native, '.rs'
    else:
        raise ValueError(kind)
    changes = {}
    for name in names:
        path = root / (name + suffix)
        changes[path] = rewrite(name, path.read_text())
    for path, text in changes.items():
        path.write_text(text)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('kind', choices=['lean', 'native'])
    parser.add_argument('directory', type=Path)
    args = parser.parse_args()
    stage(args.directory, args.kind)
