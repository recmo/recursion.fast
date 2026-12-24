"""Move a staged 17/12/9 wire to 17/11/9, before eleven_domain.py.

The shorter middle path table shifts the final switch, final four folds and
high polynomial by one row. The count of expansion draws and the 2,283-word
virtual replay tape remain unchanged. The price/domain pass is separate.
"""
import argparse
from pathlib import Path
from nine import nonce_layout, once

OLD = nonce_layout()[1]
WIDTH = {7416: 35, 12800: 37, 18816: 34}
NEW = [(p - (256 if p >= 15880 else 0), WIDTH.get(p, n)) for p, n in OLD]
assert sum(w for _, w in NEW) == 384 and NEW[-1] == (18560, 34)


def disk(nonces):
    # Derive the interior slots from physical byte offsets. The last raw
    # run grows from 68 to 100 words to cover the same fixed replay prefix.
    bit = 8*7616
    patches = []
    for off, width in nonces:
        if 6344 <= off < 17248:
            patches.append((off, 8, (bit, width, 1)))
        bit += width
    for i in range(17):
        patches.append((7616 + 256*i, 64, (0, 65, 8)))
    slots = []
    cursor = 6344
    for off, n, slot in sorted(patches):
        assert cursor <= off and off % 8 == 0
        if off != cursor:
            slots.append((cursor//8, 64, (off-cursor)//8))
        slots.append(slot)
        cursor = off + n
    slots.append((cursor//8, 64, (17248-cursor)//8))
    assert sum(c for _, _, c in slots) == 1363
    return str(slots)


def tail(text):
    for (p, _), (q, _) in zip(OLD[-6:], NEW[-6:], strict=True):
        text = once(text, str(p), str(q), 2 if p == 18816 else 1)
    return once(text, '18824', '18568')


def lean(name, text):
    if name == 'PackedBundle0301':
        text = once(text, '| .middle => 12 | .last => 9', '| .middle => 11 | .last => 9')
        text = once(text, 'highBlock π 18752', 'highBlock π 18496')
        return once(text, 'pathStart : Nat := 20984', 'pathStart : Nat := 20728')
    if name == 'PackedBundle0335':
        return once(text, 'bridge 13616 2 3072 ++ four 16904', 'bridge 13616 2 2816 ++ four 16648')
    if name == 'PackedBundle0339':
        return once(text, '| 2 => 16704', '| 2 => 16448')
    if name == 'PackedBundle0349':
        text = once(text, 'four 16904', 'four 16648')
        return once(text, '317 15888 0', '317 15632 0', 2)
    if name == 'PackedBundle0356':
        return once(text, '317 15888 0', '317 15632 0')
    if name == 'PackedExtChainSlots':
        text = once(text, disk(OLD), disk(NEW))
        return once(tail(text), '(8*7616+348,36)', '(8*7616+350,34)')
    if name == 'SparseFast':
        text = once(tail(text), '(8*7616+348,36)', '(8*7616+350,34)')
        text = once(text, '(8*7616+348) 36', '(8*7616+350) 34', 2)
        text = once(text, 'by decide : 36 < 64', 'by decide : 34 < 64')
    n = {'SparseFast': 2, 'PackedBundle0353': 4, 'PackedExtCascadeTerminal': 1}.get(name)
    return once(text, '20984', '20728', n) if n else text


def native(name, text):
    if name == 'mod':
        if 'const BUDGET: [usize; 3] = [0, 0, 0];' not in text:
            raise ValueError('stage UNIFIED_SEARCH=first before eleven_wire.py')
        return once(text, '12,\n        200535640034,', '11,\n        200535640034,')
    if name == 'wire':
        text = once(text, '20_984', '20_728')
        return once(text, '12_808 + 12 * 256, 18_824', '12_808 + 11 * 256, 18_568')
    if name == 'compact_wire':
        for a, b in zip(OLD, NEW, strict=True):
            if a != b:
                text = once(text, str(a), str(b))
        text = once(text, '17/12/9 transport with roots, high polynomials and front at unchanged offsets.',
                    '17/11/9 transport. The final high polynomial starts at byte 16448.')
        for a, b in [('20984', '20728'), ('(16704, 2112)', '(16448, 2112)'),
                     ('21183 - prior', '21439 - prior'), ('21184 - prior', '21440 - prior')]:
            text = once(text, a, b)
    return text


LEAN = ('PackedBundle0301', 'PackedBundle0335', 'PackedBundle0339', 'PackedBundle0349',
        'PackedBundle0353', 'PackedBundle0356', 'PackedExtChainSlots', 'PackedExtCascadeTerminal',
        'SparseFast')


def stage(root, kind='lean'):
    if kind == 'lean':
        names, rewrite, suffix = LEAN, lean, '.lean'
    elif kind == 'native':
        names, rewrite, suffix = ('mod', 'wire', 'compact_wire'), native, '.rs'
    else:
        raise ValueError(kind)
    changes = {}
    for name in names:
        path = Path(root) / (name + suffix)
        changes[path] = rewrite(name, path.read_text())
    for path, text in changes.items():
        path.write_text(text)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('kind', choices=['lean', 'native'])
    parser.add_argument('directory', type=Path)
    args = parser.parse_args()
    stage(args.directory, args.kind)
