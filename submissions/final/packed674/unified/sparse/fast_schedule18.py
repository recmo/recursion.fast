"""Insert an 18th L0 row after fast_schedule.py without changing the replay tape.

Move all subsequent disk offsets by 256. Leave the last L0 row uncompressed
so the same 17 holes, nonce fields and spill lengths are used throughout.
Optional --ten also transmits a tenth L2 row.
"""
from pathlib import Path
import argparse
import re
from fast_schedule import SCHEDULE, NEW, NONCE_WIDTHS
from schedule_screen import DEN, ticket
from eleven_wire import disk
from nine import once, nonce_layout

OLD = nonce_layout()[1]
MOVED = [(p + (256 if p >= 11776 else 0), w) for p, w in OLD]
assert MOVED[-1] == (19072, 36)
assert 17160 + 816 <= 18264 and 16960 < 17248


def prices(ten):
    amounts = (18, 12, 10 if ten else 9)
    prices = tuple(ticket(i, n, m, amounts[i]) for i, (n, m, _, _) in enumerate(SCHEDULE))
    assert all(t << bits >= 140 * DEN for t, bits in zip(prices, NONCE_WIDTHS.values(), strict=True))
    return prices


def move(text, *offsets):
    for p in sorted(offsets, reverse=True):
        text, count = re.subn(rf'\b{p}\b', str(p+256), text)
        if not count:
            raise ValueError(f'offset {p} missing')
    return text


def lean(name, text, ten):
    if name in ('PackedBundle0301', 'PackedBundle0353', 'PackedExtCascadeTerminal', 'SparseFast'):
        text = once(text, '20984', '21480' if ten else '21240',
                    {'PackedBundle0353':4, 'SparseFast':2}.get(name, 1))
    if name == 'PackedBundle0301':
        text = once(text, '| .first => 17 | .middle => 12 | .last => 9',
                    f'| .first => 18 | .middle => 12 | .last => {10 if ten else 9}')
        text = once(text, str(NEW[0]), str(prices(ten)[0]))
        if ten:
            text = once(text, str(NEW[2]), str(prices(ten)[2]))
        return move(text, 12600, 18752)
    if name == 'PackedBundle0335':
        return once(text, 'bridge 8232 3 4352 ++ four 12800 ++ bridge 13616 2 3072 ++ four 16904',
                    'bridge 8232 3 4608 ++ four 13056 ++ bridge 13872 2 3072 ++ four 17160')
    if name == 'PackedBundle0339':
        return move(text, 12600, 16704)
    if name == 'PackedBundle0342':
        return move(text, 12664)
    if name == 'PackedBundle0349':
        if ten:
            text = once(text, 'u.k+2112+8+9*240', 'u.k+2112+8+10*240')
        return move(text, 11784, 12800, 15888, 16904)
    if name == 'PackedBundle0354':
        return move(text, 12704, 12800, 13720)
    if name == 'PackedBundle0356':
        return move(text, 15888)
    if name == 'PackedBundle0361':
        return move(text, 11784)
    if name == 'PackedExtChainSlots':
        text = once(text, disk(OLD), disk(MOVED))
    if name in ('PackedExtChainSlots', 'SparseFast'):
        return move(text, *(p for p, _ in OLD if p >= 11776), 18824)
    return text


def native(name, text, ten):
    if name == 'mod':
        text = once(text, f'17,\n        {NEW[0]}', f'18,\n        {prices(ten)[0]}')
        if ten:
            text = once(text, f'9,\n        {NEW[2]}', f'10,\n        {prices(ten)[2]}')
    elif name == 'wire':
        text = once(text, '20_984', '21_480' if ten else '21_240')
        text = once(text, '7_424 + 17 * 256, 12_808 + 12 * 256, 18_824 + 9 * 240',
                    f'7_424 + 18 * 256, 13_064 + 12 * 256, 19_080 + {10 if ten else 9} * 240')
    elif name == 'compact_wire':
        text = once(text, '17/12/9 transport with roots, high polynomials and front at unchanged offsets.',
                    f'18/12/{10 if ten else 9} transport using 17 L0 row suffixes.')
        text = once(text, '20984', '21480' if ten else '21240')
        text = move(text, *(p for p, _ in OLD if p >= 11776), 12600, 12664, 16704)
        limit = 40960 - ((21480 if ten else 21240)-1208)
        text = once(text, '21183 - prior', f'{limit-1} - prior')
        text = once(text, '21184 - prior', f'{limit} - prior')
        text = once(text, '9147 + 6567', '8100 + 6300')
    return text


def stage(directory, kind, ten=False):
    if kind == 'lean':
        names = ('PackedBundle0301','PackedBundle0335','PackedBundle0339','PackedBundle0342',
                 'PackedBundle0349','PackedBundle0353','PackedBundle0354','PackedBundle0356',
                 'PackedBundle0361','PackedExtCascadeTerminal','PackedExtChainSlots','SparseFast')
        rewrite, suffix = lean, '.lean'
    else:
        names = ('mod', 'wire', 'compact_wire')
        rewrite, suffix = native, '.rs'
    changes = {}
    for name in names:
        path = Path(directory)/(name + suffix)
        changes[path] = rewrite(name, path.read_text(), ten)
    for path, text in changes.items():
        path.write_text(text)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('kind', choices=('lean', 'native'))
    parser.add_argument('directory', type=Path)
    parser.add_argument('--ten', action='store_true')
    args = parser.parse_args()
    stage(args.directory, args.kind, args.ten)
    costs = prices(args.ten)
    print(f'18/12/{10 if args.ten else 9} thresholds {costs}, expected trials {sum(DEN/x for x in costs):,.0f}')
