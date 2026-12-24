"""Smaller middle domain for 17/12/9. Apply after nine.py and draw_price.py."""
import argparse
from pathlib import Path
import fast_schedule as fast
from eleven_domain import once
from schedule_screen import DEN, ticket

SCHEDULE = (fast.SCHEDULE[0], (6291456, 14324, 69, 12), fast.SCHEDULE[2])
NEW = tuple(ticket(i,n,m,q) for i,(n,m,_,q) in enumerate(SCHEDULE))
RETAINED = (17,22,23)


def stage(directory, kind):
    old = fast.SCHEDULE, fast.RETAINED, fast.NEW
    try:
        fast.SCHEDULE, fast.RETAINED, fast.NEW = SCHEDULE, RETAINED, NEW
        fast.stage(directory, kind)
    finally:
        fast.SCHEDULE, fast.RETAINED, fast.NEW = old
    if kind == 'native':
        path = directory/'mod.rs'
        path.write_text(once(path.read_text(), '[1 << 23, 1 << 23, 1 << 22]',
                            '[1 << 23, 3 << 21, 1 << 22]'))
        return
    for name, changes in {
        'PackedBundle0301': [('.middle => 8388608', '.middle => 6291456')],
        'PackedBundle0320': [('if l = 1 then 8388608', 'if l = 1 then 6291456'),
                             ('16903 else 1438', '14324 else 1438'),
                             ('21 else 23 : Nat', '22 else 23 : Nat')],
        'PackedBundle0343': [('16903+49+20', '14324+49+20')],
    }.items():
        path = directory/(name+'.lean')
        text = path.read_text()
        for before, after in changes:
            text = once(text, before, after)
        path.write_text(text)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('kind', choices=('lean', 'native'))
    parser.add_argument('directory', type=Path)
    args = parser.parse_args()
    stage(args.directory, args.kind)
    print(f'17/12/9 thresholds {NEW}, expected work {sum(DEN/x for x in NEW):,.0f}')
