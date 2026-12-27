"""Accounting for three accumulator designs on a cached pair of P17 setup files."""
from pathlib import Path
import struct
import sys


def count(path):
    # Raw r3typed::qbin payload. Read just the counts preceding the sparse terms.
    with path.open('rb') as f:
        header = f.read(88)
        if header[:7] != b'LVM6QR2' or struct.unpack_from('<Q', header, 80)[0] != path.stat().st_size - 88:
            raise ValueError(f'not a raw Q setup file: {path}')

        def number():
            return struct.unpack('<Q', f.read(8))[0]

        f.seek(number() * 32, 1)
        f.seek(number() * 16, 1)
        entries = number()
        if f.tell() + 24 * entries > path.stat().st_size:
            raise ValueError('truncated terms')
        return entries


def main(setup):
    counts = [count(setup / name) for name in ('lvm6-q.bin', 'lvm6-q-leaf.bin')]
    if counts != [1469212, 1711132]:
        raise ValueError(f'unexpected matrix sizes {counts}')
    coord = 1 + 2 + 20 + 21
    header = 16 * (coord + 1)
    # Direct, literal five-table product chain. Multiplication by a fixed
    # coefficient is linear. Four variable products remain per sparse term.
    print('sparse terms', counts, 'literal variable products', sum(counts) * 4)
    print('full point + value bytes', header, 'private limbs', 2 * (coord + 1))
    # A standalone quadratic sumcheck can omit one coefficient each round.
    separate = coord * 2 * 16
    print('separate quadratic bytes', separate, 'net added before endpoints', separate - header)
    # Count only slots already allocated to arithmetic. Do not assign a
    # soundness budget or credit for sharing without an endpoint proof.
    overlap = 20 + 21
    print('gate and wire rounds', overlap, 'remaining rounds', coord - overlap,
          'conditional bytes for remaining quadratic rounds', 32 * (coord - overlap))
    print('existing intermediate line coefficients', coord + 1, 'bytes', header)


if __name__ == '__main__':
    main(Path(sys.argv[1]))
