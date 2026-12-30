"""Experimental tag 11 with three seven-bit exceptions. Use only with SparseTrial."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from check_packing import HIGH, MARK, MIN, WIDTHS, put, widths


def encode(pi):
    if (not MIN+46 <= len(pi) <= 1 << 20 or pi[0] != 83 or pi[7] != 3
            or pi[MARK] or any(pi[HIGH:HIGH+16])):
        return None
    bits = int.from_bytes(pi[1:7] + pi[3688:MARK], 'little')
    offsets = []
    packed = shift = 0
    for i, (w, k) in enumerate(zip(WIDTHS, widths(3))):
        x = bits % (1 << w)
        bits >>= w
        if x >> k:
            if x >> k != 1 or len(offsets) == 3:
                return None
            offsets.append(i)
        packed |= (x % (1 << k)) << shift
        shift += k
    if not offsets:
        return None  # Prefer the existing 48-byte tag.
    for i in offsets + [127]*(3-len(offsets)):
        packed |= i << shift
        shift += 7
    assert shift == 446
    out = bytearray(pi[:-46])
    out[HIGH:HIGH+16] = pi[-46:-30]
    packed |= int.from_bytes(pi[-30:], 'little') << shift
    put(out, packed | (3 << 686))
    return out


if __name__ == '__main__':
    dest = Path(sys.argv[1])
    dest.mkdir(exist_ok=True, parents=True)
    for path in map(Path, sys.argv[2:]):
        raw = path.read_bytes()
        pi = raw[8:8+int.from_bytes(raw[:8], 'little')]
        sparse = encode(pi)
        if sparse is not None:
            print(path.name, len(pi), len(sparse))
            (dest/path.name).write_bytes(sparse)
            (dest/(path.name+'.expected')).write_bytes(pi)
