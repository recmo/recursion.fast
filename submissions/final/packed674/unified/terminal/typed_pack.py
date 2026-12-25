"""Lossless compact form of typed_export.lean's sparse matrix, in original order."""

from collections import Counter
import itertools
from pathlib import Path
import struct
import sys


def pack(raw):
    magic, n, m = struct.unpack_from("<8sQQ", raw)
    assert magic == b"UniTy001" and n in (2104722, 1988475) and m == 3312
    assert len(raw) == 24 * (1 + n + m)
    at = 24 * (1 + m)
    coeff = {}

    def deltas():
        prev = 0
        for key, re, im in struct.iter_unpack("<QQQ", memoryview(raw)[at:]):
            code = coeff.setdefault((re, im), len(coeff))
            assert 0 <= code < 256 and key < 2**43
            yield (((key - prev) % (1 << 43)) << 8) | code
            prev = key

    # A byte for frequent moves. 254 introduces a run of one frequent
    # move and 255 introduces a literal (43-bit delta + coefficient index).
    frequent = {d: i for i, (d, _) in enumerate(Counter(deltas()).most_common(254))}
    out = bytearray(b"UniTy002" + raw[8:at])
    out.extend(struct.pack("<Q", len(coeff)))
    for c in coeff:
        out.extend(struct.pack("<QQ", *c))
    for d in frequent:
        out.extend(struct.pack("<Q", d))
    for d, g in itertools.groupby(deltas()):
        count = sum(1 for _ in g)
        if d not in frequent:
            out.extend((b"\xff" + d.to_bytes(7, "little")) * count)
        elif count < 4:
            out.extend(bytes([frequent[d]]) * count)
        else:
            out.extend(struct.pack("<BBI", 254, frequent[d], count))
    return out


if __name__ == "__main__":
    src, dst = map(Path, sys.argv[1:])
    raw = src.read_bytes()
    compact = pack(raw)
    dst.write_bytes(compact)
    print(f"{len(raw)} bytes packed to {len(compact)} bytes")
