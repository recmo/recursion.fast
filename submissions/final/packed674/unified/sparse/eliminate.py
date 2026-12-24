"""Generate an offline terminal matrix and inverse map from the #1053 setup."""

from pathlib import Path
from struct import pack, pack_into
import argparse
from stack_budget import census, substitutions


def private(y):
    return y < 17 * 16384 or 48 * 16384 <= y < 53 * 16384


def generate(blob, dest, cap=2):
    original = bytearray()

    def emit(k, c):
        original.extend(pack("<QQQ", k, *c))

    used, mask = census(blob, emit=emit)
    rows = {}
    census(blob, (mask, rows))
    pivots, _ = substitutions(used, rows, cap)
    keep = [y for y, n in enumerate(used) if n and private(y) and y not in pivots]
    index = {y: i for i, y in enumerate(keep)}
    assert len(keep) <= 61 * 4096
    assert all(not private(y) or y in index for rhs in pivots.values() for y in rhs)
    dest.mkdir(exist_ok=True)
    (dest / "reference.bin").write_bytes(original)
    (dest / "keep.bin").write_bytes(b"".join(pack("<I", y) for y in keep))
    (dest / "recover.bin").write_bytes(
        b"".join(
            pack("<III", y, *(rhs + [0xFFFFFFFF] * (2 - len(rhs))))
            for y, rhs in sorted(pivots.items())
        )
    )
    out = bytearray(blob[: 24 * (3312 + 1)])
    out[:8] = b"UniTy001"

    # Preserve row numbers and the two multiplicands. C and D both have
    # weight gamma squared. Combine their coefficients in purely linear rows.
    def term(x, o, y, c):
        z = index[y] if private(y) else y
        out.extend(pack("<QQQ", (z << 22) | (x << 2) | o, *c))

    linear = {x: r for x, r in rows.items() if all(o >= 2 for _, _, o in r)}

    def rewrite(k, c):
        x, y, o = (k >> 2) % (1 << 20), k >> 22, k & 3
        if x not in linear:
            for z in pivots.get(y, (y,)):
                term(x, o, z, c)

    census(blob, emit=rewrite)
    for x, r in linear.items():
        terms = {}
        for y, (a, b), _ in r:
            for z in pivots.get(y, (y,)):
                lo, hi = terms.get(z, (0, 0))
                terms[z] = lo ^ a, hi ^ b
        for z, c in terms.items():
            if c != (0, 0):
                term(x, 2, z, c)
    count = len(out) // 24 - 3313
    pack_into("<Q", out, 8, count)
    (dest / "matrix.raw").write_bytes(out)
    (dest / "entries.bin").write_bytes(out[24 * 3313 :])
    assert (len(keep), len(pivots), count) == (245799, 54991, 1988475)
    print("retained", len(keep), "pivots", len(pivots), "matrix terms", count)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("matrix", type=Path)
    p.add_argument("dest", type=Path)
    a = p.parse_args()
    generate(a.matrix.read_bytes(), a.dest)
