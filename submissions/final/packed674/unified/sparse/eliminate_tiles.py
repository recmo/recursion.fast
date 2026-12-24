"""Repack dense elimination output for the compiled 128-by-64 tile evaluator."""

from array import array
from collections import defaultdict
from itertools import groupby
from pathlib import Path
import sys

ROWS = 1 << 20
EMPTY = 0xFFFFFFFF


def placement(keep):
    slots = array("I")
    tail = array("I")
    for _, group in groupby(keep, key=lambda y: y // 64):
        block = list(group)
        if len(block) < 62:
            tail.extend(block)
            continue
        start = len(slots)
        slots.extend([EMPTY] * 64)
        for y in block:
            slots[start + y % 64] = y
    slots.extend(tail)
    assert len(slots) <= 61 * 4096
    assert sorted(y for y in slots if y != EMPTY) == list(keep)
    return slots


def row_permutation(entries):
    # Group long bit recompositions by width and endpoint within a tile.
    counts = defaultdict(int)
    last = defaultdict(int)
    for k in entries[::3]:
        x, y = (k >> 2) % ROWS, k >> 22
        assert x < ROWS // 2
        if 32 * 16384 <= y < 45 * 16384 and k % 4 >= 2:
            counts[x] += 1
            last[x] = max(last[x], y)
    groups = defaultdict(list)
    for x, n in counts.items():
        if n >= 8:
            groups[n, last[x] % 64].append((last[x], x))
    perm = array("I", range(ROWS))
    base = ROWS // 2
    width = 8
    for _, group in sorted(groups.items()):
        for i, (_, x) in enumerate(sorted(group)):
            target = base + (i // width) * 128 + i % width
            assert target < ROWS
            perm[x], perm[target] = target, x
        base += ((len(group) + width - 1) // width) * 128
    return perm


def repack(src, dest):
    keep = array("I", (src / "keep.bin").read_bytes())
    slots = placement(keep)
    idx = {y: i for i, y in enumerate(slots) if y != EMPTY}
    cols = [idx[y] for y in keep]
    entries = array("Q", (src / "entries.bin").read_bytes())
    perm = row_permutation(entries)
    for i in range(0, len(entries), 3):
        k = entries[i]
        x, y = (k >> 2) % ROWS, k >> 22
        z = cols[y] if y < len(cols) else y
        entries[i] = (z << 22) | (perm[x] << 2) | (k & 3)
    dest.mkdir()
    (dest / "keep.bin").write_bytes(slots.tobytes())
    (dest / "rowmap.bin").write_bytes(perm.tobytes())
    (dest / "recover.bin").write_bytes((src / "recover.bin").read_bytes())
    (dest / "entries.bin").write_bytes(entries.tobytes())
    with (src / "matrix.raw").open("rb") as f:
        (dest / "matrix.raw").write_bytes(f.read(24 * 3313) + entries.tobytes())
    print("typed slots", len(slots), "padding", len(slots) - len(keep))


if __name__ == "__main__":
    repack(*map(Path, sys.argv[1:]))
