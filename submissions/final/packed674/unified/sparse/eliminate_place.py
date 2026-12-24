"""Preserve original 11-bit matrix offsets while filling 68 typed pages."""

from array import array
from pathlib import Path
import sys


def placement(keep):
    slots = array("I", [0xFFFFFFFF]) * (68 * 4096)
    for y in keep:
        if y < len(slots):
            slots[y] = y
    holes = [[] for _ in range(2048)]
    for i in reversed(range(len(slots))):
        if slots[i] == 0xFFFFFFFF:
            holes[i % 2048].append(i)
    for y in keep:
        if y >= len(slots):
            slots[holes[y % 2048].pop()] = y
    return slots


def place(src, dest):
    dest.mkdir()
    keep = array("I", (src / "keep.bin").read_bytes())
    slots = placement(keep)
    idx = {y: i for i, y in enumerate(slots) if y != 0xFFFFFFFF}
    assert sorted(idx) == list(keep) and len(idx) == len(keep)
    assert all((i - y) % 2048 == 0 for y, i in idx.items())
    print("unchanged", sum(y == i for y, i in idx.items()), "of", len(idx))
    (dest / "keep.bin").write_bytes(slots.tobytes())
    (dest / "recover.bin").write_bytes((src / "recover.bin").read_bytes())
    a = array("Q", (src / "entries.bin").read_bytes())
    logical = a[:]
    for i in range(0, len(a), 3):
        y = a[i] >> 22
        if y < len(keep):
            logical[i] = (keep[y] << 22) | (a[i] % (1 << 22))
            a[i] = (idx[keep[y]] << 22) | (a[i] % (1 << 22))
    (dest / "logical.bin").write_bytes(logical.tobytes())
    (dest / "entries.bin").write_bytes(a.tobytes())
    with (src / "matrix.raw").open("rb") as f:
        (dest / "matrix.raw").write_bytes(f.read(24 * 3313) + a.tobytes())


if __name__ == "__main__":
    place(*map(Path, sys.argv[1:]))
