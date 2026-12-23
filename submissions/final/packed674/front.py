"""Reconcile a standalone PCS payload with the pinned #674 compact layout."""
from pathlib import Path
import re
import sys

root = Path(sys.argv[2]) if len(sys.argv) == 3 and sys.argv[1] == "--rust" else Path(".lake/674work/submissions/final/lean")
source = (root / "ShortFrontBDef.lean").read_text()
spec = source.split("def frontSpec :", 1)[1].split("#[", 1)[1].split("]", 1)[0]
slots = [(int(t), int(x)) for t, x in re.findall(r"\((\d+), (\d+)\)", spec)]
assert len(slots) == 310
assert sum(x for t, x in slots if t == 0) == 2430
assert sum(x for t, x in slots if t == 3) == 1440
assert 2430 * 8 + 1440 // 8 + 2 == 19622
# Header stores 102 words after the 3 omitted constants. Remove the old
# root, grind-zero nonce and two OOD answers. Keep sponge, typed, bus and the 20-bit ring nonce.
assert slots[3:6] == [(0, 106), (1, 1), (0, 4)]
cut = slots.index((3, 20))
assert slots[cut-1] == (0, 62)
assert slots.count((3, 20)) == 1
prefix = [(0, 102)] + slots[6:cut+1]
words = sum(x for t, x in prefix if t == 0)
bits = sum(x for t, x in prefix if t == 3)
assert all(t in (0, 3) for t, _ in prefix)
retained = 2 + words * 8 + (bits+7)//8
assert (cut, words, bits, retained) == (267, 762, 1002, 6224)
if sys.argv[1:2] == ["--rust"]:
    print("const SLOTS: &[(usize, usize)] = &[")
    for tag, n in prefix:
        print(f"    ({tag}, {n}),")
    print("];")
    sys.exit(0)
print("Packed #674 front including the ring nonce", retained)
for file in sys.argv[1:]:
    size = Path(file).stat().st_size
    print(file, "measured opening", size, "projected total", size+retained)
