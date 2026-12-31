"""Local paired badge timing, pinned externally with taskset. Run from repository root."""
import os
from pathlib import Path
from statistics import median
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "packed674/unified"))
from check_final import checks, warmed_run

loader, stream, control, candidate = [Path(p).resolve() for p in sys.argv[1:]]
vk = (stream / "vk.hex").read_text().strip()
stmt = (stream / "statements").read_bytes()[-32:].hex()
proof = stream / "proof-16.bin"
line = f"{vk} {stmt} {proof}"
first, repeated = [[], []], [[], []]
with tempfile.TemporaryDirectory() as d:
    warm = Path(d) / "warm"
    warm.write_bytes(checks.warm_file())
    changed = Path(d) / "changed"
    raw = bytearray(proof.read_bytes())
    raw[128] ^= 1
    changed.write_bytes(raw)
    for k in [1, 0, 0, 1, 1, 0]:
        badge = (control, candidate)[k]
        lines = [f"{os.urandom(32).hex()} {os.urandom(32).hex()} {warm}"] + [line]*16
        lines += [f"{vk} {stmt} {changed}", f"{vk} {'00'*32} {proof}"]
        result, why, startup = warmed_run([loader, badge, "--serve"], lines)
        if why or [row[0] for row in result] != [False]+[True]*16+[False]*2:
            raise RuntimeError((why, result))
        first[k].append(result[1][1]/1e6)
        repeated[k].extend(row[1]/1e6 for row in result[2:17])
        print(k, "startup_s", round(startup, 3), "first_ms", first[k][-1],
              "repeat_ms", median(repeated[k][-15:]), flush=True)
for label, times in (("first", first), ("repeat", repeated)):
    a, b = map(median, times)
    print(label, "control", a, "candidate", b, "delta_pct", (b/a-1)*100)
