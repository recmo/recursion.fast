"""Local compiled acceptance diagnostics. Run from the repository root."""
import os
from pathlib import Path
from statistics import median
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "packed674/unified"))
from check_final import checks, signed, warmed_run


def check(loader, badge, directory):
    vk = (directory / "vk.hex").read_text().strip()
    stmt = (directory / "statement").read_text().strip()
    path = directory / "proof.bin"
    data = path.read_bytes()
    packet = signed.parse(data)
    if not packet or len(packet.pi) < 3865 or not packet.trace:
        raise ValueError("invalid input packet")
    n = len(packet.pi)
    with tempfile.TemporaryDirectory() as tmp:
        warm = Path(tmp) / "warm"
        warm.write_bytes(checks.warm_file())
        good = f"{vk} {stmt} {path}"
        reject = [f"{vk} {'00'*32} {path}"]
        for offset in [8, 15, 8+3864, 8+n-59, 8+n-1, 24+n+len(packet.trace[0][0]), -1]:
            changed = Path(tmp) / str(offset)
            blob = bytearray(data)
            blob[offset] ^= 1
            changed.write_bytes(blob)
            reject.append(f"{vk} {stmt} {changed}")
        times = []
        for i in range(3):
            lines = [f"{os.urandom(32).hex()} {os.urandom(32).hex()} {warm}", good]
            if i == 2:
                lines += reject
            rows, why, startup = warmed_run([loader, badge, "--serve"], lines)
            if why or [row[0] for row in rows] != [False, True] + [False]*(len(lines)-2):
                raise RuntimeError((directory, why, rows))
            times.append(rows[1][1] / 1e6)
            print(directory.name, "startup_s", round(startup, 3), "first_ms", times[-1], flush=True)
        print(n, "bytes", len(packet.trace), "calls", len(reject), "rejections",
              "median_ms", median(times), flush=True)


if __name__ == "__main__":
    loader, badge, *streams = [Path(p).resolve() for p in sys.argv[1:]]
    if not streams:
        raise ValueError("provide at least one signed stream")
    for directory in streams:
        check(loader, badge, directory)
