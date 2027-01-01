"""Measure the three matched AVX2 terminals after signed_stream.py completes replay.

Run from the repository root, pinned to one CPU. Supply the loader, stream
directory and three Gate-built badges in reference, master, candidate order.
"""
import json
import os
from pathlib import Path
from statistics import median
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
import reader_schedule76 as schedule

REFERENCE_MS = 61.964633  # Accepted #1053, median of three Yukon checks.


def main(loader, root, reference, master, candidate):
    if len(os.sched_getaffinity(0)) != 1:
        raise SystemExit("Pin the calibration process to one CPU with taskset")
    badges = {"ref1053": reference, "master": master, "avx76": candidate}
    streams = {name: root / ("timed16-" + name) for name in badges}
    for field in ("statement", "vk.hex", "prev.bin", "prev.stmt", "leaf.bin"):
        if len({(s / field).read_bytes() for s in streams.values()}) != 1:
            raise ValueError(f"unmatched input {field}")
    for name, stream in streams.items():
        replay = root / ("secure16-" + name)
        if (stream / "proof.bin").read_bytes() != (replay / "proof.bin").read_bytes():
            raise ValueError(f"terminal replay mismatch for {name}")

    times = {name: [] for name in badges}
    reader = Path(__file__).with_name("reader_bench76.py")
    for name in ("ref1053", "avx76", "master"):
        lines = subprocess.check_output(
            [sys.executable, "-B", reader, loader, badges[name], streams[name]], text=True
        ).splitlines()
        for line in lines:
            print(line, flush=True)
            if "first_ms" in line:
                times[name].append(float(line.split()[-1]))
        if len(times[name]) != 3:
            raise RuntimeError(f"expected three fresh checks for {name}")

    with tempfile.TemporaryDirectory() as tmp:
        warm = Path(tmp) / "warm"
        warm.write_bytes(schedule.checks.warm_file())
        order = ["avx76", "master", "ref1053"]
        for batch in (order, order[::-1]):
            for name in batch + batch[::-1] + batch:
                row = schedule.check(loader, badges[name], streams[name], warm)
                print(json.dumps(row), flush=True)
                times[name].append(row["wall_ms"])

    baseline = median(times["ref1053"])
    for name, values in times.items():
        print(json.dumps(dict(build=name, fresh_ms=values, median_ms=median(values),
                              projected_ms=REFERENCE_MS * median(values) / baseline)))


if __name__ == "__main__":
    if len(sys.argv) != 6:
        raise SystemExit("calibrate76.py LOADER STREAM REF1053 MASTER CANDIDATE")
    main(*map(Path.resolve, map(Path, sys.argv[1:])))
