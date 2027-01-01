"""Local Linux diagnostic for scheduling delays in fresh-process checks.

Run pinned to one core with the loader and alternating BADGE STREAM pairs.
The harness supplies the warm-up and wall times. Scheduler counters are
collected by the parent process, outside the two request intervals.
"""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time

sys.path.insert(0, str(Path(__file__).resolve().parents[4] / "harness"))
from rfh import checks


def memory_counters():
    # Host-wide observations from the local parent, outside badge timing.
    # Other processes may contribute to these deltas.
    keys = {"compact_stall", "compact_fail", "thp_fault_alloc",
            "thp_fault_fallback", "pgscan_direct", "pgsteal_direct"}
    try:
        lines = Path("/proc/vmstat").read_text().splitlines()
    except OSError:
        return {}
    return {key: int(n) for key, n in map(str.split, lines) if key in keys}


def check(loader, badge, stream, warm):
    vk = (stream / "vk.hex").read_text().strip()
    stmt = (stream / "statement").read_text().strip()
    stats = []

    def requests(pid):
        yield f"{os.urandom(32).hex()} {os.urandom(32).hex()} {warm}"
        stats.append(counters(pid))
        yield f"{vk} {stmt} {stream / 'proof.bin'}"
        stats.append(counters(pid))

    def counters(pid):
        # Lean's main thread initializes the badge. A worker runs the requests.
        tasks = (Path("/proc") / str(pid) / "task").glob("*/schedstat")
        threads = {f.parent.name: tuple(map(int, f.read_text().split())) for f in tasks}
        # Process totals include the Lean worker. Split after comm, which may contain spaces.
        fields = (Path("/proc") / str(pid) / "stat").read_text().rsplit(")", 1)[1].split()
        return threads, memory_counters(), tuple(int(fields[i-3]) for i in (10, 12, 14, 15))

    start = time.monotonic()
    with subprocess.Popen([loader, badge, "--serve"], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                          env=dict(os.environ, LEAN_NUM_THREADS="1")) as proc:
        try:
            rows, why = checks.serve(proc, requests(proc.pid), start + 120)
        finally:
            if proc.poll() is None:
                proc.kill()
    if why or [row[0] for row in rows] != [False, True]:
        raise RuntimeError((stream, why, rows))
    (before, mem0, first), (after, mem1, last) = stats
    vm = {k: mem1[k] - mem0[k] for k in mem0 if k in mem1}
    minor, major, user, system = (b-a for a, b in zip(first, last))
    tick_ms = 1000 / os.sysconf("SC_CLK_TCK")
    if not before or before.keys() != after.keys():
        raise RuntimeError("badge thread set changed during check")
    run, wait, slices = [sum(after[t][i] - before[t][i] for t in before) for i in range(3)]
    if not run:
        raise RuntimeError("no scheduled time recorded")
    return dict(stream=stream.name, wall_ms=rows[1][1] / 1e6, badge_ms=rows[1][3] / 1e6,
                running_ms=run / 1e6, runnable_wait_ms=wait / 1e6, slices=slices,
                minor_faults=minor, major_faults=major, tick_ms=tick_ms, host_vm=vm,
                user_ms=user * tick_ms, system_ms=system * tick_ms)


if __name__ == "__main__":
    loader, *args = map(Path.resolve, map(Path, sys.argv[1:]))
    if not args or len(args) % 2 or len(os.sched_getaffinity(0)) != 1:
        raise SystemExit("use taskset -c CORE python3 reader_schedule76.py LOADER BADGE STREAM [BADGE STREAM ...]")
    pairs = list(zip(args[::2], args[1::2]))
    with tempfile.TemporaryDirectory() as tmp:
        warm = Path(tmp) / "warm"
        warm.write_bytes(checks.warm_file())
        for batch in (pairs, reversed(pairs), pairs):
            for badge, stream in batch:
                print(json.dumps(check(loader, badge, stream, warm)), flush=True)
