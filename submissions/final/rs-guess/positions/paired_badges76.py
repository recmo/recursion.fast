"""Compare Gate-built verifiers on one signed AVX2 fixture, pinned to one CPU.

Run under taskset with LOADER STREAM OLD_BADGE [MIDDLE_BADGE] NEW_BADGE.
This measures warm checks for local attribution. Use calibrate76.py for
fresh first checks against master and the historical Yukon reference.
"""
import argparse
from contextlib import ExitStack, contextmanager
from itertools import combinations
import json
import os
from pathlib import Path
from statistics import median
import subprocess


def check(proc, request):
    proc.stdin.write(request)
    proc.stdin.flush()
    reply = proc.stdout.readline().split()
    if len(reply) < 2 or reply[0] != "accept":
        raise RuntimeError(f"badge did not accept the fixture: {reply!r}")
    return int(reply[1]) / 1e6


@contextmanager
def serve(loader, badge, request):
    with subprocess.Popen([loader, badge, "--serve"], stdin=subprocess.PIPE,
                          stdout=subprocess.PIPE, text=True,
                          env=dict(os.environ, LEAN_NUM_THREADS="1")) as proc:
        try:
            check(proc, request)
            yield proc
            proc.stdin.close()
            if proc.wait(timeout=30):
                raise RuntimeError(f"badge failed: {badge}")
        finally:
            if proc.poll() is None:
                proc.kill()


def compare(loader, stream, badges, cycles, rotate):
    vk = (stream / "vk.hex").read_text().strip()
    statement = (stream / "statement").read_text().strip()
    request = f"{vk} {statement} {stream / 'proof.bin'}\n"
    order = list(reversed(range(len(badges)))) if rotate else list(range(len(badges)))
    for _ in range(len(badges) if rotate else 1):
        times = [[] for _ in badges]
        with ExitStack() as stack:
            servers = {i: stack.enter_context(serve(loader, badges[i], request)) for i in order}
            for _ in range(cycles):
                for i in order + order[::-1]:
                    times[i].append(check(servers[i], request))
        pairs = []
        for a, b in combinations(range(len(badges)), 2):
            savings = [x - y for x, y in zip(times[a], times[b])]
            pairs.append(dict(before=a, after=b, saving_ms=median(savings),
                              faster=sum(t > 0 for t in savings)))
        print(json.dumps(dict(order=order, checks=2*cycles, medians_ms=list(map(median, times)),
                              pairs=pairs, times_ms=times)), flush=True)
        order = order[1:] + order[:1]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("loader", type=Path)
    parser.add_argument("stream", type=Path)
    parser.add_argument("badges", nargs="+", type=Path)
    parser.add_argument("--cycles", type=int, default=50)
    parser.add_argument("--rotate", action="store_true")
    args = parser.parse_args()
    if len(os.sched_getaffinity(0)) != 1:
        parser.error("pin the comparison to one CPU with taskset")
    if len(args.badges) < 2 or args.cycles < 1:
        parser.error("at least two badges and one cycle are required")
    compare(args.loader.resolve(), args.stream.resolve(), [p.resolve() for p in args.badges],
            args.cycles, args.rotate)
