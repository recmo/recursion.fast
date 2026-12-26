"""Measure paired terminal proofs from the same signed intermediate and oracle inputs."""
import argparse
import csv
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import statistics
import subprocess
import time

from opening_cost import fixed


def assess(binary, matrix, packet, output, key, width):
    output.mkdir()
    env = dict(os.environ, TERMINAL_THREADS="8", CHECK_PROJECTION=str(output / "projection.bin"))
    with (output / "run.log").open("w") as log:
        begin = time.monotonic()
        subprocess.run([binary, matrix, packet, output, key], check=True,
                       stdout=log, stderr=subprocess.STDOUT, env=env)
        elapsed = time.monotonic() - begin
    log = (output / "run.log").read_text()
    found = re.findall(r"L(\d) first nonce (\d+), (\d+) queries, (\d+) sibling bytes", log)
    if [m[0] for m in found] != ["0", "1", "2"]:
        raise ValueError(f"missing opening statistics in {output}")
    times = re.findall(r"L(\d) search\+open ([0-9.]+)(s|ms|µs|ns) payload", log)
    if [m[0] for m in times] != ["0", "1", "2"]:
        raise ValueError(f"missing nonce search times in {output}")
    units = {"s": 1, "ms": 1e-3, "µs": 1e-6, "ns": 1e-9}
    search = sum(float(m[1]) * units[m[2]] for m in times)
    paths = [int(m[3]) for m in found]
    size = (output / "inplace.bin").stat().st_size
    expected = fixed(width, 16 if width == 14 else 17, 97 if width == 14 else 128)
    if size != expected + sum(paths):
        raise ValueError(f"unexpected fixed payload in {output}")
    return dict(width=width, seconds=elapsed, size=size, l0=paths[0], l1=paths[1], l2=paths[2],
                trials=sum(int(m[2]) for m in found), search=search)


def build_flags(directory):
    fingerprints = directory / "target/release/.fingerprint"
    files = list(fingerprints.glob("unified_sparse_open-*/bin-unified_sparse_open.json"))
    if len(files) != 1:
        raise ValueError(f"expected a single release build in {directory}")
    flags = json.loads(files[0].read_text())["rustflags"]
    if not any(f"target-cpu=x86-64-{tier}" in flags for tier in ("v3", "v4")):
        raise ValueError(f"timing requires at least AVX2 in {directory}")
    return flags


def compare(args):
    flags = build_flags(args.short)
    if flags != build_flags(args.current):
        raise ValueError("the two binaries have different Rust compiler flags")
    print("Both binaries use", " ".join(flags), flush=True)
    if args.pairs < 1:
        raise ValueError("at least one pair required")
    args.out.mkdir()
    cases = {14: [], 11: []}
    with (args.out / "times.csv").open("w") as csvfile:
        writer = csv.DictWriter(csvfile, ["pair", "width", "seconds", "size", "l0", "l1", "l2", "trials", "search"])
        writer.writeheader()
        for i in range(args.start, args.start + args.pairs):
            key = hashlib.sha256(f"terminal-layout-comparison/{i}".encode()).hexdigest()
            for w in ([14, 11] if i % 2 == 0 else [11, 14]):
                binary = (args.short if w == 14 else args.current) / "target/release/unified_sparse_open"
                folder = args.out / f"pair-{i}-{w}"
                row = assess(binary, args.matrix, args.packet, folder, key, w)
                cases[w].append(row)
                writer.writerow(dict(pair=i, **row))
                csvfile.flush()
                print(f"Pair {i}, {w} columns, {row['seconds']:.3f} s, {row['size']} bytes", flush=True)
            for name in ["vk.bin", "statement.bin"]:
                if (args.out / f"pair-{i}-14" / name).read_bytes() != (args.out / f"pair-{i}-11" / name).read_bytes():
                    raise ValueError(f"different public inputs for pair {i}")
    def average(w, f):
        return statistics.fmean(f(row) for row in cases[w])
    for w in cases:
        print(f"{w} columns, mean {average(w, lambda r: r['seconds']):.3f} s, "
              f"{average(w, lambda r: r['size']):.1f} bytes, "
              f"{average(w, lambda r: r['search']):.3f} s in search and opening")
    delta = average(14, lambda r: r["size"]) - average(11, lambda r: r["size"])
    product = average(14, lambda r: r["seconds"] * r["size"]) - average(11, lambda r: r["seconds"] * r["size"])
    print(f"Mean product difference, 14 minus 11, for a common prefix of T seconds "
          f"is {product:.1f} + ({delta:.1f}) * T byte-seconds.")
    if delta:
        print(f"Break-even prefix time {-product / delta:.2f} s.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ["short", "current", "matrix", "packet", "out"]:
        parser.add_argument(name, type=Path)
    parser.add_argument("--pairs", type=int, default=3)
    parser.add_argument("--start", type=int, default=0, help="first deterministic oracle key index")
    with open("/tmp/rf674-native.lock", "a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        compare(parser.parse_args())
