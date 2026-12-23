"""Check both statement projections with one signed file in the compiled verifier."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile
import time

from checkpoint import checks, digest, signed


def inputs(stream, oracle):
    raw = (stream / "statements").read_bytes()
    n = len(raw) // 32
    if n < 4 or n > 16 or len(raw) != n * 32:
        raise ValueError("unexpected stream length")
    leaves = digest.leaf_digests([stream / f"leaf-{i}.bin" for i in range(1, n+1)], oracle, 2)
    statements, _ = digest.stream_statements(leaves)
    if b"".join(statements) != raw:
        raise ValueError("statement file disagrees with input data")
    a, b, f = statements[-2], leaves[-1], statements[-1]
    vk = (stream / "vk.hex").read_text().strip()
    path = (stream / f"proof-{n}.bin").resolve()
    data = path.read_bytes()
    j = signed.parse(data)
    if (not j or j.idx != 2*n-3 or len(j.pi) != 166408 or len(j.trace) != 1585
            or j.pi[:104] != b"SUniWH02" + a + b + bytes.fromhex(vk)):
        raise ValueError("unexpected intermediate packet, public input or key")
    if f in (a, b):
        raise ValueError("fixture does not provide a distinct nonmember")
    return vk, a, b, f, path, data


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stream", type=Path)
    parser.add_argument("oracle", type=Path)
    parser.add_argument("--loader", type=Path)
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument("--run", type=Path)
    source.add_argument("--development-badge", type=Path)
    args = parser.parse_args()
    badge = args.development_badge
    if args.run:
        record = json.loads((args.run / "certificate.json").read_text())
        badge = args.run / "work/badge/verify"
        if record["status"] != "ok" or record["reasons"] or record["provisional_reasons"]:
            raise ValueError("certificate did not pass")
        with badge.open("rb") as file:
            if hashlib.file_digest(file, "sha256").hexdigest() != record["badge_sha256"]["verify"]:
                raise ValueError("badge hash mismatch")
    print("certified badge" if args.run else "development badge", flush=True)
    vk, a, b, f, path, data = inputs(args.stream, args.oracle)
    os.sched_setaffinity(0, {checks.pinned_core()})
    with tempfile.TemporaryDirectory() as tmp:
        damaged = Path(tmp) / "changed.bin"
        altered = bytearray(data)
        altered[8 + 104] ^= 1
        damaged.write_bytes(altered)
        tests = [(a, path, True), (b, path, True), (f, path, False),
                 (a, damaged, False), (b, damaged, False)]
        lines = [f"{vk} {stmt.hex()} {p}" for stmt, p, _ in tests]
        command = ([args.loader] if args.loader else []) + [badge, "--serve"]
        with subprocess.Popen(command, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                              env=dict(os.environ, LEAN_NUM_THREADS="1")) as proc:
            try:
                results, why = checks.serve(proc, lines, time.monotonic()+1200)
            finally:
                if proc.poll() is None:
                    proc.kill()
        if why or [row[0] for row in results] != [ok for _, _, ok in tests]:
            raise RuntimeError(f"intermediate verification failed {why} {results}")
        print(f"Accepted J for A and B, rejected F and both changed arguments. {results}")


if __name__ == "__main__":
    main()
