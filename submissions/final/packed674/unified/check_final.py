"""Local acceptance and size checks for a completed replay. Times are unofficial."""
import argparse
import csv
import hashlib
import json
import os
from pathlib import Path
import statistics
import subprocess
import sys
import tempfile
import time

sys.path.insert(0, str(Path("harness").resolve()))
from rfh import checks, digest, signed


def warmed_run(command, lines):
    """Include process launch and the warm-up response in the local startup measurement."""
    start = time.monotonic()
    elapsed = []
    with subprocess.Popen(command, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                          env=dict(os.environ, LEAN_NUM_THREADS="1")) as proc:
        try:
            results, why = checks.serve(proc, lines, start + 600,
                                        after_first=lambda: elapsed.append(time.monotonic() - start))
        finally:
            if proc.poll() is None:
                proc.kill()
    if not elapsed:
        raise RuntimeError(f"badge did not answer the warm-up request: {why}")
    return results, why, elapsed[0]


def check(run, oracle, stream, loader, steps, baseline):
    record = json.loads((run / "certificate.json").read_text())
    if record["status"] != "ok" or record["reasons"] or record["provisional_reasons"]:
        raise ValueError("certificate did not pass")
    badge = run / "work/badge/verify"
    with badge.open("rb") as f:
        if hashlib.file_digest(f, "sha256").hexdigest() != record["badge_sha256"]["verify"]:
            raise ValueError("badge digest mismatch")
    check_badge(badge, oracle, stream, loader, steps, baseline, record["claim"]["qV"])


def check_badge(badge, oracle, stream, loader, steps, baseline, qv):
    command = ([loader] if loader else []) + [badge, "--serve"]
    vk = (stream / "vk.hex").read_text().strip()
    inputs = [stream / f"leaf-{i}.bin" for i in range(1, steps+1)]
    statements, _ = digest.stream_statements(digest.leaf_digests(inputs, oracle, 2))
    assert b"".join(statements) == (stream / "statements").read_bytes()
    path = (stream / f"proof-{steps}.bin").resolve()
    data = path.read_bytes()
    proof = signed.parse(data)
    assert proof and proof.idx == 2*steps-2+int(baseline)
    assert proof.pi[0:1] == b"S" and proof.pi[7:8] == b"\x03"
    assert len(proof.trace) <= qv and len(proof.pi) <= 1<<20
    print(f"proof={len(proof.pi)} file={len(data)} queries={len(proof.trace)}")
    times = []
    os.sched_setaffinity(0, {checks.pinned_core()})
    with tempfile.TemporaryDirectory() as tmp:
        warm = Path(tmp) / "warm.bin"
        warm.write_bytes(checks.warm_file())
        def flipped(offset):
            changed = bytearray(data)
            changed[offset] ^= 1
            return bytes(changed)

        mutations = {
            "changed-opening": flipped(8 + len(proof.pi) - 1),
            "changed-signature": flipped(-signed.SIG_BYTES + 8),
            "changed-auth-path": flipped(-1),
            "truncated-file": data[:-1],
            "trailing-byte": data + b"\0",
            "oversized-length": b"\xff" * 8 + data[8:],
        }
        if proof.trace:
            mutations["changed-answer"] = flipped(24 + len(proof.pi) + len(proof.trace[0][0]))
        for name, body in mutations.items():
            (Path(tmp) / name).write_bytes(body)
        for i in range(4):
            lines = [f"{os.urandom(32).hex()} {os.urandom(32).hex()} {warm}",
                     f"{vk} {statements[-1].hex()} {path}"]
            expected = [False, True]
            if i == 3:
                canaries = checks.canaries(statements[-1], [("first-child", statements[-2])])
                assert len(canaries) == 2
                lines = lines[:1] + [f"{vk} {stmt.hex()} {path}" for _, stmt in canaries]
                lines.extend(f"{vk} {statements[-1].hex()} {Path(tmp) / name}" for name in mutations)
                expected = [False] * len(lines)
            results, why, startup = warmed_run(command, lines)
            print(f"process {i+1} startup through warm-up {startup:.6f} s")
            if why or [row[0] for row in results] != expected:
                raise RuntimeError(f"badge check failed {why} {results}")
            if i < 3:
                times.append(results[1][1])
    with (Path(__file__).resolve().parents[1] / "ratios.csv").open() as f:
        ratio = float(next(r for r in csv.DictReader(f) if r["component"] == "verifier")["recommended"])
    print("Rejected", [name for name, _ in canaries] + list(mutations))
    print(f"sha256={hashlib.sha256(data).hexdigest()} projected_ms={statistics.median(times)*ratio/1e6:.6f}")
    print(f"local runs (ns) {times}, median {statistics.median(times)}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("run", "oracle", "stream"):
        parser.add_argument(name, type=Path)
    parser.add_argument("--loader", type=Path)
    parser.add_argument("--steps", type=int, default=16, choices=range(3,17))
    parser.add_argument("--baseline", action="store_true", help="use the original joint signature count")
    if not __debug__:
        parser.error("this checker requires assertions")
    check(**vars(parser.parse_args()))
