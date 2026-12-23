"""Local acceptance and size checks for a completed replay. Times are unofficial."""
import argparse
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


def check(run, oracle, stream, loader, steps):
    record = json.loads((run / "certificate.json").read_text())
    if record["status"] != "ok" or record["reasons"] or record["provisional_reasons"]:
        raise ValueError("certificate did not pass")
    badge = run / "work/badge/verify"
    with badge.open("rb") as f:
        if hashlib.file_digest(f, "sha256").hexdigest() != record["badge_sha256"]["verify"]:
            raise ValueError("badge digest mismatch")
    command = ([loader] if loader else []) + [badge, "--serve"]
    vk = (stream / "vk.hex").read_text().strip()
    inputs = [stream / f"leaf-{i}.bin" for i in range(1, steps+1)]
    statements, _ = digest.stream_statements(digest.leaf_digests(inputs, oracle, 2))
    assert b"".join(statements) == (stream / "statements").read_bytes()
    path = (stream / f"proof-{steps}.bin").resolve()
    data = path.read_bytes()
    proof = signed.parse(data)
    assert proof and proof.idx == 2*steps-1
    assert proof.pi[0:1] == b"S" and proof.pi[7:8] == b"\x03"
    assert len(proof.trace) <= record["claim"]["qV"] and len(proof.pi) <= 1<<20
    print(f"proof={len(proof.pi)} file={len(data)} queries={len(proof.trace)}")
    times = []
    os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
    with tempfile.TemporaryDirectory() as tmp:
        warm = Path(tmp) / "warm.bin"
        warm.write_bytes(checks.warm_file())
        bad = Path(tmp) / "changed.bin"
        changed = bytearray(data)
        changed[8+len(proof.pi)-1] ^= 1
        bad.write_bytes(changed)
        for i in range(3):
            lines = [f"{os.urandom(32).hex()} {os.urandom(32).hex()} {warm}",
                     f"{vk} {statements[-1].hex()} {path}"]
            expected = [False, True]
            if i == 2:
                lines += [f"{vk} {statements[-2].hex()} {path}", f"{vk} {statements[-1].hex()} {bad}"]
                expected += [False, False]
            with subprocess.Popen(command, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                  env=dict(os.environ, LEAN_NUM_THREADS="1")) as proc:
                results, why = checks.serve(proc, lines, time.monotonic()+120)
                if why or [row[0] for row in results] != expected:
                    raise RuntimeError(f"badge check failed {why} {results}")
                times.append(results[1][1])
    print(f"local runs (ns) {times}, median {statistics.median(times)}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("run", "oracle", "stream"):
        parser.add_argument(name, type=Path)
    parser.add_argument("--loader", type=Path)
    parser.add_argument("--steps", type=int, default=16, choices=range(3,17))
    check(**vars(parser.parse_args()))
