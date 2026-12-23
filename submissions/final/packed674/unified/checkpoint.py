"""Independent contract-word decoder and signed checkpoint acceptance test."""
from pathlib import Path
import argparse
import hashlib
import json
import os
import struct
import subprocess
import sys
import tempfile
import time

sys.path.insert(0, str(Path(__file__).resolve().parents[4] / "harness"))
from rfh import checks, digest, signed


class Reader:
    def __init__(self, data):
        self.data = data
        self.i = 0

    def take(self, n):
        if n > len(self.data) - self.i:
            raise ValueError("truncated witness")
        self.i += n
        return self.data[self.i-n:self.i]

    def word(self):
        return struct.unpack("<Q", self.take(8))[0]

    def string(self):
        n = self.word()
        if n > 1 << 20:
            raise ValueError("oversized checkpoint field")
        value = self.take(n)
        if any(self.take(-n % 8)):
            raise ValueError("nonzero word padding")
        return value

    def child(self):
        pi = self.string()
        m = self.word()
        if m > 16384:
            raise ValueError("too many queries")
        trace = [(self.string(), self.take(32)) for _ in range(m)]
        return signed.Signed(pi, trace, self.word(),
                             [self.take(32) for _ in range(signed.LEN)],
                             [self.take(32) for _ in range(signed.HEIGHT)])


def decode(pi):
    r = Reader(pi)
    if len(pi) > 1 << 20 or r.word() != 1:
        raise ValueError("not a node checkpoint")
    c, d = r.take(32), r.take(32)
    pc, pd = r.child(), r.child()
    if r.i != len(pi):
        raise ValueError("trailing bytes")
    return c, d, pc, pd


def check(run, oracle, stream, loader, step):
    record = json.loads((run / "certificate.json").read_text())
    badge = run / "work/badge/verify"
    if record["status"] != "ok" or record["reasons"] or record["provisional_reasons"]:
        raise ValueError("uncertified verifier")
    with badge.open("rb") as f:
        if hashlib.file_digest(f, "sha256").hexdigest() != record["badge_sha256"]["verify"]:
            raise ValueError("badge hash mismatch")
    path = (stream / f"proof-{step}.bin").resolve()
    prev = (stream / f"proof-{step-1}.bin").resolve()
    data = path.read_bytes()
    outer = signed.parse(data)
    if not outer or outer.trace or outer.idx != 2 * (step-1):
        raise ValueError("unexpected signature or trace")
    c, d, pc, pd = decode(outer.pi)
    leaves = digest.leaf_digests([stream / f"leaf-{i}.bin" for i in range(1, step+1)], oracle, 2)
    statements, _ = digest.stream_statements(leaves)
    a = statements[-1]
    assert c == statements[-2] and d == leaves[-1] and digest.node_stmt(c, d) == a
    assert b"".join(statements) == (stream / "statements").read_bytes()[:32*step]
    assert prev.read_bytes() == pc.encode() and pc.idx + 1 == pd.idx == outer.idx - 1
    print(f"pC={len(pc.encode())} pD={len(pd.encode())} pi={len(outer.pi)} "
          f"signed={len(data)} words={len(outer.pi)//8} margin={(1<<20)-len(outer.pi)}", flush=True)
    vk = (stream / "vk.hex").read_text().strip()
    os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        leaf = tmp / "D.bin"
        leaf.write_bytes(pd.encode())
        bad = tmp / "changed.bin"
        damaged = bytearray(data)
        damaged[8 + len(outer.pi) - 1] ^= 1
        bad.write_bytes(damaged)
        tests = [(c, prev, True), (d, leaf, True), (a, path, True),
                 (d, path, False), (a, bad, False)]
        lines = [f"{vk} {stmt.hex()} {p}" for stmt, p, _ in tests]
        cmd = ([loader] if loader else []) + [badge, "--serve"]
        with subprocess.Popen(cmd, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                              env=dict(os.environ, LEAN_NUM_THREADS="1")) as proc:
            results, why = checks.serve(proc, lines, time.monotonic() + 180)
            if why or [row[0] for row in results] != [ok for _, _, ok in tests]:
                raise RuntimeError(f"checkpoint acceptance failed {why} {results}")
        print(f"certified C,D,A,wrong-statement,changed-child {results}")


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    for name in ("run", "oracle", "stream"):
        ap.add_argument(name, type=Path)
    ap.add_argument("--loader", type=Path)
    ap.add_argument("--step", type=int, default=15, choices=range(3, 16))
    check(**vars(ap.parse_args()))
