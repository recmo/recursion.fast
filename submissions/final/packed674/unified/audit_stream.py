"""Cross-check a completed unified replay log with every signed file."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[3] / "harness"))
from rfh import signed

STEP = re.compile(r"^(timed|secure) (\d+) ready=[\d.]+s step=[\d.]+s file=(\d+) "
                  r"pi=(\d+) queries=(\d+) sha256=([0-9a-f]{64})$", re.M)
TOTAL = re.compile(r"^(timed|secure) total=([\d.]+)s stats (.+)$", re.M)


def audit(stream, log, kind):
    text = log.read_text()
    n = len((stream / "statements").read_bytes())
    if n % 32 or not 4 <= n // 32 <= 16:
        raise ValueError("unexpected statement file")
    n //= 32
    records = STEP.findall(text)
    order = [(m, str(i)) for m in ("timed", "secure") for i in range(1, n+1)]
    if [r[:2] for r in records] != order:
        raise ValueError("incomplete or out-of-order replay")
    totals = TOTAL.findall(text)
    if [r[0] for r in totals] != ["timed", "secure"]:
        raise ValueError("missing or duplicate service totals")
    count = 2*n - (2 if kind == "intermediate" else 1)
    for mode, _, values in totals:
        stats = dict(pair.split("=") for pair in values.split())
        for key, value in dict(signatures=count, replays=count if mode == "secure" else 0,
                               refusals=0, mismatches=0, live=0).items():
            if int(stats[key]) != value:
                raise ValueError(f"{mode} service {key} mismatch")
    qv = json.loads((HERE.parents[1] / "claim.json").read_text())["qV"]
    checkpoint = n if kind == "checkpoint" else n-1
    for i in range(1, n+1):
        data = (stream / f"proof-{i}.bin").read_bytes()
        p = signed.parse(data)
        if p is None or p.idx != (2*i-2 if i < n else count-1):
            raise ValueError(f"step {i} file or signature index")
        if len(p.pi) > 2**20 or len(data) > 2**26 or len(p.trace) > qv or any(
                len(q) > 2**20 for q, _ in p.trace):
            raise ValueError(f"step {i} size or trace cap")
        digest = hashlib.sha256(data).hexdigest()
        fields = (str(len(data)), str(len(p.pi)), str(len(p.trace)), digest)
        if records[i-1][2:] != fields or records[i-1+n][2:] != fields:
            raise ValueError(f"step {i} differs from timed or secure record")
        if i == checkpoint and (len(p.pi) != 609160 or p.trace):
            raise ValueError("wrong checkpoint shape")
    if kind == "intermediate" and (p.pi[:8] != b"SUniWH02" or len(p.trace) != 1585):
        raise ValueError("unexpected intermediate proof")
    if kind == "terminal" and (p.pi[:1] != b"S" or p.pi[7:8] != bytes([3])):
        raise ValueError("unexpected terminal proof")
    return dict(kind=kind, steps=n, signatures=count, replays=count, timed_s=totals[0][1],
                secure_s=totals[1][1], final_pi=len(p.pi), final_sha256=digest)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stream", type=Path)
    parser.add_argument("log", type=Path)
    parser.add_argument("--kind", choices=("checkpoint", "intermediate", "terminal"), default="terminal")
    print(json.dumps(audit(**vars(parser.parse_args()))))
