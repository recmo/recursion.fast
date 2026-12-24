"""Estimate Yukon timings from local measurements with the packed prover calibration."""
import argparse
import csv
from decimal import Decimal
import json
from pathlib import Path
import re
import statistics

with Path(__file__).with_name("ratios.csv").open() as source:
    ratios = {r["component"]: r for r in csv.DictReader(source)}


def stream_times(log, steps):
    rows = {}
    for mode, step, elapsed in re.findall(r"^(timed|secure) (\d+) ready=[\d.]+s step=([\d.]+)s(?: |$)", log, re.M):
        key = mode, int(step)
        if key in rows or not 1 <= key[1] <= steps:
            raise ValueError(f"duplicate or out-of-range request {key}")
        rows[key] = Decimal(elapsed)
    for (mode, step), elapsed in rows.items():
        phase = "final" if step == steps else "intermediate"
        yield f"{mode}_{phase}", elapsed, f"step {step}"
    for mode, total in re.findall(r"^(timed|secure) total=([\d.]+)s(?: |$)", log, re.M):
        if steps == 16 and all((mode, i) in rows for i in range(1,17)):
            yield f"{mode}_total", Decimal(total), "16 steps"


def report(key, local, label=""):
    r = ratios[key]
    factor = Decimal(r["recommended"])
    projected = local * factor
    unit = r["unit"]
    margin = ""
    if r["cap"]:
        cap = Decimal(r["cap"])
        margin = f"  margin {cap-projected:+.3f} {unit}  local limit {cap/factor:.3f} {unit}"
    print(f"{key:21} {label:8} {local} {unit} × {factor} = {projected:.3f} {unit}{margin}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--certificate", type=Path)
    parser.add_argument("--replay", type=Path)
    parser.add_argument("--steps", type=int, choices=range(3,17), default=16)
    parser.add_argument("--verifier-ms", type=Decimal, nargs="+")
    args = parser.parse_args()
    if args.certificate:
        record = json.loads(args.certificate.read_text(), parse_float=Decimal)
        for key, field in [("build","build_s"),("kernel","comparator_s"),("gate","gate_s"),("badge","badge_s")]:
            report(key, record[field])
    if args.verifier_ms:
        report("verifier", statistics.median(args.verifier_ms))
    if args.replay:
        print("Whole-step factors use one #1053 draw. Use sparse/headroom.py for secure search variance.")
        for row in stream_times(args.replay.read_text(), args.steps):
            report(*row)
    if not any((args.certificate,args.replay,args.verifier_ms)):
        for key, r in ratios.items():
            report(key, Decimal(1))
