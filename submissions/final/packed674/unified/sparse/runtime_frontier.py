"""Price the 17/11/9 search policy against a completed timed and secure replay."""
import argparse
import csv
import json
import re
from math import fsum
from pathlib import Path

from adaptive_stage import ELEVEN_LIMITS
from audit_paths import audit, check, signed
from eleven_domain import NEW, SCHEDULE
from nine_adaptive import Layer, optimize
from nine_pmf import BATCH, counts, work_law

TICKETS = tuple(t / (1 << 64) for t in NEW)
CHUNK = 128 * BATCH


def overrun(row, capacity, tickets=TICKETS):
    """Probability of exceeding capacity in trials, charging full batches."""
    remaining = capacity - row["base"]
    if remaining < 0:
        return 1.
    return fsum(mass * work_law((0,) * len(tickets[i:]), tickets=tickets[i:])[1](remaining)
                for i, mass in enumerate(row["missing"]))


def fit(log, seconds):
    trials = re.findall(r"^L([012]) search (\d+) trials,", log, re.M)
    spans = re.findall(r"^L([012]) search\+open ([\d.]+)(s|ms|µs|ns) payload", log, re.M)
    if [x[0] for x in trials] != list("012") or [x[0] for x in spans] != list("012"):
        raise ValueError("expected three ordered search measurements")
    scale = {"s": 1., "ms": 1e-3, "µs": 1e-6, "ns": 1e-9}
    elapsed = fsum(float(t)*scale[unit] for _, t, unit in spans)
    if not 0 < elapsed <= seconds:
        raise ValueError("invalid search duration")
    return seconds-elapsed, elapsed/sum(int(t) for _, t in trials)


def calibration(stream, actual, tight=False, width=False):
    source = stream.with_suffix(".log")
    n = audit(stream, source, "terminal")["steps"]
    modes = ("timed", "secure")
    logs = [(stream/f"{mode}-{n}.log").read_text() for mode in modes]
    check(signed.parse((stream/f"proof-{n}.bin").read_bytes()), logs, False, chunks=actual, eleven=not (tight or width), tight=tight, width=width)
    with (Path(__file__).resolve().parents[2]/"ratios.csv").open() as f:
        ratios = {r["component"]: r for r in csv.DictReader(f)}
    for mode, log in zip(modes, logs, strict=True):
        sec, = re.findall(rf"^{mode} {n} ready=[\d.]+s step=([\d.]+)s ", source.read_text(), re.M)
        r = ratios[mode+"_final"]
        yield mode, *fit(log, float(sec)), float(r["recommended"]), float(r["cap"])


def forecast(row, fixed, unit, ratio, cap, *, tickets=TICKETS):
    fields = ("trials", "p95", "p99", "p999")
    return dict(local_mean=fixed+unit*row["trials"],
                projected={k: ratio*(fixed+unit*row[k]) for k in fields},
                cap_probability=overrun(row, (cap/ratio-fixed)/unit, tickets))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stream", type=Path)
    parser.add_argument("cache", type=Path)
    parser.add_argument("--actual", type=int, default=223)
    parser.add_argument("--chunks", type=int, nargs="+", default=[0, 128, 192, 223, 238, 253, 268])
    forecast_profile = parser.add_mutually_exclusive_group()
    forecast_profile.add_argument("--width", action="store_true")
    forecast_profile.add_argument("--tight", action="store_true", help="forecast the 132000-agreement policy")
    source_profile = parser.add_mutually_exclusive_group()
    source_profile.add_argument("--width-stream", action="store_true")
    source_profile.add_argument("--tight-stream", action="store_true", help="calibration stream uses the tightened bound")
    args = parser.parse_args()
    times = list(calibration(args.stream, args.actual, args.tight_stream, args.width_stream))
    print(json.dumps(dict(calibration=times)))
    tickets, limits = TICKETS, ELEVEN_LIMITS
    if args.tight or args.width:
        from tight_l0 import profile
        spec = profile(args.width)
        tickets = tuple(t / (1 << 64) for t in spec.NEW)
        limits = spec.LIMITS
    layers = [Layer(h, t, CHUNK) for h, t in zip(counts(args.cache, schedule=SCHEDULE), tickets, strict=True)]
    policy = json.loads(limits.read_text())
    for k in args.chunks:
        if not 0 <= k <= 511:
            parser.error("chunk count outside staged table")
        row, _ = optimize(layers, k, 1000, policy=policy+[None], fixed=19520)
        print(json.dumps(dict(chunks=k, **row, **{m: forecast(row, *p, tickets=tickets) for m, *p in times})), flush=True)
