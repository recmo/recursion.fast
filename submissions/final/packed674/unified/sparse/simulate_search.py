"""Independently simulate the staged shared-budget policy on actual 40-bit draws."""
import argparse
import json
from math import ceil, log1p
from pathlib import Path
from random import Random
from statistics import mean, stdev

from adaptive_stage import LIMITS
from nine_pmf import BATCH, FIXED, SCHEDULE, TICKETS, model

CHUNK = 128 * BATCH


def samples(chunks, count, seed, eleven=False, tight=False, width=False):
    if not 0 <= chunks <= 511 or count < 2:
        raise ValueError("invalid chunks or sample count")
    schedule, tickets, fixed, limits = SCHEDULE, TICKETS, FIXED, LIMITS
    if eleven or tight or width:
        if width:
            from width_l0 import SCHEDULE as schedule, NEW, LIMITS as limits
        elif tight:
            from tight_l0 import SCHEDULE as schedule, NEW, LIMITS as limits
        else:
            from eleven_domain import SCHEDULE as schedule, NEW
            from adaptive_stage import ELEVEN_LIMITS as limits
        tickets = tuple(t/model.DEN for t in NEW)
        fixed -= model.WIDTH[1]
    cuts = json.loads(limits.read_text())
    layers = [(n, q, log1p(-p), model.path_functions(i, n)[0])
              for i, ((n, _, _, q), p) in enumerate(zip(schedule, tickets, strict=True))]
    rng = Random(seed)
    for _ in range(count):
        left = chunks
        size = fixed
        work = 0
        for i, (n, q, logmiss, cost) in enumerate(layers):
            # Skip runs of rejected tickets. Draw raw words independently of ticket success.
            def gap():
                return int(log1p(-rng.random()) / logmiss) + 1

            def opening():
                return cost([rng.getrandbits(40)*n >> 40 for _ in range(q)])

            next_hit = gap()
            best = None
            spent = 0
            while left:
                left -= 1
                spent += CHUNK
                while next_hit <= spent:
                    path = opening()
                    best = path if best is None else min(best, path)
                    next_hit += gap()
                if i < 2 and best is not None and best <= cuts[i][left]:
                    break
            if best is None:
                # The first eligible draw after exhaustion, charged through its whole batch.
                best = opening()
                spent = ((next_hit+BATCH-1)//BATCH)*BATCH
            work += spent
            size += best
        yield size, work


def describe(xs):
    xs = sorted(xs)
    return dict(mean=mean(xs), se=stdev(xs)/len(xs)**.5,
                **{name:xs[ceil(p*len(xs))-1] for name,p in
                   (("median",.5),("p95",.95),("p99",.99),("p999",.999))})


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("chunks", type=int)
    parser.add_argument("--count", type=int, default=100000)
    parser.add_argument("--seed", type=int, default=67430)
    profiles = parser.add_mutually_exclusive_group()
    profiles.add_argument("--eleven", action="store_true")
    profiles.add_argument("--tight", action="store_true")
    profiles.add_argument("--width", action="store_true")
    args = parser.parse_args()
    sizes, work = zip(*samples(args.chunks, args.count, args.seed, args.eleven, args.tight, args.width))
    print(json.dumps(dict(**vars(args), size=describe(sizes), work=describe(work),
                          overflow=sum(x >= 40960 for x in sizes),
                          fallback=sum(x > args.chunks*CHUNK for x in work))))
