"""Price checked L0 profile candidates under the packed opening and load inequalities."""
import argparse
from pathlib import Path
from math import ceil, log2

from eleven_domain import NEW, SCHEDULE
from nine_adaptive import Layer, optimize
from nine_pmf import BATCH, counts, work_law
from schedule_screen import DEN, WIDTH, layer, ticket

PROFILES = [(139937, 65), (139937, 44), (135000, 57), (132000, 65), (130000, 65)]
DOMAIN = SCHEDULE[0][0]


def screen(agreements, q):
    limit = ticket(0, DOMAIN, agreements, q)
    tickets = (limit,) + NEW[1:]
    probabilities = tuple(t/DEN for t in tickets)
    mean, _, quantile = work_law((0, 0, 0), tickets=probabilities)
    fixed = 19520 + (q-17)*WIDTH[0]
    size = fixed + layer(0, DOMAIN, q) + sum(layer(i, n, k) for i, (n, _, _, k) in enumerate(SCHEDULE) if i)
    return limit, ceil(log2(140*DEN/limit)), float(size), mean, quantile(.99), probabilities


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cache', type=Path)
    parser.add_argument('--chunks', type=int, nargs='+', default=[223])
    args = parser.parse_args()
    paths = counts(args.cache, schedule=SCHEDULE)
    for m, bits in PROFILES:
        for q in (17, 16):
            t, field, size, mean, p99, probs = screen(m, q)
            print(f'{m=} {bits=} {q=} {t=} {field=} {size=:.2f} {mean=:.0f} {p99=}', flush=True)
            if q != 17:
                continue
            ls = [Layer(h, p, 128*BATCH) for h, p in zip(paths, probs, strict=True)]
            for k in args.chunks:
                row, _ = optimize(ls, k, 1000, fixed=19520)
                print(k, row, flush=True)


if __name__ == '__main__':
    main()
