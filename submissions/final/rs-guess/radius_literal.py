"""Generate closed row witnesses for the endpoint checker.

Lean checks the record against the original ordered leaf before using it.
The two slot contributions are retained separately, including zero prices.
"""

import gzip
import json
from functools import lru_cache
from pathlib import Path

from radius_arithmetic import U, log, up
from radius_collect import P, SCALE, centered
from radius_lift import chord
from radius_moments import minorants
from radius_profile import RECOVERED
from radius_shortening import cases_for
from radius_witness import constructor, seq


@lru_cache(None)
def leaves(layer, params=RECOVERED):
    def visit(node, cuts):
        if len(node) == 2:
            yield lo, hi, cuts, *node
            return
        i, v, left, right = node
        yield from visit(left, cuts + [(i, v, True)])
        yield from visit(right, cuts + [(i, v, False)])

    path = Path(__file__).with_name(f"radius_{params.name}{layer}.jsonl.gz")
    result = []
    with gzip.open(path) as src:
        for lo, hi, tree in map(json.loads, src):
            result.extend(visit(tree, []))
    return result


@lru_cache(None)
def parameters(layer):
    k, n, e = ((24838, 12582912, 50), (1556, 6029312, 71))[layer]
    m = RECOVERED.marks[layer]
    return k, m, n, e, cases_for(layer), minorants(k, m, 2*e).tolist()


def _chain(tag, items):
    """Fold a list into the corresponding certified constructors."""
    s = tag + "n"
    for args in reversed(items):
        s = f"({tag}c {' '.join(map(str, args))} {s})"
    return s


def _side(slope, squares):
    return f"(sd {max(0, slope)} {max(0, -slope)} {_chain('t', squares)})"


def _corrections(pairs):
    return _chain("c", pairs)


def data(layer, i, params=RECOVERED):
    """Emit the ChurchData record for the ith leaf in band order."""
    k, m, n, e, cases, quads = parameters(layer)
    lo, hi, cuts, dual, trials = leaves(layer, params)[i]
    collision = ((14000000, 9000000) if cuts[0][2] else (295000, 524288))[layer]
    constant = 0
    rows = {}
    order = []
    for weight, t, width, groups in trials:
        weight *= SCALE
        den = U*(t-1)*k
        field = log(1 << 64, k+width)
        rank = -log(width, 1 << 64)
        first = rank-field
        theta = (log(1 << 64, width)-15*U)//49
        empty = 10**15
        start = 1
        for r, mass, *_ in groups:
            empty -= mass*r*(2*start+r-1)//2
            start += r

        suffix = 0
        priced = []
        high = max_beta = max_second = 0
        low = 10**25
        for r, mass, rate, two, one, cap, loss in reversed(groups):
            miss = log(10**8-rate, 10**8)
            beta = min(cap, chord(k, m-k, -log(10**8-rate, rate), theta, cases, True, loss))
            second = field + log(rate, 10**8-rate) - beta - up(loss*U, k)
            base = field + log(mass, empty) + suffix + (r-1)*miss
            high = max(high, base-(r-1)*miss)
            low = min(low, base)
            max_beta = max(max_beta, beta)
            max_second = max(max_second, second)
            suffix += r*miss
            priced.append((r, miss, (one, base, first), (two, beta-base, second)))
        charge = max(0, high, high-low+max_beta)+max_second+first
        fee = n*log(empty, 10**15) - (rank*k+7*U)*(t-1) - 280*U
        fee -= up(charge*m*t*(t-1)//2, collision)
        constant += weight*fee//den
        start = 1
        for r, miss, *sides in reversed(priced):
            key = start, r
            order.append(key)
            row = rows.setdefault(key, [0, 0, 0, [], []])
            row[0] += (-weight*m*miss)//den
            for j, ((d, z, plus, minus), linear, price) in enumerate(sides):
                clip = quads[-d-1] if d < 0 else (0, 0, 0)
                c, b, h, v = centered(10*d, 10*z, *clip, k, m, e)
                q = den*v
                coeff = weight*m*price
                constant += coeff*r*c//q
                row[1+j] += weight*m*(linear*v+price*b)//q
                row[3+j].append((up(coeff*h, q), up(coeff*r*h, q),
                                            z, _corrections(plus), _corrections(minus)))
            start += r

    records = []
    # foldr put appends a previously unseen key and prepends its earlier terms.
    for key in dict.fromkeys(reversed(order)):
        diff, a, b, xs, ys = rows[key]
        constant += (max(0, a)+max(0, b))*key[1]
        records.append((*key, max(0, diff), max(0, -diff),
                                   _side(a, xs), _side(b, ys)))
    cs = seq(constructor(index, threshold, str(low).lower()) for index, threshold, low in cuts)
    return constructor(_chain("r", records), constant*10**26, seq(map(str, dual)), cs, lo, hi)
