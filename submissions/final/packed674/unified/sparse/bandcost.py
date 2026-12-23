"""Reweight existing mixture witnesses after prune.py, before bundling.

The CSV holds the source band name, first and last covered band indices,
-H, B, then one nonnegative weight per existing trial.
A zero drops the term from the proposed mixture. Adjacent intervals may
share a witness. The proof still checks coverage from 0 to grid and the
original upper bound on the number of bands.
Each retained trial, fee, layer and grid precision remains unchanged.
RawBand.check still checks all cells and budgets via decide +kernel.

To find the weights, at each old cell midpoint and an extra uniform grid
write the residual (largest admissible right endpoint minus left endpoint)
as an affine numerator divided by the positive cell slope. Eliminate D
using the budget equality. Minimize the quadrature sum of width/residual
by damped Newton steps on the nonnegative weights, round to integers and
retain the cheapest successful interval cover by dynamic programming.
The search is offline. Only the resulting small table is needed to
reproduce the exact Lean witness. The 74 bands require 12,725 weighted
cell evaluations, down from 25,081 for 90 bands.
"""
import csv
from pathlib import Path
import re
import sys

from prune import G, S, pinned, weighted

HASHES = (
    "59b19c8a70ce0ca92460cf0807bf7ef2087da59f63ac1a663be802b42f193a81",
    "18e2b4e5989dce8589ba658159cfffe861c46d585ebeff0802b887a08fb1fd05",
    "fcbfcd72fd6a66b32ebc2bfee207c6c66ad38b6aceedfbddd6859f38d8a75259",
)


def reweight(line, layer, weights, low, high):
    n, d, m, N, _ = layer
    prefix, data = line.split("⟨", 1)
    entries = data.split(",", 5)[-1]
    head = entries.split("],[", 1)[0]
    trials = re.findall(r"⟨(test[^⟩]+)⟩", head)
    neg_h, b, *ws = weights
    if min(weights) < 0 or not any(ws):
        raise ValueError(f"invalid weights in {prefix}")
    terms = []
    active = []
    charge = 0
    for trial, w in zip(trials, ws, strict=True):
        if not w:
            continue
        name, fee, t, _, a, beta, v, cost = trial.split(",")
        charge += w * (int(cost) + 261*S)
        active.append(tuple(map(int, (t, w, a, beta, v))))
        terms.append(f"⟨{name},{fee},{t},{w},{a},{beta},{v},{cost}⟩")
    # Largest integer D allowed by RawBand.budget, with H = -neg_h.
    cap = (m*S*S*N - b*S*(d*N + m - d)) // N
    D = (cap + neg_h*(d+1)*S - charge) // n
    limit = 25081

    def cells(front, j, stop):
        ends = []
        slope = (S + (neg_h if front else 0)) * (S//G)
        while j < stop:
            total = sum(weighted(*term, j, front) for term in active)
            right = min(stop, (D + b*S*j*j//(G*G) + total) // slope)
            if right <= j or len(ends) >= limit:
                raise ValueError(f"grid coverage failed in {prefix} at {j}")
            ends.append(right)
            j = right
        return ends

    front = cells(True, int(low), G)
    rest = cells(False, 0, int(high))
    count = (len(front) + len(rest)) * len(active)
    return (f"{prefix}⟨{D},{-neg_h},{b},{low},{high},[{','.join(terms)}],{front},{rest}⟩\n",
            count)


def stage(root):
    with Path(__file__).with_suffix(".csv").open() as f:
        weights = {name: list(map(int, ws)) for name, *ws in csv.reader(f)}
    total = 0
    updates = {}
    for i, digest in enumerate(HASHES):
        path = Path(root) / "lean" / f"PackedBandLayer{i}.lean"
        lines = pinned(path, digest)
        layer = tuple(map(int, lines[5].split("⟨")[1].split("⟩")[0].split(",")))
        bands = [line for line in lines if line.startswith("def band")]
        bounds = [line.split("⟨")[1].split(",")[3:5] for line in bands]
        rows = []
        first = 0
        for j, line in enumerate(lines):
            if line.startswith("def band"):
                name = line.split()[1]
                if name not in weights:
                    lines[j] = ""
                    continue
                left, right, *values = weights.pop(name)
                if left != first or not left <= int(name.split("_")[1]) <= right:
                    raise ValueError(f"invalid interval for {name}")
                first = right + 1
                rows.append(name)
                lines[j], count = reweight(line, layer, values, bounds[left][0], bounds[right][1])
                total += count
            elif line.startswith(f"def rows{i} "):
                if first != len(bands):
                    raise ValueError(f"missing bands in {path}")
                lines[j] = f"def rows{i} := [{', '.join(rows)}]\n"
        updates[path] = "".join(lines)
    if weights or total != 12725:
        raise ValueError(f"unexpected grid size {total} or extra weights {list(weights)}")
    for path, text in updates.items():
        path.write_text(text)
    return total


if __name__ == "__main__":
    print(stage(sys.argv[1]))
