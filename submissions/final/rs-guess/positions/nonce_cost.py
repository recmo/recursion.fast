"""Calibrate the recovered optional search. Prices are bytes per 2^20 trials."""
import json
from pathlib import Path
import sys
import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import stopping as s

# 17 ms/window * 34,000 bytes / 836 seconds, rounded to one decimal.
PRICE = 0.7
HORIZON = 26


def train(price, grades):
    return s.train(100000, 401, HORIZON, price, 0, 0, grades=grades)


def coupled(policies, grades, n, seed):
    """Same mandatory tickets and same optional minima per level and window."""
    rng = np.random.default_rng(seed)
    mandatory = np.zeros(n, dtype=np.int64)
    states = [(np.zeros_like(mandatory), np.zeros_like(mandatory)) for _ in policies]
    for i, ticket in enumerate(s.TICKETS):
        for t in s.TS[s.TICKETS[i-1]+1 if i else 0:ticket+1]:
            mandatory += rng.geometric(t/s.U, n)
        initial = s.draw(rng, i, n, grades)
        best = [initial.copy() for _ in policies]
        active = [np.arange(n) for _ in policies]
        for _ in range(HORIZON):
            for k, ((prefix, extra), policy) in enumerate(zip(states, policies)):
                base, values, flags = policy[i]
                ix = active[k]
                w = np.maximum(0, HORIZON-(mandatory[ix]+extra[ix])//s.WINDOW)
                p = np.clip((prefix[ix]+8)//16-base, 0, flags.shape[1]-1)
                v = np.minimum(np.searchsorted(values, (best[k][ix]+8)//16), len(values)-1)
                active[k] = ix[flags[w, p, v]]
            union = np.unique(np.concatenate(active))
            if not len(union):
                break
            hits = rng.binomial(s.WINDOW, s.TS[ticket]/s.U, len(union))
            window = np.full(n, 1 << 30)
            np.minimum.at(window, np.repeat(union, hits), s.draw(rng, i, hits.sum(), grades))
            for ix, b, (_, extra) in zip(active, best, states):
                extra[ix] += s.WINDOW
                b[ix] = np.minimum(b[ix], window[ix])
        for (prefix, _), b in zip(states, best):
            prefix += b
    return np.array([(prefix, extra//s.WINDOW) for prefix, extra in states])


def sweep(params):
    data = [json.loads(row) for row in Path(params).read_text().splitlines()]
    prices = [0, PRICE, 1.5, 3, 6]
    for offset in (1, 5):
        s.TS = data[offset]
        rows = data[offset+1:offset+4]
        s.LAYERS = [l._replace(n=r[0], draws=r[1]) for l, r in zip(s.LAYERS, rows)]
        grades = [r[4:] for r in rows]
        policies = [train(p, grades) for p in prices]
        results = np.concatenate([coupled(policies, grades, 1024, 71300+j)
                                  for j in range(32)], axis=2)
        for price, (paths, windows) in zip(prices, results):
            delta = paths-results[0,0]+PRICE*(windows-results[0,1])
            print(rows[0][1], price, 'paths', paths.mean(), 'optional windows', windows.mean(),
                  'changed paths', np.count_nonzero(paths != results[0,0]),
                  'delta byte equivalent', delta.mean(), 'SE', delta.std()/np.sqrt(len(delta)),
                  flush=True)


if __name__ == '__main__':
    sweep(sys.argv[1])
