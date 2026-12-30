"""Directed tail screen for the mandatory selector searches in RadiusPredict.md."""
import json
from pathlib import Path

import joint
import stopping

S = 1 << 128
BUDGET = 28_300_000


def unfinished(thresholds, budget, upper):
    """Probability that independent geometric waits sum to more than budget."""
    assert budget >= 0 and thresholds and all(0 < t <= joint.U for t in thresholds)
    n = len(thresholds)
    # State i is waiting for success i. Drop mass on the final success.
    matrix = [[0]*n for _ in range(n)]
    for i, t in enumerate(thresholds):
        success = t*(S//joint.U)
        matrix[i][i] = S-success
        if i+1 < n:
            matrix[i][i+1] = success
    rounding = S-1 if upper else 0
    v = [S]*n
    while budget:
        if budget & 1:
            v = [(sum(row[j]*v[j] for j in range(i,n))+rounding)//S
                 for i,row in enumerate(matrix)]
        budget //= 2
        if budget:
            matrix = [[(sum(row[k]*matrix[k][j] for k in range(i,j+1))+rounding)//S
                       if j>=i else 0 for j in range(n)] for i,row in enumerate(matrix)]
    return v[0]


def tail(ts):
    lo,hi = (unfinished(ts,BUDGET,up) for up in (False,True))
    assert 0 <= lo <= hi and hi-lo < S//10**18
    assert 100*hi <= S or 100*lo > S
    return hi


def ticket(layer):
    mass = (layer.agreement+20)*((joint.R+layer.n-1)//layer.n)
    return (1895 << (64+40*layer.draws-139))//mass**layer.draws


def screen(i, layers):
    trial = list(layers)
    trial[i] = layers[i]._replace(draws=layers[i].draws-1)
    ts = joint.wire_thresholds(trial)
    for j, layer in zip(stopping.TICKETS,trial,strict=True):
        ts[j] = ticket(layer)

    def evaluate(m):
        t = ticket(trial[i]._replace(agreement=m))
        # Clip only for the bisection endpoints outside the ticket range.
        if t==0:
            return S
        ts[stopping.TICKETS[i]] = min(joint.U,t)
        return tail(ts)

    lo,hi = 0,layers[i].agreement
    assert 100*evaluate(lo)<=S<100*evaluate(hi)
    while hi-lo>1:
        mid = (lo+hi)//2
        if 100*evaluate(mid)<=S:
            lo = mid
        else:
            hi = mid
    assert 0<ticket(trial[i]._replace(agreement=hi))<=ticket(trial[i]._replace(agreement=lo))<=joint.U
    print(i,trial[i].draws,lo,evaluate(lo)/S,evaluate(hi)/S,evaluate(layers[i].agreement)/S,flush=True)


if __name__ == '__main__':
    layers = []
    for layer,name in zip(stopping.LAYERS, ('predict','predict1','cut2'),strict=True):
        marks = json.loads(Path(__file__).with_name(f'radius_{name}.json').read_text())[0]
        layers.append(layer._replace(agreement=marks))
    for i in range(len(layers)):
        screen(i,layers)
