"""Optional LP search. Only the exact checker is needed to verify the output."""
import json
import numpy as np
from scipy.optimize import linprog
import check as c
from math import comb
from check import G, S, n, k, d, profiles

bands = c.read()
trials = [t for band in bands for t in band[-1]]


def fit(lo, hi, m, N, loss, fourth_bit=True, *, width=None):
    p = np.r_[np.linspace(0,hi/G,250),np.linspace(lo/G,1,250),np.geomspace(1e-6,hi/G,100)]
    pre = np.zeros_like(p,dtype=bool)
    pre[250:500] = True
    extra = np.geomspace(max(lo/G,1e-8),1,350)
    p = np.r_[p,extra,np.linspace(0,hi/G,650)]
    pre = np.r_[pre,np.ones(350,dtype=bool),np.zeros(650,dtype=bool)]
    cols = [np.ones_like(p),pre*p,p*p]
    costs = [1,k/n,(d+(m-d)/N)/n]
    if width is not None:
        cols.append(pre)
        costs.append(width/n)
    for t,_,a,b,v,K,lx,lu in trials:
        y = 1-p
        p0,p1,p2 = y**t,t*p*y**(t-1),comb(t,2)*p*p*y**(t-2)
        pair = v/S*(1-p0-p1) + 1.5*(1-p0-p1-p2)
        if fourth_bit:
            pair += 1-p0-p1-p2-comb(t,3)*p**3*y**(t-3)
        star = a/S*(t*p-p1-2*p2) + b/S*(1-p0-p1-p2) + v/S*p2
        cols.append(np.where(pre,np.maximum(pair,star),pair))
        costs.append(((262 if width is None else 264)-lu/S*n-lx/S*(t-1)*k+K/S*(t*k*loss+m*comb(t,2)/N))/n)
    res = linprog(costs,-np.array(cols).T,-p,bounds=[(None,None),(None,0)]+[(0,None)]*(len(cols)-2))
    assert res.success
    if width is not None:
        return res.fun*n, [round(res.x[i]*S) for i in (1,2,3)] + [lo, hi,
                [[i,round(w*S)] for i,w in enumerate(res.x[4:]) if w>0]]
    return res.fun*n, [round(res.x[1]*S),round(res.x[2]*S),lo,hi,
                       [[i,round(w*S)] for i,w in enumerate(res.x[3:]) if w>0]]


def search(bits, *, coarse=False, fourth_bit=True):
    m, power, e = profiles[bits]
    loss = ((e+999)//1000)/1000 if coarse else e/1000000
    r = (n*k + m - 1)//m
    retained = (2**bits + 1)*k**(power+1)//r**(power+1)

    def solve(lo, hi):
        return fit(lo, hi, m, retained, loss, fourth_bit)

    out = [solve(l,h) for _,_,l,h,_ in bands]
    while len(out) < 64:
        worst = max(out)
        out.remove(worst)
        _, _, lo, hi, _ = worst[1]
        mid = (lo + hi)//2
        out.extend([solve(lo, mid), solve(mid, hi)])
    print(f"{bits} bits, {loss=}, {fourth_bit=}, peak sampled cost {max(out)[0]:.2f}", flush=True)
    return sorted([row for _,row in out], key=lambda row: row[2])


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", help="Write candidate weights to this file")
    parser.add_argument("--compare", action="store_true",
                        help="Also refit the 65-bit profile with each improvement disabled in turn")
    args = parser.parse_args()
    if args.compare:
        search(65, coarse=True, fourth_bit=False)
        search(65, fourth_bit=False)
    weights = {bits: search(bits) for bits in profiles}
    if args.output:
        with open(args.output, "w") as f:
            json.dump(weights, f)
