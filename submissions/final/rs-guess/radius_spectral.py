"""Directed checks for RadiusSpectral.md, RadiusConcentration.md, RadiusVariation.md, RadiusPrices.md, RadiusSequential.md, RadiusForcedPairs.md, RadiusClosure.md, RadiusHinge.md, RadiusStride.md, RadiusSlopes.md and RadiusMoments.md. Run with assertions enabled."""
import argparse
import gzip
import json
from math import comb
from pathlib import Path
import numpy as np

from radius_blend import D, S, U, log, site, up

concentration = variation = prices = sequential = moments = forced = stride = closure = hinge = False
slopes = None
if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument('--concentration', action='store_true')
    modes.add_argument('--variation', action='store_true')
    modes.add_argument('--prices', action='store_true')
    modes.add_argument('--sequential', action='store_true')
    modes.add_argument('--moments', action='store_true')
    modes.add_argument('--hinge', action='store_true')
    modes.add_argument('--closure', action='store_true')
    modes.add_argument('--forced', action='store_true')
    modes.add_argument('--stride', action='store_true')
    modes.add_argument("--slopes", type=int, choices=(0, 1))
    args = parser.parse_args()
    slopes = args.slopes
    stride = args.stride or slopes is not None
    hinge = args.hinge
    closure = args.closure or hinge
    forced = args.forced or stride or closure
    moments = args.moments or forced
    sequential = args.sequential or moments
    prices = args.prices or sequential
    variation = args.variation
    concentration = variation or args.concentration

PRICE_MARKS = 83000
SEQUENTIAL_MARKS = 80000
MOMENT_MARKS = 76000
HINGE_MARKS = 70100
CLOSURE_MARKS = 72000
FORCED_MARKS = HINGE_MARKS if hinge else CLOSURE_MARKS if closure else 74000
n, k, m = 12582912, 24838, 66771 if concentration else FORCED_MARKS if forced else MOMENT_MARKS if moments else SEQUENTIAL_MARKS if sequential else PRICE_MARKS if prices else 86000
N = 2**23
P = 10**7
Y = 10**10
A = 500000000
T = 900
STRIDE_MARKS = 6200
gap,curvature,limit = 54,119,22 if prices else 11
cap = 77
if stride:
    n,k,m = 6029312,1556,STRIDE_MARKS
    N,A,T = 2**26,2*10**9,6200
    gap,curvature,limit = 51,89,64
    prefix = "radius_stride"
    if slopes is not None:
        prefix = f"radius_slopes{slopes}"
        n,k,m,N,T,gap,limit,cap = [
            (14155776,10867,42800,2**22,1800,51,52,73),
            (5373952,681,3260,2**25,8200,51,68,76),
        ][slopes]
        curvature = 72
    assert N << gap == 1 << cap
    starts = json.loads(Path(__file__).with_name(prefix+"_starts.json").read_text())+[T]
    assert starts[0]==1 and all(type(v)==int for v in starts)
    steps = np.diff(starts)[:,None]
    assert np.min(steps)>0
    position = {i:j for j,i in enumerate(starts)}
beta = log(comb(m,k))//(m-k)
assert beta < 2*U and N > m and 1000*n < m*Y
E = 156 if stride else 47 if variation else 16 if concentration else 110 if closure else 109 if forced else 107 if moments else 104 if sequential else 102 if prices else 101  # entropy weight in thousandths
if hinge:
    E,limit = 111,23
    assert gap*limit*U >= -200*log(m*m,n*k)
if slopes is not None:
    E = (130,166)[slopes]
    assert E*400 <= 1000*limit and E*m < 2000*k
delta = 380  # thousandths of a bit
if concentration:
    assert n*k < 128*m*m and T == 900
    if variation:
        assert E*31 == 1457
        assert 1000*log(m*m,972*n) + 31*E*U > 0
    else:
        assert (461*n)**50 < (m*m)**50 * 2**19 and 24*E > delta == 380
else:
    assert -1000*log(m*m,n*k) < E*gap*U
assert 2*n*10**6 <= m*Y
if moments:
    from radius_moments import minorants
    assert P==10**7
    # Compare both endpoints of log(a+w) - eta log(w) to
    # log(m/n) + eta log(2^cap).
    assert 1000*log(m*m*N,n*(k*N+m)) + gap*E*U > 0
    assert 1000*log(m*m,n*(k+m)) + cap*E*U > 0
    quads = minorants(k,m,E)


if hinge:
    from radius_lift import chain, chord as lifted_chord
    caps = chain()[:-1]
    assert len(caps)==23 and max(j for _,j,_ in caps)==23100

    def slot_credit(m,W,r):
        theta = (log(1<<64,W)-15*U)//49
        assert 0<theta<U
        return lifted_chord(k,m-k,-log(D-r,r),theta,caps),theta
elif closure:
    from radius_closure import slot_credit, auxiliaries
    auxiliaries()
elif forced:
    # f(l) = log2 binom(l,k). Check the quadratic on both sides
    # of the midpoint using the closer exact endpoint.
    end = log(comb(m,k))
    lo = 0
    hi = end
    for j in range((m-k)//2+1):
        for l,value in ((k+j,lo),(m-j,hi)):
            assert 100*m*(value-beta*(l-k)) >= curvature*U*(m-l)*(l-k)
        lo += log(k+j+1,j+1)
        hi += log(m-j-k,m-j)


def occupied(y):
    # Bound 0,1 and multiple hits at exact frequencies y/Y.
    a = b = np.full(len(y), A, dtype=np.int64)
    c = d = np.zeros_like(y)
    low, high, miss = [], [], []
    for _ in range(T):
        miss.append(b)
        c,d = (c*(Y-y)+y*a)//Y, (d*(Y-y)+y*b+Y-1)//Y
        a,b = a*(Y-y)//Y, (b*(Y-y)+Y-1)//Y
        low.append(np.maximum(0,(A-b-d)//(A//P)))
        high.append((A-a-c+A//P-1)//(A//P))
    return np.array(low), np.array(high), np.array(miss)


def trial(term):
    if prices:
        wt,t,W,q,r,mode,pars = term
        assert mode in (0,1,2)
    else:
        wt,t,W,q,r,pars = term
        mode = 0
    assert 0<wt and 3<=t<=T and 2<=W<2**64-k and 0<q<D and 0<r<D
    F = log(1<<64,k+W)
    G = -log(W,k+W)
    R = log(r,D-r)
    # Constant W in the sequential exposure. Each retained late hit
    # eliminates one coefficient before fresh pair constraints enter.
    rank_cost = -log(W,1<<64) if sequential else F+G
    chord,theta = slot_credit(m,W,r) if closure else (beta,0)
    cb = (rank_cost if sequential else F)+R-chord
    ca = rank_cost-F if forced else 0
    weights = [(1000,0,0,0),(940,50,6,4),(650,250,60,40)][mode]
    # The first component supplies a common price for all retained late hits.
    coeffs = []
    charge = 74 if slopes==1 else 160 if prices else 132
    rows = position[t] if stride else t-1
    parameters = np.asarray(pars,dtype=np.int64)
    bonus = None
    if forced and parameters.shape == (rows,9):
        assert not closure
        bonus = parameters[:,8,None]
        assert np.all((bonus==0)|(bonus==1)) and 2*k<m
        parameters = parameters[:,:8]
        assert 100*m*(cb-(rank_cost-F)) >= curvature*U*(m-k)
    for weight,rate in zip(weights,(r,D//40,12*D//100,45*D//100),strict=True):
        if not weight:
            continue
        odds = log(rate,D-rate)
        cs = F+2*odds+log(q*S*weight,(D-q)*site(rate,t)[1]*1000)+t*log(D-rate,D)-2*chord
        shift = odds-R
        if shift>0:
            shift = shift*(k*U-(23100 if hinge else 16000)*theta)//(m*U)
        if slopes==1:
            assert max(cs+ca+2*chord,shift+cb+chord+2*U) <= charge*U
        else:
            assert max(cs,shift,0)+cb+3*chord+(2*U if bonus is not None else 0) <= charge*U
        coeffs.append((cs-2*shift,chord+shift))
    assert min(coeffs[0][0],cb)>0
    K = (t-1)*k
    rank_fee = 0 if stride else t*log(1,n*t+1) if sequential else log(1,K+1)
    fee = n*log(D-q,D)-rank_cost*K+rank_fee-up(charge*U*m*comb(t,2),N)-280*U
    if closure:
        fee -= (8 if hinge else 6)*U*t
    assert len(pars)==rows
    assert 0<=ca<cb
    assert parameters.shape == (rows,8 if forced else 4)
    ds,rates,idx,flip = parameters.reshape(-1,4).T
    assert np.all(((ds<=0)&(ds>=(-len(quads) if moments else 0))) | ((ds>=30000)&(ds<=2000000)))
    assert np.all((rates>=0)&(rates<=300000)&(idx>=0)&(flip>=0)&(flip<=1))
    return wt,t,coeffs,cb-ca,ca,fee,K,10*ds[:,None],rates[:,None],idx,flip[:,None],bonus


def grouped_tables(l,r):
    # Compute zero- and one-hit probabilities only where needed.
    # Convolution of two independent groups uses two products at most.
    def heads(y,rounding):
        unit = Y//A
        assert A*unit==Y and 2*A*A+A < 2**63
        unit_round = unit-1 if rounding else 0
        memo = {0:(np.full_like(y,A),np.zeros_like(y)),
                1:((Y-y+unit_round)//unit,(y+unit_round)//unit)}
        def get(i):
            if i not in memo:
                a,b = get(i//2)
                c,d = get(i-i//2)
                memo[i] = ((a*c+rounding)//A,
                           np.minimum(A,(a*d+b*c+rounding)//A))
            return memo[i]
        return get,memo
    left,left_cache = heads(l,A-1)
    right,right_cache = heads(r,0)
    def collect(get,offset,which):
        return np.array([get(max(0,i-offset))[which] for i in starts])
    ml,mr = collect(left,0,0),collect(right,0,0)
    low = np.maximum(0,(A-ml-collect(left,0,1))//(A//P))
    high = (A-mr-collect(right,0,1)+A//P-1)//(A//P)
    miss,right_miss = collect(left,1,0),collect(right,1,0)
    one_low = (A-ml)//(A//P)
    one_high = (A-mr+A//P-1)//(A//P)
    first_var = (one_high*r+Y-1)//Y
    first_var = (first_var*miss+A-1)//A
    # Bound decreasing (1-y)^(i-2) on the left and increasing
    # 1+(i-1)y on the right, exactly as for ungrouped slots.
    j = np.asarray(starts,dtype=np.int64)[:,None]-1
    var = (high*r+Y-1)//Y
    var = (var*collect(left,2,0)+A-1)//A
    assert np.all(var < (2**63-1-Y)//(Y+j*r))
    var = (var*(Y+j*r)+Y-1)//Y
    # The recursive closures form reference cycles. Release the arrays
    # now so repeated interval refinement has bounded temporary storage.
    left_cache.clear()
    right_cache.clear()
    var[0] = 0
    assert np.all(low<=high) and np.all(one_low<=one_high)
    assert np.max(var)<=5*P and np.max(first_var)<=P
    def interleave(x,z):
        return np.stack((x[:-1],z[:-1]),axis=1).reshape(2*len(steps),-1)
    slots = (interleave(low,one_low),interleave(high,one_high),interleave(var,first_var))
    return low, high, miss, slots, right_miss


def tables(left,right):
    l,r = np.array(left,dtype=np.int64),np.array(right,dtype=np.int64)
    if stride:
        return grouped_tables(l,r)
    low,_,miss = occupied(l)
    _,high,right_miss = occupied(r)
    # u(1-u)y/(1-y) = u y (1-y)^(i-2)(1+(i-1)y).
    j = np.arange(1,T,dtype=np.int64)[:,None]
    v = (high[1:]*r+Y-1)//Y
    v = (v*miss[:-1]+A-1)//A
    assert np.all(v < (2**63-1-Y)//(Y+j*r))
    v = (v*(Y+j*r)+Y-1)//Y
    var = np.vstack((np.zeros_like(r),v))
    assert np.all((var>=0)&(var<5*P))
    if forced:
        # Row i (starting at 1) uses the probability of at least one hit.
        i = np.arange(1,T,dtype=np.int64)[:,None]
        one_low = (A-miss[1:])//(A//P)
        one_high = np.minimum(P,(A-right_miss[1:]+i+A//P-1)//(A//P))
        # u_i y (1-y)^(i-1), with the last factor evaluated at the left.
        first_var = (one_high*r+Y-1)//Y
        first_var = (first_var*miss[:-1]+A-1)//A
        assert np.all(one_low<=one_high) and np.max(first_var)<=P
        def interleave(x,z):
            return np.stack((x[:T-1],z),axis=1).reshape(2*(T-1),-1)
        slots = (interleave(low,one_low),interleave(high,one_high),interleave(var,first_var))
    else:
        slots = low,high,var
    return low, high, miss, slots, right_miss


def score(info,eta,constraints,terms,left,right):
    low,high,miss,slots,right_miss = info
    size = len(right)
    def row(fn):
        return np.array([fn(l,h) for l,h in zip(left,right)],dtype=np.int64)
    loglo = row(lambda l,h: P*log(k*Y,m*h)//U)
    loghi = row(lambda l,h: -P*log(m*max(1,l),k*Y)//U)
    el,eh = eta
    if variation:
        # Positive part of 1-p/y, extended by zero at y=0.
        def excess(x):
            return max(0, n*x-m*Y)
        ls = [loglo-7*P, row(lambda l,h: P*excess(l)//max(1,n*l))-195*(P//1000)]
        hs = [loghi-7*P, row(lambda l,h: up(P*excess(h),n*h))-195*(P//1000)]
    elif concentration:
        shift = delta*(P//1000) + 10
        ls = [loglo-7*P, P*log(n*k,m*m)//U-loghi-shift]
        hs = [loghi-7*P, -P*log(m*m,n*k)//U-loglo-shift]
    else:
        unit = P//(400 if stride else 200 if prices else 100)
        ls = [loglo-gap*eh*unit,gap*el*unit-loghi-10]
        hs = [loghi-gap*eh*unit,gap*el*unit-loglo-10]
    dual,cuts = constraints
    for i,c,sign in cuts:
        if stride:
            i = position[i]+1
        ls.append(low[i-1]-c if sign==1 else c-high[i-1])
        hs.append(high[i-1]-c if sign==1 else c-low[i-1])
    ls,hs = np.array(ls),np.array(hs)
    assert np.all(ls<=hs) and np.max(np.abs(ls))<=40*P and np.max(np.abs(hs))<=40*P
    total = [dual[0]*(P*(m*Y-n*h)//(n*h))+dual[1]*(P*(m*l-k*Y)//(m*Y)) for l,h in zip(left,right)]
    for w,col in zip(dual[2:],ls,strict=True):
        if w:
            total = [z+w*int(x) for z,x in zip(total,col)]
    for wt,t,coeffs,cb,ca,fee,K,d,scale,idx,flip,bonus in terms:
        assert np.all(idx<len(ls))
        u,top,var = (a[:len(d)] for a in slots)
        # Correct u or its complement by a nonnegative times a constraint.
        v0 = np.where(flip,P-top,u)-(scale*hs[idx]+99999)//100000
        v1 = np.where(flip,P-u,top)-scale*ls[idx]//100000
        vmax = np.maximum(0,v1) if hinge else np.maximum(abs(v0),abs(v1))
        sq = (vmax*vmax+P-1)//P+flip*(2*top-P)
        # Upper bound on the centered moment. eta-2k/m is negative.
        moment = ((1000-E)*sq+E*u+999)//1000-2*k*u//m+up(P*k*k,m*m)
        moment += (E*(1000-E)*var+999999)//1000000
        if concentration:
            moment += up(3*P,2**15)
        tangent = (2*u+2*(P*k//m)-d-(moment*P+np.maximum(1,d)-1)//np.maximum(1,d))//4
        clipped = np.where(d,tangent,u*k//m)
        if moments and np.any(d<0):
            ids = np.flatnonzero(d[:,0]<0)
            c,b,h = quads[-d[ids,0]//10-1].T
            second = sq[ids]+(E*var[ids]+999)//1000
            clipped[ids] = c[:,None]+(b[:,None]*u[ids]-h[:,None]*second)//100000
        if stride:
            rows = position[t]
            mult = steps[:rows]
            B = (mult*clipped[::2]).sum(axis=0)
            first = (mult*clipped[1::2]).sum(axis=0)
        elif forced:
            B = clipped[::2].sum(axis=0)
            first = clipped[1::2].sum(axis=0)
        else:
            B = clipped.sum(axis=0)
        gain = None
        if bonus is not None:
            # Combine the B coefficient before using the lower bound on B.
            diff = (m-k)*(u[::2]-clipped[::2])//m - moment[::2]
            if stride:
                # The bonus can decrease by at most (1-a) times
                # the gain in late fraction across the whole group.
                delta = high[1:rows+1]-low[:rows]
                diff -= ((m-k)*delta+m-1)//m
                diff *= mult
            gain = (bonus*diff).sum(axis=0)
        z = position[t] if stride else t-1
        for j,h in enumerate(right):
            if not prices:
                cs = coeffs[0][0]
                score0 = cs*int(low[z,j])*Y//h + cb*int(B[j])
                score0 += beta*t*(A-int(miss[z,j]))//(A//P)
                total[j] += wt*(m*score0+fee*P)//(U*K)
                continue
            # Bound u_t/y and t(1-(1-y)^(t-1)) in units P.
            l = left[j]
            lower = int(low[z,j])*Y//h
            upper = up(comb(t,2)*h*P,Y)
            if l:
                upper = min(upper,up(int(high[z,j])*Y,l))
            lohits = t*(A-int(miss[z,j]))//(A//P)
            # For stride we already have a lower endpoint. Otherwise
            # compensate for at most t-1 units of recurrence error.
            hihits = up(t*(A-int(right_miss[z,j])+t-1),A//P)
            score0 = cb*int(B[j]) + (ca*int(first[j]) if forced else 0) + max(
                c*(lower if c>=0 else upper) + e*(lohits if e>=0 else hihits)
                for c,e in coeffs)
            if gain is not None:
                score0 += curvature*U*int(gain[j])//100
            total[j] += wt*(m*score0+fee*P)//(U*K)
    return total


def check(data):
    start = count = leaves = 0
    base = [0,1]
    while base[-1]<Y:
        base.append(min(Y,base[-1]+max(1,base[-1]//32)))
    grid = tables(base[:-1],base[1:])

    def visit(node,cuts):
        nonlocal count,leaves
        if len(node)==4:
            i,c,a,b = node
            assert 1<=i<=T and 0<=c<=P
            visit(a,cuts+[(i,c,1)])
            visit(b,cuts+[(i,c,-1)])
            return
        dual,terms = node
        assert len(dual)==len(cuts)+4 and all(w>=0 for w in dual)
        leaves += 1
        count += len(terms)
        t = [trial(row) for row in terms]
        l,r = base[:-1],base[1:]
        values = score(grid,(el,eh),(dual,cuts),t,l,r)
        while min(values)<=0:
            pairs = []
            for x,y,z in zip(l,r,values):
                if z>0:
                    continue
                if y==x+1:
                    raise ValueError((eh,leaves,x,y,z))
                mid=(x+y)//2
                pairs.extend([(x,mid),(mid,y)])
            l,r = map(list,zip(*pairs))
            values = score(tables(l,r),(el,eh),(dual,cuts),t,l,r)
        if leaves%10==0:
            print('checked',eh,leaves,count,flush=True)

    if concentration:
        data = [(0,11,data)]
    for el,eh,tree in data:
        assert start==el and el<eh<=limit
        start=eh
        visit(tree,[])
    assert start==limit and count<(65536-(984 if hinge else 286)-41451-1251 if closure else 65536-8860-474 if stride else 65536-1008 if forced else 2**14)
    print(m,'marks',leaves,'leaves',count,'trials')


if __name__=='__main__':
    name = "radius_concentration" if concentration else "radius_spectral"
    if variation:
        name = "radius_region_tv"
    if prices:
        name = "radius_prices"
    if sequential:
        name = "radius_sequential"
    if moments:
        name = "radius_moment_tree"
    if forced:
        name = "radius_forced_tree"
    if stride:
        name = prefix+"_tree"
    if closure:
        name = "radius_hinge_tree" if hinge else "radius_closure_tree"
    suffix = ".jsonl.gz" if stride or closure else ".json.gz"
    with gzip.open(Path(__file__).with_name(name+suffix),"rt") as source:
        if hinge:
            from radius_hinge import verify
            verify(map(json.loads,source),trial,quads)
        else:
            check(map(json.loads,source) if stride or closure else json.load(source))
