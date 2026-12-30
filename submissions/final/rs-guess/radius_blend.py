"""Directed integer checks for the list bounds from RadiusBlend through RadiusShorten."""
import gzip
import json
import sys
from functools import lru_cache
from math import comb, isqrt
from fractions import Fraction
from pathlib import Path
from radius_arithmetic import D, S, U, log, power, up

layer = int(sys.argv[1]) if __name__ == '__main__' and len(sys.argv)>1 else 0
assert layer in (0,1,2)
eight = __name__ == '__main__' and '--eight' in sys.argv
shorten = eight or __name__ == '__main__' and '--shorten' in sys.argv
seven = __name__ == '__main__' and '--seven' in sys.argv
ripple = shorten or seven or __name__ == '__main__' and '--ripple' in sys.argv
pool = ripple or __name__ == '__main__' and '--pool' in sys.argv
top = pool or __name__ == '__main__' and '--top' in sys.argv
adaptive = top or __name__ == '__main__' and '--adaptive' in sys.argv
identity = adaptive or __name__ == '__main__' and '--identity' in sys.argv
fresh = __name__ == '__main__' and '--fresh' in sys.argv
move = __name__ == '__main__' and '--move' in sys.argv
predict = fresh or move or __name__ == '__main__' and '--predict' in sys.argv
cut = identity or predict or __name__ == '__main__' and '--cut' in sys.argv
basis = cut or __name__ == '__main__' and '--basis' in sys.argv
shifted = basis or (__name__ == '__main__' and '--shift' in sys.argv)
n, k, marks, exponent, loss, price, file = [
    (15204352, 24838, 105000, 8, 491, 242, 'radius_blend.json'),
    (3801088, 1556, 7690, 6, 670, 262, 'radius_blend1.json'),
    (2752512, 101, 670, 5, 820, 281, 'radius_blend2.json'),
][layer]
if shifted:
    marks, file = [(100000,'radius_shift.json'), (7300,'radius_shift1.json'),
                   (636,'radius_shift2.json')][layer]
if basis and not cut:
    assert layer in (0,1)
    marks, file = [(97000,"radius_basis.json"), (7100,"radius_basis1.json")][layer]
if cut:
    marks, file = [(93500,'radius_cut.json'), (6750,'radius_cut1.json'),
                   (590,'radius_cut2.json')][layer]
    if layer == 2:
        exponent, loss = 4,1055
if predict:
    assert layer in (0,1)
    marks, file = [(90500,'radius_predict.json'), (6550,'radius_predict1.json')][layer]
if move:
    assert layer==1
    n,marks,file = 6029312,7100,'radius_move1.json'
if fresh and layer==1:
    n,marks,file = 6029312,6950,"radius_middle1.json"
elif fresh:
    assert layer==0
    n,marks,file = 12582912,88100,'radius_fresh.json'
if identity:
    assert layer==2
    n,marks,file = 2490368,568,'radius_identity2.json'
if adaptive:
    marks,file = 560,'radius_adaptive2.json'
if top:
    marks,file = 530,'radius_top2.json'
if pool:
    marks,file = 515,'radius_pool2.json'
if ripple:
    marks,file = 510,'radius_ripple2.json'
list_cap = 2**(76 if layer==2 else 77)
if shorten:
    assert not seven and layer == 2
    n,k,marks,list_cap = 2621440,97,493,2**84
    assert (2**134)*comb(marks+4,4) >= list_cap*comb(n,4)
    with gzip.open(Path(__file__).with_name('radius_shorten.json.gz'), 'rt') as stream:
        data = json.load(stream)
    if eight:
        k,m,marks,beta,list_cap = 93,481,481,866,5*2**74
        assert (2**176)*comb(m+8,8) >= list_cap*comb(n,8)
        data[:2] = [m,beta]
        for region in data[2]:
            region[2] = list_cap*(region[0]*m)**exponent//n**exponent
            assert region[2] >= D
        # Only the first wide interval needs a different mixture.
        first = data[2][1][3][0]
        assert first[:2] == [0,23000] and len(first[-1]) == 2
        first[2] = 1311658746
        first[-1][0][0], first[-1][1][0] = 79899450,20100550
elif seven:
    n,marks,exponent,loss,list_cap = 2621440,500,7,567,2**136
    with gzip.open(Path(__file__).with_name('radius_seven.json.gz'), 'rt') as stream:
        data = json.load(stream)
else:
    data = json.loads(Path(__file__).with_name(file).read_text())
if predict or adaptive:
    m,beta,regions = data
    N = regions[0][2]
elif cut:
    m,N,beta,narrow,wide_N,bands = data
    assert 1 < wide_N <= list_cap*(2*m)**exponent//n**exponent
elif layer == 2:
    m, beta, regions = data
    N = 2**21
else:
    m, N, beta, bands = data
assert m == marks and k < m <= n and N > 1
if layer != 2 or cut:
    assert N <= list_cap*m**exponent//n**exponent

assert (exponent-1)**(exponent-1)*10000 < loss*exponent**exponent
assert (51*2**64)**5 >= (100*k)**5 * 2**price
# The shifted prefix has mean target / 1000 and a separate excess fee.
center_loss = loss
target = 1000*k
if shifted:
    scale, loss = [(1070,844),(1075,1035),(1070,1150)][layer]
    if basis:
        scale, loss = [(1143,1431),(1200,2001),(1334,3341)][layer]
    if seven:
        scale, loss = 1167,1671
    target = scale*k
    assert scale**exponent*(exponent-1)**(exponent-1)*10000 < loss*(1000*exponent)**exponent
X = price*U//5
B = beta*U//1000


assert 0 <= beta <= 2000 and log(comb(m,k))*1000 >= U*beta*(m-k)


@lru_cache(maxsize=30000)
def site(x,t):
    """Return lower and upper multihit probabilities, expected hits, pair bonus."""
    a,b = power(x,t-1)
    hits = t*x*(S-b)//D
    lo = max(0,S-up(b*(D+(t-1)*x),D))
    hi = S-a*(D+(t-1)*x)//D
    bonus = 0
    tail = lo
    if predict and t>=3:
        # Keep tiny binomial masses precise before the mode. Their ratios
        # can be large in long samples, even at moderate site frequencies.
        extra = 1 << 512
        scale1 = S*extra
        z = scale1
        for bit in bin(t-2)[2:]:
            z = up(z*z,scale1)
            if bit=='1':
                z = up(z*(D-x),D)
        mass = up(z*comb(t,2)*x*x,D*D)
        for c in range(2,min(45,t)):
            tail = max(0,tail-up(mass,extra))
            bonus += tail*increments[c]
            if x<D:
                mass = up(mass*(t-c)*x,(c+1)*(D-x))
        return lo,hi,hits,bonus
    for c in range(2,min(17,t)):
        tail = max(0,tail-up(power(x,t-c)[1]*comb(t,c)*x**c,D**c))
        bonus += tail*increments[c]
    return lo,hi,hits,bonus


increments = {c:log(c+1,c-1) for c in range(2,45 if predict else 17)}


@lru_cache(maxsize=1)
def basis_bonus():
    # log binomial(c,k) as a positive sum of capped counts.
    u = exponent
    assert scale*(u-1) >= 1000*u
    den = (1000*u)**u
    num = target**u*(u-1)**(u-1)
    total = log(m,m-k)*(target-1000*k)//1000
    for h in range(k+1,m):
        dh = den*h**(u-1)
        gain = (target-1000*k)*dh-1000*num
        assert gain >= 0
        total += log(h*(h+1-k),(h+1)*(h-k))*gain//(1000*dh)
    return total


def interpolate(t,W,g,q,z,*,N):
    assert 2<=W<(1<<64)-k and 0<g<D and 0<q<D and z>0 and t<=N
    pair = log((1<<64)*z,(k+W)*100*comb(t,2))
    assert pair>0 and z<=100*(k+W)
    inside_cost = log(g*(100+z),100*(D-g))+t*log(D-q,D)+log(W,1<<64)
    assert inside_cost<0

    def gain(l,h,inside):
        if inside:
            assert l>0
            return inside_cost*S*D//l
        lo,_,_,bonus = site(l,t)
        return (lo*pair+bonus)*D//h

    fee = (n*log(100*(D-g),D*(100+z))+t*k*log(q,D-q)
           +t*basis_bonus()+k*log(1<<64,W)+log(1,n+1)
           -up(65*U*m*comb(t,2),N))
    if identity:
        assert 2*t<=N
        fee += t*log(N-t,1)
    return gain,fee


def adaptive_rank(t,W,g,q,z,alpha,H,*,N):
    """Retain extra prefix marks that add independent checks."""
    assert 0<=alpha<100 and 0<=H<=D*t
    base,fee = interpolate(t,W,g,q,z,N=N)
    rate = log((1<<64)*q,W*(D-q)*(k+1))
    assert 0<rate<64*U
    j = 100*k//(100-alpha)
    u = exponent
    tail = Fraction(target**u*(u-1)**(u-1),(1000*u)**u*j**(u-1))
    mean = Fraction(target,1000)-k
    earned = rate*((mean-tail*(100-alpha)/100)*H/D-Fraction(2*m*comb(t,2),N))
    fee += earned.numerator//earned.denominator

    def gain(l,h,inside):
        value = base(l,h,inside)
        if inside:
            lower = (S-power(h,t)[1])*D//h
            value -= up(rate*alpha*max(0,H*S//D-lower),100)
        return value

    return gain,fee


def fresh_rank(t,W,g,q,z,R,alpha,H,*,N):
    """Extra constraints from early full masks in RadiusFresh.md."""
    assert 1<=R<=t and 0<=alpha<100 and H>=0
    base,fee = interpolate(t,W,g,q,z,N=N)
    price0 = log(1<<64,W)
    # Bound the tail of the rounded prefix count at an integer breakpoint.
    u = exponent
    j = 100*k//(100-alpha)
    excess = Fraction(target**u*(u-1)**(u-1),(1000*u)**u*j**(u-1))
    mean = Fraction(target,1000)-k
    earned = price0*(mean-excess*(100-alpha)/100)*H/D
    fee += earned.numerator//earned.denominator
    fee += R*log(q,D-q)*(target-1000*k)//1000-R*basis_bonus()
    fee -= up(128*U*m*comb(R,2),N)

    def gain(l,h,inside):
        value = base(l,h,inside)
        if inside:
            # G_R(y) decreases on the whole frequency interval.
            lower = (S-power(h,R)[1])*D//h
            short = max(0, H*S//D-lower)
            value -= up(price0*alpha*short,100)
        return value

    return gain,fee


def prefix(t,r,f,g,*,N,loss):
    assert 0<r<D and f>0 and g>0
    Z = 100*n
    pair = X+log(100*m*t*f,151*Z*comb(t,2))
    assert pair>0 and pair+log(comb(t,2))<59*U
    stars = []
    for a,b,w in [(r,D,84),(D+r,2*D,9),(D-1,D,7)]:
        hit = X+log(a,b-a)
        offset = log(m*t*g,Z)+log(w,100)+t*log(b-a,b)-X
        assert hit>0 and offset<0 and X+log(m*t*g,Z)<60*U
        # A surviving star loses one edge and one log-odds term.
        assert (1 << price) * a**5 <= (1 << (5*83)) * (b-a)**5
        stars.append((hit,offset))

    def gain(l,h,inside):
        lo,_,hits,bonus = site(l,t)
        v = lo*pair+bonus
        if inside:
            hi = site(h,t)[1]
            for a,b in stars:
                v = max(v,hits*a+hi*b)
            # M(y)/y is increasing. H(y)/y <= H(h)/l, also at most
            # choose(t,2)*h by the pair union bound.
            mult = up(hi*D,l) if l else up(S*comb(t,2)*h,D)
            per_mark = t*(S-power(l,t-1)[1])
            return max(v*D//h, max(per_mark*a+mult*b for a,b in stars))
        return v*D//h

    fee = n*log(Z,Z+m*t*(f+g)) - up(price*U*k*(10000*(t-1)+loss*t),50000)
    fee -= up(83*U*m*comb(t,2),N)
    return gain,fee


def prediction(lo,left,N,t,ds,params):
    """Directed variance saving from RadiusPredict.md, in units of S."""
    scale0,r0,h0,draw = params
    d = draw//D
    assert 0<lo<D and 0<scale0 and 0<r0<D and 2<=d<=8 and draw==D*d
    a = Fraction(k,m)
    A = Fraction(target,1000*m)
    cutoff = Fraction(lo,D)
    # P bounds the coordinate maximum and ensures adequate fractional width.
    assert N*cutoff >= 10**10
    P = up(k*D,m)
    upper = D
    while P<upper:
        mid = (P+upper)//2
        if (mid*left*A/D)**exponent * 999*cutoff < 1000*a:
            P = mid+1
        else:
            upper = mid
    assert (P*left*A/D)**exponent * 999*cutoff >= 1000*a
    P = Fraction(P,D)
    x = 1+Fraction(n**d,m**d*N)/a
    h = Fraction(h0,D)
    assert 2*h>x/d
    fac = x*(d-1)/d
    intercept = (h*h + fac*Fraction(1,10**6)/a)/(2*h-x/d)
    slope = fac*A*P/a/(2*h-x/d)
    # Integer upper bounds on c²/r times intercept and slope.
    c0,c1 = [up(u.numerator,u.denominator)
             for u in (S*z*scale0**2/(r0*D) for z in (intercept,slope))]
    # Extra diagonal term for the residual, using (sqrt(W)-c v)^2.
    assert min(ds)*4>=D//2 and scale0<=2*D
    diag = up(4*S*n*D,k*N*(D-r0))
    def point(w,vmax,L):
        root = isqrt(w*S)
        # Feasible choice of v near the minimum of the two squared terms.
        v = min(vmax,root*scale0*L//(scale0**2*L//D+c1*(D-r0)))
        assert 0<=v<=vmax
        cost = c0 + up(c1*v*v,S*L)
        diff = abs(root*D-scale0*v)+D
        return w-cost-up(diff*diff,D*S*(D-r0))-diag

    @lru_cache(maxsize=256)
    def gain(l,h):
        lower = upper = 0
        a0,b0,c,e = S,S,0,0
        for step in ds:
            c,e = up(c*(D-l)+l*a0,D),(e*(D-h)+h*b0)//D
            a0,b0 = up(a0*(D-l),D),b0*(D-h)//D
            x,y = max(0,S-a0-c),S-b0-e
            peak = max(x,min(y,S//2))
            lower += min(x*(S-x),y*(S-y))*D//(step*S)
            upper += up(peak*(S-peak)*D,step*S)
        L = min(S,S*lo//h)
        vmax = isqrt(min(S,S*l//lo)*L)
        return min(point(lower//t,vmax,L),point(up(upper,t),vmax,L))
    return gain


fast_cut = adaptive or (layer == 2 and cut and not identity)
if fast_cut:
    import ctypes
    import subprocess
    import tempfile
    from array import array

    with tempfile.TemporaryDirectory() as work:
        lib = Path(work)/'clip.so'
        subprocess.run(['cc','-O3','-fPIC','-shared','-ftrapv',
                        Path(__file__).with_name('radius_clip.c'),'-o',lib],check=True)
        clip = ctypes.CDLL(str(lib)).clip
        clip.restype = ctypes.c_int64
        clip.argtypes = [ctypes.c_void_p,ctypes.c_int,ctypes.c_int,
                         ctypes.c_int64,ctypes.c_int64]


def fast_clip(t,coefficients):
    # Round coefficients down and pivots outward. Even two products
    # of size 4000*P*P and the full sum fit signed 64-bit arithmetic.
    P = 10**7
    def rows(inside):
        buf = array('q')
        for j in range(t-1):
            a,b,c,g,x,direction = coefficients(j,inside)
            x_direction = direction == 2
            values = [v*P//S for v in (a,b,c,g)]
            assert max(map(abs,values))<=4000*P and 0<=x<=S
            # A negative pivot encodes an upward hinge on both sides.
            if x_direction:
                buf.extend(values+[-1-up(x*P,S)])
            else:
                buf.extend(values+[up(x*P,S) if inside else x*P//S])
        assert buf.itemsize==8
        return buf
    tables = [rows(False),rows(True)]
    def total(l,h,inside):
        return clip(tables[inside].buffer_info()[0],t-1,inside,l,h)*(S//P)
    return total


@lru_cache(None)
def pool_line(z):
    """Minorize the expected clipped count by intercept + slope * pool size."""
    Z = 10000
    assert 0 <= z <= Z and ((k==101 and m in (500,510,515)) or (k,m) in ((97,493),(93,481)))
    bounds = []
    for size in range(k,m+1):
        gap = size-k
        # The variance is at most k * size * z/Z * (1-z/Z).
        rad = (size*z-k*Z)**2 + k*size*z*(Z-z)
        root = isqrt(rad*S*S)+1
        moment = ((size*z+k*Z)*S-root)//(2*Z)
        diversity = k*z*S//Z + min(k,gap)*gap*z*(Z-z)*S//(size*Z**2)
        # Only interpolate concave functions of the mean.
        bounds.append(diversity if ripple and 3*size<4*k else max(diversity,moment))
    slope = (bounds[-1]-k*z*S//Z)//(m-k)
    assert slope>=0
    return min(v-(k+i)*slope for i,v in enumerate(bounds)),slope


def trim(t,W,q,r,ds,offsets=None,*,N,center=center_loss,band=None,left=1):
    if (cut and layer == 2) or (predict and layer == 1):
        # Run lengths for the repeated tangent parameters on the longer samples.
        assert all(0 < count < t for count,_ in ds)
        assert sum(count for count,_ in ds) == t-1
        ds = [d for count,d in ds for _ in range(count)]
    assert W>=2 and 0<q<D and 0<r<D and len(ds)==t-1
    assert min(ds)>0 or (top and min(ds)>=(-2*D if pool else -D))
    F = 64*U+log(1,W+k)
    G = -log(W,W+k)
    R = log(r,D-r)
    z = site(r,t)[1]
    cs = F+2*R+log(q*S,(D-q)*z)+t*log(D-r,D)-2*B
    cb = F+R-B
    assert min(cs,cb)>0 and cs+cb+3*B<=132*U
    assert F>0 and W+k<2**64
    correction = None
    if predict:
        if any(offsets):
            correction = prediction(band[0],left,N,t,ds,offsets)
        offsets = None
    if cut:
        assert offsets is None and 2*k<m and 25*k<13*m
        offsets = [0]*(t-1)
        # Upper bound in units of S for E (c/m - 13/25)_+.
        u = exponent
        excess = up(S*target**u*(25*(u-1))**(u-1),(1000*u*m)**u*13**(u-1))
    elif shifted:
        assert len(offsets) == t-1 and min(offsets)>=0
    else:
        assert offsets is None
        offsets = [0]*(t-1)

    steps = {}
    if pool:
        assert N>=D and G<=6*U
        for j,d in enumerate(ds):
            if d >= -D:
                continue
            # Thin at w - 1/D after discarding draws of the current label.
            w = ((-D-d)*band[0]+D//2)//D
            assert 1<=w<=band[0]
            x = w-1
            prob = max(0,S-up(power(x,j)[1]*(D+j*x),D))
            intercept,slope = pool_line(10000*prob//S)
            steps[w] = steps.get(w,0)+slope
            if ripple:
                # Chord to (1,k) at the worst possible size m.
                z = (10000*prob//S)*(S//10000)
                gamma = (k*S-intercept-m*slope)*S//(S-z) if z<S else 0
                assert gamma>=0
                pivot = max(S-power(w,j)[0]*(D+j*w)//D, min(S,z+up((j+1)*S,D)))
                ds[j] = (intercept,gamma,pivot)
            else:
                ds[j] = (intercept,)

    def coefficients(j,inside):
        # Lower polynomial for m times the tangent, in units of S.
        d,w = ds[j],offsets[j]
        if pool and isinstance(d,tuple):
            if ripple:
                return d[0],0,0,d[1],d[2],2
            return d[0],0,0,0,0,inside
        if d <= 0:
            # A fixed k-subset of prefix marks earns late hits. The
            # negative of d/D is the optional weight on hotter sites.
            assert top and not w and -D <= d <= 0
            lo,hi = band
            low = max(0,S-up(power(lo,j)[1]*(D+j*lo),D))
            high = S-power(hi,j)[0]*(D+j*hi)//D
            u = exponent
            tail = up(k*(u-1)**(u-1)*(-d*scale)**u*(S-low),(u*D*1000)**u)
            slope = -d*m if inside else 0
            return k*low-tail,0,0,slope*S//D,low if pool else high,inside
        z = k*1000*D + w*(1000*m*inside-target)
        debit = up(w*S*target*center,1000*10000*D)
        a = (k*S//2 - up(m*S*d,4*D) - debit
             - up(z*z*S,4*m*d*1000**2*D)
             - up(n*S*D,4*d*N*(4 if shifted else 1)))
        b = m*S//2 + (2*z-1000*D*k)*S//(4000*d)
        c = -(m-k)*D*S//(4*d)
        if cut:
            lo,hi = band
            if fast_cut:
                low = max(0,S-up(power(lo,j)[1]*(D+j*lo),D))
                high = S-power(hi,j)[0]*(D+j*hi)//D
            else:
                low = site(lo,j+1)[0]
                high = site(hi,j+1)[1]
            a -= up(m*D*excess*(S-low)**2,4*d*S**2)
            coef = (12*m*D*S//(100*d) if inside else k*D*S//(4*d))
            return a,b,c,coef,high if inside else low,inside
        return a,b,c

    def tangent(v,abc):
        a,b,c = abc[:3]
        value = a+(b+c*v//S)*v//S
        if cut:
            coef,pivot,inside = abc[3:]
            gap = max(0,v-pivot if inside else pivot-v)
            value += coef*gap**2//(S*S)
        return value

    def prepare(inside):
        polys = [coefficients(j,inside) for j in range(t-1)]
        tail = [0]*t
        for j in range(t-2,-1,-1):
            tail[j] = tail[j+1]+min(tangent(S-S//100000,polys[j]),tangent(S,polys[j]))
        return polys,tail

    if fast_cut:
        subtotal = fast_clip(t,coefficients)
    else:
        tables = [prepare(False)]
        tables.append(prepare(True) if shifted else tables[0])
    @lru_cache(maxsize=256)
    def gain(l,h,inside):
        a,b = S,S
        c,e = 0,0
        total = 0
        if fast_cut:
            u,_,hits,_ = site(l,t)
            extra = m*sum(v for w,v in steps.items() if l>=w)
            return (cs*u+B*hits)*D//h + cb*(subtotal(l,h,inside)+extra)//m
        polys,tail = tables[inside]
        for j,abc in enumerate(polys):
            if a+c <= S//100000:
                total += tail[j]
                break
            c,e = up(c*(D-l)+l*a,D),(e*(D-h)+h*b)//D
            a,b = up(a*(D-l),D),b*(D-h)//D
            total += min(tangent(max(0,S-a-c),abc),tangent(S-b-e,abc))
        if correction:
            total += k*t*correction(l,h)//4
        # T + 2s counts hits on sites of multiplicity >= 2.
        u,_,hits,_ = site(l,t)
        return (cs*u+B*hits)*D//h + cb*total//m

    K = (t-1)*k
    fee = n*log(D-q,D)-(F+G)*K+log(1,K+1)-up(132*U*m*comb(t,2),N)
    if pool:
        # The k hottest marks supply a first-hit lower bound for A.
        x = band[0]
        if x:
            first = max(0,t*S-up((S-power(x,t)[0])*D,x))
            fee += G*k*first//S-up(6*U*m*comb(t,2),N)
    if identity:
        assert 2*t<=N
        # Any slot with k retained hits identifies its label.
        credit = log(N,1)//(m-k+1)
        assert 2*credit<=U
        fee -= credit*t*(k-1)+up((2*m*credit+4*U)*comb(t,2),N)
        base = gain
        def gain(l,h,inside):
            return base(l,h,inside)+credit*site(l,t)[2]*D//h
    return gain,fee


def verify(lo,hi,dual,terms,*,N,loss,cap=0,width=0,center=center_loss,left=1):
    assert width>=0 and (cap>0 or width==0)
    assert 0<=lo<hi<=D and dual>=0
    trials = []
    for w,kind,t,*args in terms:
        assert 0<w and 3<=t<=(48000 if adaptive else 25000) and (kind in ('p','t') or (basis and kind=='i') or (fresh and kind=='f') or (adaptive and kind=='a'))
        if kind=='a':
            gain,fee = adaptive_rank(t,*args,N=N)
        elif kind=='f':
            gain,fee = fresh_rank(t,*args,N=N)
        elif kind=='i':
            gain,fee = interpolate(t,*args,N=N)
        elif kind=='p':
            gain,fee = prefix(t,*args,N=N,loss=loss)
        else:
            gain,fee = trim(t,*args,N=N,center=center,band=(lo,hi),left=left)
        trials.append((w,gain,fee,(t-1)*k))
    assert trials

    def bound(l,h,inside):
        # Units D*S*U. Reserve 280 bits in each trial.
        v = dual*S*U*(m*D-n*h)//(n*h)
        if width:
            v += width*S*U*(1000*m*D*int(inside)-target*cap*h)//(1000*m*h)
        for w,gain,fee,den in trials:
            v += w*(m*gain(l,h,inside)+S*(fee-280*U))//den
        return v

    def minimum(l,h,inside,precision):
        intervals = [(l,h)]
        low = 10**60
        target = min(bound(x,x,inside) for x in [h]+[D>>i for i in range(20) if l<=D>>i<=h])
        while intervals:
            l,h = intervals.pop()
            v = bound(l,h,inside)
            if v >= target-D*S*U//precision or h-l<=1:
                low = min(low,v)
            else:
                mid = (l+h)//2
                target = min(target,bound(mid,mid,inside))
                intervals.extend([(l,mid),(mid,h)])
        return low

    precision = 30 if identity or (predict and layer==1) else 80 if predict else 9 if layer==2 else 20
    # Coarse interval enclosures suffice on many bands. Refine both
    # sides if their combined lower bound does not yet certify the band.
    for divisor in ((8,precision,100) if top else (precision,)):
        out = minimum(0,hi,False,divisor)
        pre = minimum(lo,D,True,divisor)
        result = ((1000*m-target)*out+target*pre)//(1000*m)
        if result>0:
            break
    print(lo,hi,result/(D*S*U),flush=True)
    assert result>0


def check_region(rows,end,N,loss,cap=0,center=center_loss,left=1):
    start = count = 0
    for lo,hi,dual,*rest in rows:
        assert lo == start
        if cap:
            width,terms = rest
        else:
            terms, = rest
            width = 0
        verify(lo,hi,dual,terms,N=N,loss=loss,cap=cap,width=width,center=center,left=left)
        start = hi
        count += len(terms)
    assert start == end
    return count


def potential(x):
    a,b = (640,1600) if shifted else (256,1024)
    return min(x**5,a*x**4,a*b*x**3)


def check_last():
    from fractions import Fraction
    if shifted:
        parts = [(1,3,5,820,19), (3,6,5,820,27), (6,640,5,820,32),
                 (640,1600,4,1055,36), (1600,5000,3,1482,36)]
    else:
        parts = [(1,4,5,820,21), (4,256,5,820,31),
                 (256,1024,4,1055,36), (1024,5000,3,1482,36)]
    assert len(regions)==len(parts)
    count = 0
    base = potential(Fraction(n,m))
    start = 1
    for rows,(left,cap,u,eps,bits) in zip(regions,parts):
        assert left==start and cap>left
        start = cap
        assert potential(left)*cap**u == potential(cap)*left**u
        assert potential(left)*2**76 >= base*2**bits
        assert (u-1)**(u-1)*10000 < eps*u**u
        fee = up(10000*scale**u*(u-1)**(u-1),(1000*u)**u) if shifted else eps
        count += check_region(rows,up(D,left),2**bits,fee,cap,center=eps)
    assert n <= start*m
    return count


if __name__=='__main__':
    if predict or adaptive:
        start,count = 1,0
        for left,cap,N,rows in regions:
            assert left==start and (cap>left or cap==0) and left>0
            assert 1<N<=list_cap*(left*m)**exponent//n**exponent
            count += check_region(rows,D,N,loss,cap=cap,left=left)
            start = cap
        assert start==0
    elif cut:
        count = check_region(narrow,D,N,loss,cap=2)
        count += check_region(bands,D,wide_N,loss)
    else:
        count = check_last() if layer==2 else check_region(bands,D,N,loss)
    assert count < 2**14
    print(m,'marks,',count,'trials')
