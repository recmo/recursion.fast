"""Generate block and range columns in a single cell order."""

from functools import lru_cache

from radius_batch import LANES, ONES, PLACES, SHIFT, WIDE
from radius_product_kernel import product
from radius_range_batch import U, Y, P, curvature, up


def column(values):
    return sum(v*p for v,p in zip(values,PLACES,strict=True))


def add(x,y):
    return tuple(a+b for a,b in zip(x,y,strict=True))


def hits(x,y):
    """Truncated product in 1,X with lower and upper rounded coefficients."""
    x0,X0,x1,X1 = x
    y0,Y0,y1,Y1 = y
    return (product(x0,y0,0),product(X0,Y0,U-1),
            product(x0,y1,0)+product(x1,y0,0),
            product(X0,Y1,U-1)+product(X1,Y0,U-1))


class Blocks:
    def __init__(self,z):
        y = z*(U//Y)
        x = U*ONES-y
        self.last = {0:(U*ONES,U*ONES,0,0),1:(x,x,y,y)}
        self.sums = {1:(self.last[1],(0,0,0,0))}

    def power(self,n):
        if n not in self.last:
            j = n//2
            self.last[n] = hits(self.power(j),self.power(n-j))
        return self.last[n]

    def full(self,n):
        if n not in self.sums:
            j = n//2
            s,t = self.full(j)
            u,v = self.full(n-j)
            p = self.power(j)
            shifted = add(v,tuple(j*x for x in u))
            self.sums[n] = add(s,hits(p,u)),add(t,hits(p,shifted))
        return self.sums[n]

    def miss(self,n):
        return self.power(n)[1]

    def below_two(self,n):
        x,X,y,H = self.power(n)
        return x+y,X+H

    def fields(self,a,b):
        s,t = self.full(b-a)
        x,X,y,H = self.power(a+1)
        w,W,z,Z = self.power(b)
        return [*self.power(a),*s,t[0],t[2],X+H,w+z,X,w]


class Pipeline:
    def __init__(self,packet,middle=False,binary=False,marks=None):
        assert 0 < len(packet) <= LANES
        cells = packet+[packet[-1]]*(LANES-len(packet))
        self.allowance = 0 if binary else 10
        self.step = 3000000 if middle else 2700000
        self.cuts = {}
        constants = [cell_constants(l,h,middle,binary,marks) for l,h in cells]
        self.common = [[column(c[side][j] for c in constants) for j in range(6)]
                       for side in range(2)]
        from radius_binary_blocks import BinaryBlocks
        block = BinaryBlocks if binary else lambda zs: Blocks(column(zs))
        self.left = block([l for l,h in cells])
        self.h = column(h for l,h in cells)
        self.right = block([h for l,h in cells])
        self.width = column((h-l)**2 for l,h in cells)
        self.cap = column(((h-l)**2*U+4*l*l-1)//(4*l*l) if l else WIDE
                          for l,h in cells)

    def inputs(self,a,b):
        miss = [self.left.miss(max(0,a-i)) for i in (2,1,0)]
        return [self.h,self.width,self.cap,*miss,
                *self.left.fields(a,b),*self.right.fields(a,b)]

    def cut(self,i):
        if i not in self.cuts:
            m2,m1 = (self.left.miss(max(0,i-j)) for j in (3,2))
            g2,g3 = curvature(i,self.h,self.width,self.cap,m2,m1)
            ends = []
            for block in (self.left,self.right):
                low,high = block.below_two(i)
                lower = P*ONES-up(high+g2,U//P)
                upper = up(2*U*ONES+3*g3-low,U//P)-P*ONES
                ends.append((lower,upper))
            self.cuts[i] = ends
        return self.cuts[i]

    def constraints(self,side,el,eh,cuts):
        s,f,ll,lh,lower,upper = self.common[side]
        values = [WIDE*ONES+s,WIDE*ONES+f,(SHIFT-self.step*eh)*ONES+ll,
                  (SHIFT+self.step*el-self.allowance)*ONES-lh]
        for j,c,sign in cuts:
            lo,hi = self.cut(j)[side] if j else (lower,upper)
            values.append((SHIFT-c)*ONES+lo if sign>0 else (SHIFT+c)*ONES-hi)
        return values

    def range_columns(self,ranges,middle):
        from radius_range_batch import evaluate
        from radius_batch import BASE
        columns = {}
        for a,b in ranges:
            result = evaluate(a,b,71 if middle else 50,self.inputs(a,b))
            for j,col in enumerate(result):
                k = j%11
                limit = WIDE if k in (5,10) else 2*SHIFT if k in (3,4,8,9) else 2*WIDE
                assert not col & ((BASE-limit)*ONES)
            columns[a,b] = result
        return columns

    def counts(self):
        return (sum(len(t.last)-2 for t in (self.left,self.right)),
                sum(len(t.sums)-1 for t in (self.left,self.right)))


def ceiling(x,d):
    return -((-x)//d)


def log_floor(a,b):
    e = a.bit_length()-b.bit_length()
    if a<<max(-e,0) < b<<max(e,0):
        e -= 1
    x = (a<<(60+max(-e,0)))//(b<<max(e,0))
    for _ in range(24):
        x = x*x >> 60
        e *= 2
        if x >= 2<<60:
            e += 1
            x >>= 1
    return e


TILT_DEGREE = 4096
TILT_SCALE = 10**13


@lru_cache(maxsize=4096)
def tilt_floor(x,peak):
    b = TILT_DEGREE*Y
    a = b+3*(x-peak*(Y//1000))
    return TILT_SCALE*pow(b,TILT_DEGREE)//pow(a,TILT_DEGREE)


def rational_tilt(l,h,peak):
    """Integer supporting lines from RadiusRationalTilt.md."""
    e = tilt_floor(l,peak)
    u = e+1
    v = tilt_floor(h,peak)+1
    a = TILT_DEGREE*Y+3*(l-peak*(Y//1000))
    assert 0 < a and 0 < v <= u
    return (e,e-ceiling(3*TILT_DEGREE*(h-l)*u,a)),(u,v)


def cell_constants(l,h,middle,rational=False,marks=None):
    """The six directed columns common to all leaves at each end of a cell."""
    k,m,n,peak = (1556,5880,6029312,278) if middle else (24838,67200,12582912,389)
    if marks is not None:
        m = marks
    scale = TILT_SCALE

    def exp(z,high):
        x = 3*(peak*(Y//1000)-z)
        d = Y<<30
        s = 10**16
        v = ceiling(s*d,d-x) if high else s*(d+x)//d
        for _ in range(30):
            v = (v*v+(s-1 if high else 0))//s
        return (v+(999 if high else 0))//1000

    if rational:
        lo,hi = rational_tilt(l,h,peak)
    else:
        e = exp(l,False)
        u = exp(l,True)
        lo = e,e-ceiling(u*3*(h-l),Y)
        hi = u,exp(h,True)
    y = (l*(scale//Y),h*(scale//Y))
    result = []
    for side,z in enumerate((l,h)):
        support = (4*P*m*Y*(l+h-z)//(n*(l+h)**2) if l else P*m*Y//(n*h))-P
        freq = P*(m*z-k*Y)//(m*Y)
        ll = P*log_floor(k*Y,m*(z if l else h))//(1<<24)
        if l:
            ll -= ceiling(3*P*(h-l)**2,8*l*h)
        lh = ceiling(-P*log_floor(m*(z if l else 1),k*Y),1<<24)
        below = 4*lo[side]*y[side]-max(0,(lo[1]-lo[0])*(y[1]-y[0]))
        above = 4*hi[side]*y[side]-min(0,(hi[1]-hi[0])*(y[1]-y[0]))
        unit = 4*scale*(scale//P)
        low_score,high_score = below//unit,ceiling(above,unit)
        if rational:
            # The signed integer premises of TiltFloor.sound.
            assert low_score*Y*scale <= P*z*lo[side]
            assert P*(4*z*hi[side]+(hi[0]-hi[1])*(h-l)) <= high_score*4*Y*scale
        result.append((support,freq,ll,lh,low_score,high_score))
    return result


def replay(kernel,middle,leaves,bounds,binary=False,prune=False,marks=None):
    from radius_cover import incidence_table
    from radius_range_batch import choose_packets, layout_counts
    from radius_batch import BASE, SIGN
    incidence = incidence_table(kernel)
    requests,active = {},{}
    coverage = [{} for _ in leaves]
    for l,h,i,q in incidence.tolist():
        f,rows = leaves[i]
        j = 2*len(coverage[i])
        assert q==len(f.squares) and (l,h) not in coverage[i]
        coverage[i][l,h] = rows[j:j+2]
        requests.setdefault((l,h),set()).update(f.ranges)
        active.setdefault((l,h),{})[i] = q
    for cover,(_,rows) in zip(coverage,leaves,strict=True):
        assert len(rows)==2*len(cover)
        prev = 0
        for l,h in sorted(cover):
            assert l==prev and l<h and (h<=2*l or h<=Y//(6250 if middle else 2200))
            prev = h
        assert prev==Y
    packets = choose_packets(requests,active)
    if binary:
        from radius_range_batch import refine_packets
        print("before exchanges",*layout_counts(packets,incidence),flush=True)
        packets = refine_packets(packets,requests,active)
    if prune:
        import numpy as np
        from radius_cover import reuse_halves, cover_rows
        assert binary
        print("before subdivision",*layout_counts(packets,incidence),flush=True)
        packets,rows = reuse_halves(packets,coverage,leaves)
        cover_rows(rows,len(leaves),Y)
        incidence = np.asarray(rows,dtype=np.int64)
        selected = [{} for _ in leaves]
        for l,h,i,q in rows:
            selected[i][l,h] = coverage[i].get((l,h))
        coverage = selected
    replacements = 0
    print("pipeline packets, range batches, score batches, squares",*layout_counts(packets,incidence))
    powers = sums = cuts = checked = changed = 0
    for packet,ranges,used in packets:
        t = Pipeline(packet,middle,binary,marks)
        cols = t.range_columns(ranges,middle)
        for i in used:
            f,_ = leaves[i]
            lanes = [(PLACES[k],coverage[i][c]) for k,c in enumerate(packet) if c in coverage[i]]
            for side in (0,1):
                prefix = t.constraints(side,*bounds[i])
                assert len(prefix)==len(f.linear)-9*len(f.ranges)
                for k,v in enumerate(prefix):
                    assert 0<=v and not v & ((BASE-2*f.shifts[k])*ONES)
                inputs = score_columns(prefix,cols,f,side)
                z = f.packed(inputs)
                mask = SIGN*sum(p*p for p,_ in lanes)
                assert z & mask == mask
                for p,rows in lanes:
                    shift = p.bit_length()-1
                    actual = ((z >> (2*shift)) & (BASE-1)) - (SIGN-1)
                    if binary:
                        # The clamped mean lies in the band without the old debit.
                        scalar = [((v >> shift) & (BASE-1))-k for v,k in zip(inputs,f.shifts,strict=True)]
                        assert actual == f.scalar(scalar) and actual > 0
                        if rows is None:
                            replacements += 1
                        else:
                            assert scalar[:3] == rows[side][0][:3]
                            assert scalar[3] == rows[side][0][3]+10
                            changed += actual != rows[side][1]
                    else:
                        assert [v//p%BASE-f.shifts[j] for j,v in enumerate(prefix)]==rows[side][0]
                        assert actual == rows[side][1]
                    checked += 1
        power,count = t.counts()
        powers += power
        sums += count
        cuts += len(t.cuts)
    assert checked==2*len(incidence)
    if prune:
        print(replacements,"new endpoints checked after subdivision")
    if binary:
        print(changed,"scores changed with binary rounding, rational tilt and exact bands")
    print(powers,"powers",sums,"sum pairs",cuts,"cut indices",checked,"endpoint scores matched")
    return incidence


def score_columns(prefix,columns,f,side):
    x = list(prefix)
    for key in f.ranges:
        col = columns[key]
        off = 11*side
        x.append(col[off])
        for j in (off+1,off+6):
            x.extend((col[j+int(f.linear[len(x)]<0)],col[j+4]+WIDE*ONES,
                      col[j+2],col[j+3]))
    return x
