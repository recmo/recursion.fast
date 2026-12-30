"""Check the packed range arithmetic of RadiusRange.md against scalar outputs."""
import ctypes
import numpy as np

from radius_batch import DIAGONAL, LANES, ONES, PLACES, SHIFT, WIDE
from radius_product_kernel import MIRROR, OFFSET, PREC, LOW
from radius_kernel import HEADER, profile

U, Y, P = 10**11, 10**10, 10**7
BITS = PREC
J = 1 << BITS
MASK = ONES*(J-1)
DIAG = DIAGONAL*(J-1)
GUARD = (1 << 80)*ONES


def product(x,y):
    diag = (x*y) & DIAG
    return ((diag*MIRROR) >> OFFSET) & MASK


def divide(x,d):
    return ((x*((J+d-1)//d)) >> BITS) & (ONES*LOW)


def up(x,d):
    return divide(x+(d-1)*ONES,d)


def minimum(x,y):
    diff = GUARD+x-y
    v = diff & GUARD
    return x-(diff & (v-(v >> 80)))


def curvature(b,h,delta2,cap,m2,m1):
    g = up(delta2*(b*(b-1)),8*10**9)
    g2 = minimum(cap,up(product(g,m1),U))
    third = up(product(g,m2),U)
    g3 = minimum(minimum(cap,g),up(product(third,h)*max(0,b-2),3*Y))
    return g2,g3


def evaluate(a,b,eta,cols):
    h,delta2,cap,m2,m1,m0,*ends = cols
    r = b-a
    g2,g3 = curvature(b,h,delta2,cap,m2,m1)
    rate2 = up(product(up(product(m1,h),Y),Y*ONES+max(a,1)*h),Y) if b>=2 else 0
    rate1 = up(product(m0,h),Y)

    def tail(dl,dh,rate,low,high,first,last):
        base = r*(SHIFT+P)*ONES
        bot = base-up(high,10000)-r*dl
        tip = base-divide(low,10000)+r*dh
        left = tip+r*(up(first,10000)+dl)-base
        right = base+r*dh-(bot+r*divide(last,10000))
        scatter = up(product(left,right),r)
        history = up(product(rate,tip-r*SHIFT*ONES),U)
        v = scatter+up(eta*P*history,500)
        return [bot+(WIDE-r*SHIFT)*ONES,tip+(WIDE-r*SHIFT)*ONES,
                divide(bot,r),up(tip,r),v]

    def endpoint(x,X,y,H,s,S,t,T,c,d,first2,last2,first1,last1):
        lo = divide(product(x,s),U)
        hi = up(product(X,S),U)
        one_lo = divide(product(x,t),U)+divide(product(y,s),U)
        one_hi = up(product(X,T),U)+up(product(H,S),U)
        raw = divide(product(x,d),U)+divide(product(y,c),U)
        return finish(lo,hi,lo+one_lo,hi+one_hi,raw,first2,last2,first1,last1)

    def finish(lo,hi,below,above,raw,first2,last2,first1,last1):
        idx = divide(WIDE*10000*ONES+raw-(3*r*(r-1)//2)*g3,10000)
        err = up(g2,10000)
        two = tail(err,up(3*g3,10000),rate2,below,above,first2,last2)
        one = tail(0,err,rate1,lo,hi,first1,last1)
        return [idx]+two+one

    if len(ends) == 18:
        return finish(*ends[:9])+finish(*ends[9:])
    return endpoint(*ends[:14])+endpoint(*ends[14:])


def pack(rows):
    assert 0 < len(rows) <= LANES
    rows = rows+[rows[-1]]*(LANES-len(rows))
    a,b = rows[0][2:4]
    inputs,outputs = [],[]
    for row in rows:
        l,h = row[:2]
        assert row[2:4] == [a,b]
        sq = (h-l)**2
        cap = (sq*U+4*l*l-1)//(4*l*l) if l else WIDE
        assert cap <= WIDE
        inputs.append([h,sq,cap]+row[4:21]+row[32:46])
        outputs.append(row[21:32]+row[46:])

    def transpose(table):
        return [sum(x*p for x,p in zip(col,PLACES,strict=True))
                for col in zip(*table,strict=True)]

    return a,b,transpose(inputs),transpose(outputs)


def batches(data):
    order = np.lexsort((data[:,1],data[:,0],data[:,3],data[:,2]))
    ordered = data[order]
    cuts = np.flatnonzero(np.any(np.diff(ordered[:,2:4],axis=0),axis=1))+1
    for group in np.split(ordered,cuts):
        for i in range(0,len(group),LANES):
            yield pack(group[i:i+LANES].tolist())


def replay(data,middle,indices=()):
    samples = []
    eta = 71 if middle else 50
    for n,(a,b,inputs,want) in enumerate(batches(data),1):
        assert evaluate(a,b,eta,inputs)==want,(n,a,b)
        if n-1 in indices:
            samples.append((a,b,inputs,want))
    print(len(data),"range pairs checked in",n,"batches",flush=True)
    return n,samples


def lean_source(direct=False):
    # Binary blocks can convert directly to P. Decimal controls supply U.
    def tail(x, direction):
        return x if direct else f"{direction} {x} 10000"

    history = "eta⊠history⊠20000" if direct else "up (eta⊠history⊠P) 500"
    return HEADER+f"""
local infixl:65 " ⊞ " => Nat.add
local infixl:65 " ⊟ " => Nat.sub
local infixl:70 " ⊠ " => Nat.mul
local infixl:70 " ⊘ " => Nat.div
def E : Nat := {hex(ONES)}
def G : Nat := {hex(GUARD)}
def U : Nat := {U}
def Y : Nat := {Y}
def P : Nat := {P}
def W : Nat := {WIDE}
def K : Nat := {SHIFT}
def prodCol (x y : Nat) :=
  let d := Nat.land (x⊠y) {hex(DIAG)}
  Nat.land (Nat.shiftRight (d⊠{hex(MIRROR)}) {OFFSET}) {hex(MASK)}
def down (x d : Nat) :=
  let c := ({J}⊞d⊟1)⊘d
  Nat.land (Nat.shiftRight (x⊠c) {PREC}) {hex(ONES*LOW)}
def up (x d : Nat) := down (x⊞(d⊟1)⊠E) d
def smaller (x y : Nat) :=
  let diff := G⊞x⊟y
  let v := Nat.land diff G
  x⊟(Nat.land diff (v⊟Nat.shiftRight v 80))

def tailOK (r dl dh rate eta low high first last botW tipW loW hiW vW : Nat) :=
  let base := r⊠(K⊞P)⊠E
  let bot := base ⊟ {tail("high","up")} ⊟ r⊠dl
  let tip := base ⊟ {tail("low","down")} ⊞ r⊠dh
  let left := tip ⊞ r⊠({tail("first","up")} ⊞ dl) ⊟ base
  let right := base ⊞ r⊠dh ⊟ (bot ⊞ r⊠{tail("last","down")})
  let scatter := up (prodCol left right) r
  let history := up (prodCol rate (tip⊟r⊠K⊠E)) U
  let v := scatter ⊞ {history}
  let bias := (W⊟r⊠K)⊠E
  Nat.beq (bot⊞bias) botW && Nat.beq (tip⊞bias) tipW &&
    Nat.beq (down bot r) loW && Nat.beq (up tip r) hiW && Nat.beq v vW

def endpointOK (r g2 g3 rate2 rate1 eta
    x X1 y Y1 s S1 t T1 c d first2 last2 first1 last1
    idxW b2 t2 l2 h2 v2 b1 t1 l1 h1 v1 : Nat) :=
  let lo := down (prodCol x s) U
  let hi := up (prodCol X1 S1) U
  let oneLo := down (prodCol x t) U ⊞ down (prodCol y s) U
  let oneHi := up (prodCol X1 T1) U ⊞ up (prodCol Y1 S1) U
  let raw := down (prodCol x d) U ⊞ down (prodCol y c) U
  let idx := down (W⊠10000⊠E ⊞ raw ⊟ (3⊠r⊠(r⊟1)⊘2)⊠g3) 10000
  let err := up g2 10000
  Nat.beq idx idxW &&
    tailOK r err (up (3⊠g3) 10000) rate2 eta
      (lo⊞oneLo) (hi⊞oneHi) first2 last2 b2 t2 l2 h2 v2 &&
    tailOK r 0 err rate1 eta lo hi first1 last1 b1 t1 l1 h1 v1

def checkPair (eta a b h sq cap m2 m1 m0 : Nat)
    (left right : Nat → Nat → Nat → Nat → Nat → Nat → Bool) :=
  let g := up (sq⊠b⊠(b⊟1)) 8000000000
  let g2 := smaller cap (up (prodCol g m1) U)
  let third := up (prodCol g m2) U
  let g3 := smaller (smaller cap g) (up (prodCol third h ⊠ (b⊟2)) (3⊠Y))
  let rate2 := if b < 2 then 0 else
    up (prodCol (up (prodCol m1 h) Y) (Y⊠E ⊞ max a 1⊠h)) Y
  let rate1 := up (prodCol m0 h) Y
  left (b⊟a) g2 g3 rate2 rate1 eta && right (b⊟a) g2 g3 rate2 rate1 eta
"""


def benchmark(samples,middle):
    def args(xs):
        return " ".join(map(hex,xs))

    def endpoint(inputs,want):
        return "(fun r s t u v e => endpointOK r s t u v e "+args(inputs+want)+")"

    tests = []
    for a,b,inputs,want in samples:
        left = endpoint(inputs[6:20],want[:11])
        right = endpoint(inputs[20:],want[11:])
        tests.append(f"(checkPair {71 if middle else 50} {a} {b} {args(inputs[:6])} {left} {right})")
    for n in (0,len(tests)//2,len(tests)):
        term = " && ".join(tests[:n]+["true"])
        source = lean_source()+f"theorem allOK : {term} = true := by decide +kernel\n"
        print(n,"packed pairs",len(source.encode()),"bytes, ms",profile(source),flush=True)


def measure(kernel,middle,leaves=None):
    n = kernel.range_count()
    row = ctypes.c_int64*57
    data = (row*n)()
    kernel.sample_ranges.argtypes = [ctypes.POINTER(row),ctypes.c_int64]
    if not kernel.sample_ranges(data,n):
        raise ValueError("incomplete range table")
    counts = (ctypes.c_int64*3)()
    kernel.range_layout.restype = None
    kernel.range_layout.argtypes = [ctypes.POINTER(ctypes.c_int64),ctypes.c_int64]
    kernel.range_layout(counts,LANES)
    indices = {(2*k+1)*counts[2]//32 for k in range(16)}
    table = np.ctypeslib.as_array(data)
    kernel.layout_data.restype = ctypes.POINTER(ctypes.c_int64)
    kernel.layout_size.restype = ctypes.c_int64
    incidence = np.ctypeslib.as_array(kernel.layout_data(),shape=(kernel.layout_size(),))
    incidence = incidence.reshape(-1,4)
    packets = shared_layout(table,incidence)
    layout = layout_counts(packets,incidence)
    print("shared packets, range batches, score batches, squares",*layout,flush=True)
    if leaves is not None:
        check_shared(table,incidence,packets,leaves,middle)
        return
    length,samples = replay(table,middle,indices)
    assert length==counts[2] and len(samples)==16
    benchmark(samples,middle)


def shared_layout(data,incidence):
    """Use one ordering for both endpoints, every range and every leaf."""
    requests = {}
    leaves = {}
    for l,h,i,q in incidence.tolist():
        requests.setdefault((l,h),set())
        leaves.setdefault((l,h),{})[i] = q
    for l,h,a,b in data[:,:4].tolist():
        requests[l,h].add((a,b))

    return choose_packets(requests,leaves)


def choose_packets(requests,leaves):
    # Order is a witness choice. Prefer cells needing similar sets of
    # ranges and similar expensive leaves. A leaf checks two endpoints.
    weight = {i:q for mapping in leaves.values() for i,q in mapping.items()}
    active = {c:set(row) for c,row in leaves.items()}
    left = set(requests)
    result = []
    while left:
        anchor = min(left,key=lambda c:(-sum(leaves[c].values()),c))
        def cost(c):
            extra = sum(weight[i] for i in active[c]^active[anchor])
            return 21*len(requests[c]^requests[anchor])+extra,c
        packet = sorted(left,key=cost)[:LANES]
        left.difference_update(packet)
        used = set.union(*(active[c] for c in packet))
        ranges = set.union(*(requests[c] for c in packet))
        result.append((packet,ranges,used))
    assert sum(len(packet) for packet,_,_ in result)==len(requests)
    return result


def refine_packets(packets, requests, leaves):
    """Exchange lanes to reduce the union of ranges and leaves in each packet.

    A feature costs 21 for a range or q for a leaf with q squares per
    endpoint. Weights only choose the witness. All signs are checked again.
    """
    if len(packets)<2:
        return packets
    keys = sorted(set().union(*requests.values()))
    costs = {i:q for row in leaves.values() for i,q in row.items()}
    active = sorted(costs)
    ranges = {key:i for i,key in enumerate(keys)}
    ids = {key:len(keys)+i for i,key in enumerate(active)}
    weights = np.array([21]*len(keys)+[costs[i] for i in active],dtype=np.float64)
    size = len(packets)
    cells = [c for packet,_,_ in packets for c in packet]
    limit = size*LANES
    positions = np.arange(limit)
    # Pad the last packet with zero-cost empty lanes. The arithmetic
    # replay fills those positions with copies after the search.
    need = np.zeros((limit,len(weights)),dtype=np.float64)
    for i,c in enumerate(cells):
        for key in requests[c]:
            need[i,ranges[key]] = 1
        for key in leaves[c]:
            need[i,ids[key]] = 1

    while True:
        a = need[positions]
        counts = a.reshape(size,LANES,-1).sum(axis=1)
        # Moving i to packet B adds missing features and releases
        # features unique to i in A, except those also needed by j
        # coming back from B. Each matrix entry is an integer.
        unique = a*(counts.repeat(LANES,axis=0)==1)*weights
        added = a@((counts==0)*weights).T
        loss = added.repeat(LANES,axis=1)-unique.sum(axis=1)[:,None]+unique@a.T
        gains = -(loss+loss.T)
        swaps = gains.reshape(size,LANES,size,LANES).transpose(0,2,1,3)
        swaps = swaps.reshape(size*size,LANES*LANES)
        best = swaps.max(axis=1)
        # Disjoint packet pairs can be improved simultaneously.
        used = set()
        for j in np.argsort(-best,kind="stable"):
            if best[j]<=0:
                break
            left,right = divmod(int(j),size)
            if left==right or left in used or right in used:
                continue
            used.update((left,right))
            u,v = divmod(int(swaps[j].argmax()),LANES)
            i,k = left*LANES+u,right*LANES+v
            positions[i],positions[k] = positions[k],positions[i]
        if not used:
            break

    result = []
    for row in positions.reshape(size,LANES):
        packet = [cells[j] for j in row if j<len(cells)]
        if packet:
            result.append((packet,set.union(*(requests[c] for c in packet)),
                           set().union(*(leaves[c] for c in packet))))
    assert sorted(c for packet,_,_ in result for c in packet)==sorted(requests)
    return result


def layout_counts(result,incidence):
    weight = {i:q for _,_,i,q in incidence.tolist()}
    return (len(result),sum(len(rs) for _,rs,_ in result),
            2*sum(len(ids) for _,_,ids in result),
            2*sum(weight[i] for _,_,ids in result for i in ids))


def check_shared(data,incidence,packets,leaves,middle):
    """Reuse the same packed range output across all leaves of a packet."""
    from radius_batch import BASE, SIGN
    inputs = {tuple(row[:4]):i for i,row in enumerate(data[:,:4].tolist())}
    cells = [{} for _ in leaves]
    for l,h,i,q in incidence.tolist():
        f,rows = leaves[i]
        j = 2*len(cells[i])
        assert q==len(f.squares) and (l,h) not in cells[i]
        cells[i][l,h] = rows[j:j+2]
    for coverage,(_,rows) in zip(cells,leaves,strict=True):
        assert len(rows)==2*len(coverage)
    checked = 0
    for packet,ranges,used in packets:
        columns = {}
        for a,b in ranges:
            ids = [inputs.get((l,h,a,b)) for l,h in packet]
            fill = next(i for i in ids if i is not None)
            raw = data[[i if i is not None else fill for i in ids]].tolist()
            _,_,args,want = pack(raw)
            result = evaluate(a,b,71 if middle else 50,args)
            assert result==want
            # All lanes, including unused lanes, must fit the sign test.
            for j,col in enumerate(result):
                k = j%11
                limit = WIDE if k in (5,10) else 2*SHIFT if k in (3,4,8,9) else 2*WIDE
                assert not col & ((BASE-limit)*ONES)
            columns[a,b] = result
        for i in used:
            f,_ = leaves[i]
            active = [(PLACES[k],cells[i][c]) for k,c in enumerate(packet) if c in cells[i]]
            assert active
            for side in (0,1):
                prefix = len(active[0][1][side][0])
                # Unused constraints take value zero before translation.
                x = [f.shifts[j]*ONES+sum(p*pair[side][0][j] for p,pair in active)
                     for j in range(prefix)]
                for key in f.ranges:
                    col = columns[key]
                    off = 11*side
                    x.append(col[off])
                    for j in (off+1,off+6):
                        x.extend((col[j+int(f.linear[len(x)]<0)],col[j+4]+WIDE*ONES,
                                  col[j+2],col[j+3]))
                result = f.packed(x)
                for p,pair in active:
                    assert (result//(p*p))%BASE == SIGN-1+pair[side][1]
                    checked += 1
    assert checked==2*len(incidence)
    print(checked,"active endpoint scores matched with shared range columns",flush=True)
