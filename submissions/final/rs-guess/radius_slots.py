"""Replay Radius.md with --core (L0) or --rungs (L1).

Add --chords for the affine proof in RadiusChords.md.
Use --groups for prefix sums or --check-groups to compare every group
with the original endpoint calculations in the same replay.
Add --sparse to --core or --rungs for RadiusSparse.md (implies --chords).
Use --secant-groups for the square-free prefixes in RadiusSparse.md.
With --check-groups this checks the secants against direct squared radii.
Use --jump with --sparse for the direct block proof in RadiusJump.md.
Use --coarse for RadiusCoarse.md (implies --sparse --jump).
Use --simple-history for the uniform history estimate in RadiusRange.md.
Use --cover-lean to kernel-check the full cover identity for this layer.
Use --pipeline to derive all packed score inputs directly from the cells.
Use --binary-blocks for binary rounding and rational tilt on the same cells.
Use --wide for RadiusWide.md (implies --prune-cover).
Use --recovered for 69000/6000 marks and the scalar cover.
Use --prune-cover to reuse smaller cells in retained packets (implies --binary-blocks).
Use --cells FILE with --binary-blocks to save the grid for Lean comparison.
Use --incidence FILE with --prune-cover to save the interval-to-leaf assignments.
Add --scalar-cover to --wide to keep the original cells for scalar Lean checks
instead of subdividing them to reuse packed requests.
Use --shared-range for the common cell order through both checks.
Use --range-batch for packed ranges and Lean samples in RadiusRange.md.
Use --range-lean to check sampled range inputs after --simple-history.
Use --batch for the packed endpoint check in RadiusBatch.md (implies --coarse).
Use --batch-lean to kernel-check a sample batch after the packed replay.
Use --middle for RadiusMiddle.md on the 40-block L1 domain.
Other modes reproduce historical calculations in notes/. Run with
assertions enabled so failed certificate checks stop the replay.
"""
import sys
import subprocess
import tempfile
import ctypes,gzip,json
from pathlib import Path
from math import comb
from functools import lru_cache
import numpy as np
from radius_arithmetic import U,log,up
from radius_lift import chain,chord,refined_chain
compact = "--middle" in sys.argv
middle = compact or "--rungs" in sys.argv
reveal = "--reveal" in sys.argv
assert not (middle and reveal)
step_mode = "--step" in sys.argv
mesh_mode = step_mode or "--mesh" in sys.argv
secant = mesh_mode or "--secant" in sys.argv
assert not (secant and (middle or reveal))
core = "--core" in sys.argv
check_groups = "--check-groups" in sys.argv
secant_groups = "--secant-groups" in sys.argv
batch_lean = "--batch-lean" in sys.argv
cover_lean = "--cover-lean" in sys.argv
from radius_profile import RECOVERED, profile
recovered = "--recovered" in sys.argv
if recovered and "--wide" in sys.argv:
    sys.exit("choose either --wide or --recovered")
wide = "--wide" in sys.argv or recovered
main = RECOVERED if recovered else profile(wide)
scalar_cover = "--scalar-cover" in sys.argv or recovered
if scalar_cover and not wide:
    sys.exit("--scalar-cover requires --wide")
prune_cover = wide or "--prune-cover" in sys.argv
if "--incidence" in sys.argv and not prune_cover:
    sys.exit("--incidence requires --prune-cover or --wide")
binary_blocks = prune_cover or "--binary-blocks" in sys.argv
pipeline = binary_blocks or "--pipeline" in sys.argv
shared_range = pipeline or "--shared-range" in sys.argv
batch = shared_range or batch_lean or "--batch" in sys.argv
range_batch = shared_range or "--range-batch" in sys.argv
range_lean = cover_lean or range_batch or "--range-lean" in sys.argv
simple_history = range_lean or "--simple-history" in sys.argv
coarse = simple_history or batch or "--coarse" in sys.argv
sparse = coarse or "--sparse" in sys.argv
jump = coarse or "--jump" in sys.argv
if jump and (not sparse or check_groups or secant_groups):
    sys.exit("--jump requires --sparse and replaces --check-groups and --secant-groups")
groups = jump or secant_groups or check_groups or "--groups" in sys.argv
chords = sparse or groups or "--chords" in sys.argv
if chords and not (core or (middle and not compact)):
    sys.exit("affine replay requires --core or --rungs")
assert not core or not (secant or reveal or middle)
partition = core or secant or reveal or middle or "--partition" in sys.argv
ladder = partition or "--ladder" in sys.argv
tilt = ladder or "--split" in sys.argv
if reveal:
    from fractions import Fraction
    from radius_moments import minorants
    k,m,n,count=101,500,2490368,65536
    quads=minorants(k,m,Fraction(1000,6)).tolist()
    assert 1000*(k*count+m)<204*m*count
    assert (1<<76)*m**6>n**6
    assert (1<<76)*(1000*m)**6>count*(204*n)**6
    assert (1<<76)*(100*m)**6>(1<<24)*(8*n)**6
    beta0=log(comb(m,k))//(m-k)
    for x in range(k+1,m+1):
        assert 100*m*(log(comb(x,k))-beta0*(x-k))>=69*U*(m-x)*(x-k)
elif compact:
    from radius_moments import minorants
    k,m,n,count=1556,5450,5242880,1000000
    quads=minorants(k,m,100).tolist()
    # The tree splits at .278, while the root bound here needs .286.
    assert 1000*(k*count+m) < 286*m*count
    assert n**10 < 2**101*m**10
    assert count*(286*n)**10 < 2**101*(1000*m)**10
    # exp(.024) <= 1/(1-.024), so the low branch has E z < .185.
    assert 180*1000 < 185*976
    assert 50000000*(185*n)**10 < 2**101*(1000*m)**10
elif core or middle:
    from radius_moments import minorants
    # Radius §4. Clear the denominator of d = A/B in both atom tests
    # and in the collision bound on the low side of the root cut.
    if core:
        k,m,n,count = 24838,64000,12582912,295000
        A,B,bits,peak,cut,low_count = 10,1,81,389,20,14000000
    else:
        k,m,n,count = 1556,5600,6029312,524288
        A,B,bits,peak,cut,low_count = 500,71,77,278,18,9000000
    if sparse:
        # Keep the original tilt. The atom bound can use a smaller
        # threshold because the required agreement has increased.
        m = main.marks[int(middle)]
        if core:
            bits,peak = 80,371
    assert 1000*B % A == 0 and count > m and low_count > m
    assert 1000*(k*count+m) < peak*m*count
    assert n**A < 2**(bits*B)*m**A
    assert count**B*(peak*n)**A < 2**(bits*B)*(1000*m)**A
    assert low_count**B*(cut*n)**A < 2**(bits*B)*(100*m)**A
    quads = minorants(k,m,1000*B//A).tolist()
else:
    from radius_tilt import check,quads,m,n,k,count,target,tilt_file
Q=1<<64
D=10**8
S=10**15
N=count
T=16600 if reveal else 6250 if middle else 3200 if mesh_mode else 2200 if partition else 1350
bands=34 if reveal else 28 if middle else 24 if partition else 23

@lru_cache(None)
def rows_for_chord():
    if step_mode:
        from radius_step import steps
        return steps()
    if mesh_mode:
        from radius_mesh import mesh
        return mesh()
    if middle or core:
        from radius_lift import check as check_row
        name = "rungs" if middle else "ladder"
        if sparse:
            name = "blocks1" if middle else "blocks0"
        cases = []
        total = 0
        for row in json.loads(Path(__file__).with_name(f"radius_{name}.json").read_text()):
            # A row at or above the maximum excess never enters a chord.
            # Recheck the retained rows from scratch, in dependency order.
            if row[0] >= (5600 if middle else 64000)-k:
                continue
            cap,num = check_row(row,cases,True,n,blocks=sparse)
            cases.append((*row[:2],cap))
            total += num
        expected = (485,157) if sparse else (1485,614)
        assert len(cases) == (8 if middle else 20) and total == expected[int(middle)]
        print(name, len(cases), "auxiliary rows", total, "trials", flush=True)
        return tuple(cases)
    return refined_chain() if ladder else chain()[:-1]

@lru_cache(120000)
def prices(r,theta,loss):
    if mesh_mode:
        from radius_mesh import slope
        return log(D-r,D),log(r,D-r),slope(k,m-k,-log(D-r,r),theta,rows_for_chord(),loss)
    return log(D-r,D),log(r,D-r),chord(k,m-k,-log(D-r,r),theta,rows_for_chord(),tilt,loss)

def collision_cut(band):
    if reveal:
        return 800000
    if middle:
        return 1800000
    if step_mode:
        if 7 <= band <= 10:
            return 2900000
        return 2600000 if band in (11,12) else 2000000
    if mesh_mode:
        return 2600000 if 7 <= band <= 12 else 2000000
    if secant and band in (10,11):
        return 2400000
    return 2000000


def repeat_denominator(low, band):
    if compact and low:
        return 50000000
    if not low:
        return N
    if reveal:
        return 1 << 24
    if middle:
        return 9000000
    if step_mode:
        return {2000000: 13000000, 2600000: 950000, 2900000: 320000}[collision_cut(band)]
    return {2000000: 14000000, 2400000: 2500000, 2600000: 1000000}[collision_cut(band)]


def prepare(term,indices,low=False,*,band=None):
    assert isinstance(low,bool)
    if reveal:
        wt,t,W,identity,groups=term
        assert identity in (0,1) and 0<=band<bands
    else:
        wt,t,W,groups=term
    assert wt>0 and 3<=t<=T and 2<=W<2**49
    if not ladder:
        groups=[[*group,0] for group in groups]
    F=log(Q,k+W)
    rank=-log(W,Q)
    theta=(log(Q,W)-15*U)//49
    assert 0<theta<U
    ca=rank-F
    empty=S
    i=1
    for cnt,q,r,B,A,cap,loss in groups:
        assert cnt>0 and 0<q<S and 0<r<D
        empty-=q*cnt*(2*i+cnt-1)//2
        i+=cnt
    assert i==t and 0<empty<S,(t,empty)
    K=(t-1)*k
    fee=n*log(empty,S)-rank*K-280*U
    if coarse:
        # The public first-pair pattern already pays for its counts.
        # The first slot is free. Every later slot pays 6 mask bits + 1.
        fee-=7*U*(t-1)
    elif not reveal:
        fee-=8*U*t
        if not compact:
            fee+=t*log(1,n*t+1)
    if not tilt:
        fee-=up(160*U*m*comb(t,2),N)
    suffix=0
    rows=[]
    max_pair,min_pair=(-10**25,10**25) if tilt else (0,0)
    maxbeta=maxcb=0
    for cnt,q,r,B,A,cap,loss in reversed(groups):
        if reveal:
            bonus=loss
            assert bonus in (0,1)
            loss=0
            miss,R,beta=log(D-r,D),log(r,D-r),beta0
        else:
            miss,R,beta=prices(r,theta,loss)
        beta=min(cap,beta)
        cb=F+R-beta-up(loss*U,k)
        assert ca>0 and cb>0 and beta>0
        if reveal and bonus:
            assert 100*m*cb >= 69*(m-k)*U
        base=F+log(q,empty)+suffix+(cnt-1)*miss
        max_pair=max(max_pair,base-(cnt-1)*miss)
        min_pair=min(min_pair,base)
        maxbeta=max(maxbeta,beta)
        maxcb=max(maxcb,cb)
        suffix+=cnt*miss
        row=[cnt,base,miss,beta,cb]
        if reveal:
            row.append(bonus)
        for d,z,plus,minus in [B,A]:
            assert -len(quads)<=d<=0 or 30000<=d<=2000000
            assert 0<=z<=1000000,z
            row.extend([10*d,10*z,*(quads[-d-1] if d<0 else (0,0,0))])
            for side in [plus,minus]:
                assert all(0<=idx<indices and g>0 for idx,g in side)
                assert sum(g for _,g in side)<=4900000,side
                row.extend([len(side),*sum(side,[])])
        rows.append(row)
    charge=max(0,max_pair,max_pair-min_pair+maxbeta)+maxcb+ca
    if not tilt:
        assert charge<=160*U
    if partition:
        cost=0
        denominator = repeat_denominator(low, band)
        if reveal:
            charge+=2*U
            if identity:
                # Entropy of the sample less an upper bound on the
                # conditional entropy of all unidentified slots.
                fee+=t*(76*U+6*log(m*m,n*k)+(18*band*U)//10-102)
                cost=up(77*U*m*t,m-k+1)
                charge+=up(154*U,m-k+1)
        fee-=up(charge*m*comb(t,2),denominator)
    else:
        cost=up(charge*m*comb(t,2)*100,target*N) if tilt else 0
    data=[wt,t,ca,fee,cost,len(groups)]
    for row in reversed(rows):
        data.extend(row)
    return data

def verify(data):
    """Use the slot prices and a cached integer interval kernel."""
    with tempfile.TemporaryDirectory() as work:
        lib = Path(work)/"intervals.so"
        source = Path(__file__).with_suffix(".cpp")
        flags = ["-DCHORDS"] if chords else []
        if binary_blocks:
            flags.append("-DRATIONAL_TILT")
        if groups:
            flags.append("-DGROUPS")
        if jump:
            flags.append("-DJUMP")
            if coarse:
                flags.append("-DCOARSE")
                if range_lean:
                    flags.append("-DRANGE_SAMPLE")
                if simple_history:
                    flags.append("-DSIMPLE_HISTORY")
                if batch:
                    flags.append("-DBATCH")
        elif secant_groups:
            flags.append("-DSECANT_GROUPS")
            if check_groups:
                flags.append("-DCHECK_SECANTS")
        elif check_groups:
            flags.append("-DGROUP_CHECK")
        subprocess.run(["g++", *flags, "-std=c++17", f"-DMARKS={m}", "-O3", "-shared", "-fPIC",
                        "-fsanitize=undefined", "-fsanitize-undefined-trap-on-error",
                        str(source), "-o", str(lib)], check=True)
        kernel = ctypes.CDLL(str(lib))
        native = kernel.validate
        native.argtypes = [ctypes.c_void_p, ctypes.c_int64, ctypes.POINTER(ctypes.c_int64)]
        native.restype = ctypes.c_int64
        audit = None
        if batch:
            from radius_batch import Audit
            audit = Audit(kernel,shared_range)
        check_tree(data, native, audit)
        if audit:
            print(audit.endpoints, "endpoints in", audit.batches, "batches,", audit.squares, "packed squares")
        if cover_lean and not prune_cover:
            from radius_cover import check_cover, incidence_table
            check_cover(incidence_table(kernel),121 if middle else 180,10**10)
        if pipeline:
            if scalar_cover:
                from radius_cover import incidence_table
                selected = incidence_table(kernel)
            else:
                from radius_pipeline import replay
                selected = replay(kernel,middle,audit.leaves,audit.bounds,binary_blocks,prune_cover,m)
            if "--incidence" in sys.argv:
                path = Path(sys.argv[sys.argv.index("--incidence")+1])
                path.write_text(json.dumps([int(middle),len(audit.leaves),selected.tolist()]))
            if cover_lean and prune_cover:
                from radius_cover import check_cover
                check_cover(selected,len(audit.leaves),10**10)
            cell_flag = "--cells" if "--cells" in sys.argv else "--tilt-cells"
            if cell_flag in sys.argv:
                from radius_cover import incidence_table
                assert binary_blocks
                cells = sorted({(l,h) for l,h,_,_ in incidence_table(kernel).tolist()})
                path = Path(sys.argv[sys.argv.index(cell_flag)+1])
                path.write_text(json.dumps([int(middle),cells]))
        elif range_batch:
            from radius_range_batch import measure
            measure(kernel,middle,audit.leaves if shared_range else None)
        elif "--range-lean" in sys.argv:
            from radius_range_kernel import measure
            measure(kernel,middle)
        if batch_lean:
            from radius_batch_kernel import check_real
            check_real(*audit.example)
        if groups:
            stats = (ctypes.c_int64*5)()
            kernel.group_stats.restype = None
            kernel.group_stats(stats)
            print("accepted endpoints: slots groups runs splits zero", *stats)
        if jump:
            kernel.block_joins.restype = ctypes.c_int64
            print(kernel.block_joins(), "shared block joins across accepted endpoints")
            demand = (ctypes.c_int64*2)()
            kernel.projection_counts.restype = None
            kernel.projection_counts(demand)
            print("shared by frequency: full joins, powers only", *demand)
            if batch:
                from radius_batch import LANES
                kernel.packet_counts.restype = None
                kernel.packet_counts(demand,LANES)
                print("packed full joins, powers only", *demand)
            if coarse:
                kernel.range_count.restype = ctypes.c_int64
                kernel.correction_count.restype = ctypes.c_int64
                print(kernel.correction_count(), "correction coefficients at accepted endpoints")
                print(kernel.range_count(), "distinct group ranges across accepted cells")
        if chords:
            distinct = ctypes.c_int64()
            kernel.cover_size.restype = ctypes.c_int64
            count = kernel.cover_size(ctypes.byref(distinct))
            if audit:
                assert audit.endpoints == 2*count
            print(count, "certified intervals across leaves,", distinct.value, "distinct")


def check_tree(data, native, audit=None):
    leaves = total = cells = previous = 0
    if compact:
        weights = json.loads(Path(__file__).with_name("radius_middle.json").read_text())

    def visit(node, cuts):
        nonlocal leaves, total, cells
        if len(node)==4:
            i,c,left,right = node
            if partition and not cuts:
                assert i==0 and c==collision_cut(el)
            else:
                assert 1<=i<=T and 0<=c<=10**7
            visit(left,cuts+[(i,c,1)])
            visit(right,cuts+[(i,c,-1)])
            return
        assert not partition or cuts
        dual,terms = node
        if compact:
            row = weights[leaves]
            assert all(type(v) is int and 0 <= v <= 10**14 for v in row)
            dual = row[:len(dual)]
            terms = [[w, *term[1:]] for w, term in zip(row[len(dual):], terms, strict=True) if w]
        assert len(dual)==4+len(cuts) and min(dual)>=0 and len(cuts)<75
        values = [el,eh,len(cuts),*sum(map(list,cuts),[]),*dual]
        prepared=[]
        for term in terms:
            low=partition and cuts[0][2]>0
            if reveal or secant:
                prepared.append(prepare(term,len(cuts)+2,low=low,band=el))
            else:
                prepared.append(prepare(term,len(cuts)+2,low=low))
        if coarse:
            from radius_collect import collect
            values.extend(collect(prepared,k,m,middle))
        else:
            values.append(len(prepared))
            for term in prepared:
                values.extend(term)
        assert all(isinstance(z,(int,np.integer)) for z in values)
        arr = np.array(values,dtype=np.int64)
        visits = ctypes.c_int64()
        error = native(arr.ctypes.data,len(arr),ctypes.byref(visits))
        assert not error,(eh,leaves,error)
        if audit:
            audit.bounds.append((el,eh,cuts))
            audit.check(dual, values[3+3*len(cuts)+len(dual):], visits.value)
        leaves += 1
        total += len(terms)
        cells += visits.value

    for el,eh,tree in data:
        # Reveal proves a restriction only on the two outer ranges.
        if reveal and previous==8:
            assert el==27
        else:
            assert previous==el
        assert el<eh<=bands
        if reveal or secant:
            assert eh==el+1
        visit(tree,[])
        previous = eh
        print(eh,leaves,total,cells,flush=True)
    if compact:
        assert leaves == len(weights) == 318 and total == 1486
        other = 614
    elif coarse:
        layer = int(middle)
        assert (leaves,total) == (main.leaves[layer],main.trials[layer])
        other = 485 + 157 + 326 + main.trials[1-layer]
    elif sparse:
        assert (leaves,total) == ((121,270) if middle else (180,326))
        other = 485 + 157 + 326 + (326 if middle else 270)
    elif m in (64000,5600):
        assert (leaves,total) == ((318,1767) if middle else (559,3036))
        other = 1485 + 614 + (3036 if middle else 1767)
        other += 326 if core or middle else 3 + 923
    elif mesh_mode:
        other = 3575 + 2456 + 923 + (1747 if step_mode else 0)
    else:
        other = 1251 + (5651+2456 if reveal else 987+(1628 if ladder else 0)+41451)
    assert previous==bands and total+other < 65536
    print(m,"marks",leaves,"leaves",total,"trials",cells,"intervals")


if __name__=="__main__":
    if core or (middle and not compact):
        assert collision_cut(0) == cut*100000
        assert repeat_denominator(True,0) == low_count
        assert repeat_denominator(False,0) == count
    assert N>m and 1000*log(m*m,n*k)+(300 if middle or reveal else 270)*bands*U>0
    if not (middle or reveal or core):
        check(json.loads(Path(__file__).with_name(tilt_file).read_text()))
    if not reveal:
        rows = rows_for_chord()
        if not compact and not (middle or core):
            assert len(rows)==(63 if step_mode else 56 if mesh_mode else 45 if ladder else 23)
    if coarse:
        name = main.name+str(int(middle))
    else:
        name = {67200:"sparse0",5880:"sparse1",500:"reveal",5600:"rungs",5450:"rungs",
                67322:"slots",66000:"split",65000:"ladder",62500:"step",63000:"mesh",
                63500:"secant",64000:"partition"}[m]
    with gzip.open(Path(__file__).with_name(f"radius_{name}.jsonl.gz"),"rt") as source:
        verify(map(json.loads,source))
