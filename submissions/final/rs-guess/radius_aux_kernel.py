"""Generate shared auxiliary debit tables and audit secant usage."""
import json
from pathlib import Path

from radius_lift import D, check, debit_table, lower_power


def collect(scores=None,cover=None,catalog=None):
    pairs=set()
    points=set()
    grid=set()
    crossing=-1
    for layer,n in enumerate((12582912,6029312)):
        cases=[]
        cells=total=uses=0

        def record(L,lo,hi,lines,c,b,terms,score):
            nonlocal cells,uses,crossing,end
            if lo==0:
                assert end==D
                crossing+=1
                if catalog is not None:
                    k=row[1]
                    m=k+row[0]
                    _,mix,*dual=row[3][crossing-start-1]
                    assert [tuple(r[:2]) for r in terms]==[(t,w) for t,_,w in mix]
                    offers=[(t,w*A//t,w*beta//t,w*C//t,w*fee)
                            for t,w,A,beta,C,fee in terms]
                    catalog.append((L,n,k,m,c,b,dual,offers))
                end=0
            assert lo==end and lo<hi<=D
            assert (c,b)==brackets[crossing-start-1]
            end=hi
            if cover is not None:
                cover.append((lo,hi,crossing,0))
            if scores is not None:scores.append(score)
            cells+=1
            uses+=len(lines)
            pairs.update((L,x,y) for x,y in lines)
            grid.add((lo,hi))
            if not lo:
                if b>=2:
                    points.add((b-2,hi))
                return
            lengths={c,b}
            for t,*_ in terms:
                lengths.add(t)
            points.update((t-2,z) for t in lengths if t>=2 for z in (lo,hi))

        rows=json.loads(Path(__file__).with_name(f"radius_blocks{layer}.json").read_text())
        for row in rows:
            if row[0]>=(39162,4044)[layer]:
                continue
            start=crossing
            end=D
            boundaries=[1]+[r[0] for r in row[3]]
            brackets=list(zip(boundaries,boundaries[1:]))
            cap,num=check(row,cases,True,n,blocks=True,record=record)
            assert end==D and crossing-start==len(row[3])
            cases.append((*row[:2],cap))
            pairs.add((row[2],0,0))
            total+=num
        assert (len(cases),total,cells)==((20,485,19707),(8,157,5653))[layer]
        assert crossing+1==(375,503)[layer]
        print("layer",layer,"accepted cells",cells,"secant uses",uses,flush=True)
    assert crossing==502
    assert len(pairs)==7464 and {L for L,_,_ in pairs}=={80,120,140}
    assert len(grid)==2222 and len(points)==57242
    print("distinct pairs",len(pairs),"intervals",len(grid),"powers",len(points))
    return sorted(points)


def cover_module(rows):
    from radius_cover import cover_rows
    from radius_kernel import HEADER
    term,nodes=cover_rows(rows,503,D)
    print("auxiliary cover nodes",nodes,flush=True)
    return "import RadiusCover\n"+HEADER+f"""
namespace RadiusAuxCover
open RadiusCover
def tree : Tree := {term}
theorem complete : covered tree = 2^503-1 := by decide +kernel
end RadiusAuxCover
"""


def generate():
    lines = ["import RadiusAuxInteger", "namespace RadiusHistory.AuxDebit",
             "set_option maxRecDepth 8192", "set_option maxHeartbeats 2000000"]
    for L in (80,120,140):
        word=sum(d << (44*i) for i,d in enumerate(debit_table(L)))
        lines.extend([
            f"def tab{L} : Nat := {word:#x}",
            f"theorem tab{L}_ok : validTable tab{L} {L} 1025 = true := by decide +kernel",
            f"noncomputable def line{L} {{i j : Nat}} (lo : i ≤ j) (hi : j ≤ 1024) :",
            f"    Line (1/({L}:ℝ)/4) :=",
            f"  line (by decide) (by decide) (table_pair tab{L}_ok lo hi)",
            f"#print axioms tab{L}_ok",
        ])
    return "\n".join(lines+["end RadiusHistory.AuxDebit",""])


def power_diagnostic(points, *, blocks=False):
    source="""import RadiusAuxZero
open RadiusHistory.AuxDebit.Floor
set_option maxHeartbeats 20000000
set_option maxRecDepth 8192
def run (t n : Nat) :=
  Nat.rec (motive := fun _ => Bool) true (fun i a =>
    let w := Nat.shiftRight t (Nat.mul 112 i)
    let e := Nat.mod w 32768
    let x := Nat.mod (Nat.shiftRight w 15) 140737488355328
    let v := Nat.mod (Nat.shiftRight w 62) 140737488355328
    a && Nat.beq (quick x e) v) n
"""
    if blocks:
        from radius_scaled import block_power
        compute = block_power
        source = source.replace("import RadiusAuxZero", "import RadiusPowerBlock").replace(
            "RadiusHistory.AuxDebit.Floor","RadiusHistory.AuxDebit.Block").replace(
            "(quick x e)",f"(lower {D} x e)")
    else:
        compute = lower_power
    for i in range(0,len(points),64):
        w=0
        batch=points[i:i+64]
        for j,(e,x) in enumerate(batch):
            v=compute(e,x)
            assert 0<=e<2**15 and 0<=x<=D and 0<=v<=D<2**47
            w+=(e+(x<<15)+(v<<62))<<(112*j)
        source+=f"theorem batch{i} : run {w:#x} {len(batch)} = true := by decide +kernel\n"
    return source


def power_modules(points):
    for i in range(0,len(points),16384):
        name=f"RadiusAuxBench{i//16384}"
        code=power_diagnostic(points[i:i+16384])
        yield name,code.replace("def run",f"namespace {name}\ndef run")+f"end {name}\n"


def pack_score(score):
    """Shift the constant and both inputs, keeping the coefficients unsigned."""
    base,weights,left,right=score
    assert len(weights)<32 and abs(base)<2**168
    word=len(weights)+((base+2**168)<<5)
    for i,(w,x,y) in enumerate(zip(weights,left,right,strict=True)):
        assert 0<=w<2**96 and -2**63<=x<2**63 and -2**63<=y<2**63
        term=w+((x+2**63)<<96)+((y+2**63)<<160)
        word+=term<<(174+224*i)
    return word


def score_modules(scores):
    """The columns are diagnostic inputs. They are not submission data."""
    for i in range(0,len(scores),4096):
        name=f"RadiusAuxScores{i//4096}"
        lines=["import RadiusAuxDot",f"namespace {name}","open RadiusAuxDot",
               "set_option maxHeartbeats 20000000","set_option maxRecDepth 8192"]
        batch=scores[i:i+4096]
        for j in range(0,len(batch),16):
            expr=" &&\n    ".join(f"check {pack_score(v):#x}" for v in batch[j:j+16])
            lines.append(f"theorem batch{j} : ({expr}) = true := by decide +kernel")
        yield name,"\n".join(lines+[f"end {name}",""])


def direct_sample(catalog,cover):
    """Time the exact integer checker on a reproducible 133-cell sample."""
    from math import isqrt
    rows=["import RadiusAuxCell","import RadiusAuxTables",
          "open RadiusHistory.AuxDebit RadiusHistory.AuxDebit.Floor",
          "namespace RadiusAuxDirect",
          "set_option maxHeartbeats 20000000","set_option maxRecDepth 8192"]
    indices=[0,1,19999,25359,*range(87,len(cover),197)]
    for j,index in enumerate(indices):
        l,h,idx,_=cover[index]
        L,n,k,m,c,b,dual,offers=catalog[idx]
        debit=isqrt((D*D+L-1)//L)+1
        rows.append(f"def q{j} : Nat → Offer")
        for t,(r,a,v,g,f) in enumerate(offers):
            rows.append(f"  | {t} => ⟨{r},{a},{v},{g},{f},0⟩")
        rows.append("  | _ => ⟨0,0,0,0,0,0⟩")
        ds=",".join(map(str,dual))
        rows.append(f"theorem pilot{j} : checkCell (Finset.range {len(offers)}) q{j} "
                    f"⟨{ds}⟩ {k} {m} {n} {c} {b} {debit} {l} {h} tab{L} = true := by decide +kernel")
    return "\n".join(rows+["end RadiusAuxDirect",""])


if __name__=="__main__":
    collect()
