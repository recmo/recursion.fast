"""Generate one Lean protocol per distinct auxiliary trial."""
from fractions import Fraction
import json
from pathlib import Path

from radius_arithmetic import log, U
from radius_shortening import Paths


def record(*fields):
    return "⟨"+",".join(map(str,fields))+"⟩"


def ticket(gen,n,tilt,f,raw):
    t,_,A,beta,C,fee = raw
    q = min(Fraction(9,10),Fraction(19*t*gen.m,100*n))
    r = min(Fraction(3,4),Fraction(f,t))
    u,v = q.numerator,q.denominator-q.numerator
    a,d = r.numerator,r.denominator-r.numerator
    z = (d+a)**t-d**(t-1)*(d+t*a)
    inverse = 64*U+log(d,a)
    slope,path = gen.witness(tilt,inverse,0,beta)
    assert beta == slope
    return record(record(t,0,A,beta,C,fee),u,v,d,a,64*U+log(v,u+v),
                  64*U+log(u*a*a*d**(t-2),v*z),64*U+log(a,d),inverse,path)


def modules(catalog):
    start = 0
    for layer,n in enumerate((12582912,6029312)):
        rows = json.loads(Path(__file__).with_name(f"radius_crossing{layer}.json").read_text())
        offset = start
        name = f"RadiusPairTrial{layer}"
        lines = ["import RadiusPairBundle","import RadiusPairRoutes",f"import RadiusWitness{layer}",
                 f"namespace {name}","noncomputable section",
                 "open RadiusShorten RadiusHistory.AuxDebit.PairCheck RadiusPairRoutes",
                 "set_option maxHeartbeats 100000000","set_option maxRecDepth 8192"]
        header = lines.copy()
        previous = []
        total = 0
        chunk = 0
        for g,k,L,brackets in rows:
            gen = Paths(k,g+k,previous)
            tilt = (log(2**64,k)-15*U)//49
            rank,factor = log(k),log(2**64,2*k)
            bits = 49+L*log(n*k,(g+k)**2)//U
            ws = {}
            for j,(b,mix,*_) in enumerate(brackets):
                ell,_,stop,_,degree,m,sites,_,terms = catalog[start+j]
                assert (ell,stop,degree,m,sites) == (L,b,k,k+g,n)
                for (t,f,w),raw in zip(mix,terms,strict=True):
                    assert [t,w] == list(raw[:2])
                    if (t,f) not in ws:
                        ws[t,f] = ticket(gen,n,tilt,f,raw)
            total += len(ws)
            check = "RadiusLog.check "+" ".join(f"RadiusWitness{layer}.tab{i}" for i in range(3))
            params = record(k,"["+",".join(record(*p) for p in previous)+"]",check)
            lines.extend([f"namespace R{start}",*gen.defs,
                          f"def batch : Batch := {record(params,n,g,tilt,rank,factor)}",
                          "def tickets : List Ticket := ["+",".join(ws.values())+"]",
                          "theorem ready : batch.Checks := by decide +kernel",
                          "theorem verified : (tickets.all fun w => decide (w.Checks batch)) = true := by decide +kernel",
                          f"theorem coverage : coversTrials tickets books{start} = true := by decide +kernel",
                          "def bundle : Bundle := ⟨batch,soundTables _ _ RadiusWitness"+str(layer)+".table_ok,ready,tickets,verified⟩",
                          f"end R{start}"])
            start += len(brackets)
            previous.append((g,k,bits))
            if len(previous)%4 == 0 or len(previous) == len(rows):
                yield f"{name}Part{chunk}","\n".join(lines+["end",f"end {name}",""])
                chunk += 1
                lines = header.copy()
        assert total == (334,124)[layer]
        yield chain_module(layer,offset,rows)

    assert start == len(catalog)


def all_rows(proofs):
    result = "(fun _ h => False.elim (List.not_mem_nil h))"
    for proof in reversed(list(proofs)):
        result = f"(List.forall_mem_cons.mpr ⟨{proof},{result}⟩)"
    return result


def chain_module(layer,offset,rows):
    n,count = ((12582912,334),(6029312,124))[layer]
    name = f"RadiusPairProof{layer}"
    prefix = f"RadiusPairTrial{layer}"
    starts = []
    for _,_,_,brackets in rows:
        starts.append(offset)
        offset += len(brackets)
    lines = ["import RadiusPairChain",
             *(f"import {prefix}Part{i}" for i in range((len(rows)+3)//4)),
             f"namespace {name}","noncomputable section",
             f"open RadiusShorten RadiusHistory.AuxDebit RadiusHistory.AuxDebit.PairCheck RadiusPairRoutes {prefix}",
             "open scoped Classical","set_option maxHeartbeats 10000000","set_option maxRecDepth 8192"]
    tail = "[]"
    for i in reversed(starts):
        lines.append(f"def rest{i} := R{i}.bundle.protocols ++ {tail}")
        tail = f"rest{i}"
    lines.append(f"def protocols := {tail}")
    lines.extend([f"theorem count : protocols.length = {count} := by",
                  "  simp only [protocols,"+",".join(f"rest{i}" for i in starts)+
                  ",List.length_append,Bundle.length,List.length_nil]",
                  "  decide +kernel",
                  "variable {ι F : Type} [Fintype ι] [Field F] [Fintype F]",
                  "theorem rare (field : Fintype.card F = 2^64) :",
                  "    ((Protocol.exceptions ι F protocols).card : ℝ) * 2^280 ≤",
                  f"      {count} * (Fintype.card (ι → F):ℝ) := by",
                  "  have h := Protocol.union_bound (ι:=ι) protocols field",
                  "  rw [count] at h","  norm_num only [Nat.cast_ofNat] at h","  exact h",
                  f"theorem auxiliary (sites : Fintype.card ι = {n}) (field : Fintype.card F = 2^64)",
                  "    (x : ι → F)",
                  "    (safe : x ∉ Protocol.exceptions ι F protocols) :",
                  f"    ∀ row ∈ RadiusWitness{layer}.auxiliary, AuxBound x Finset.univ row.j row.gap row.bits := by"])
    proved = {}
    for j,(i,(gap,k,L,_)) in enumerate(zip(starts,rows,strict=True)):
        tail = f"rest{starts[j+1]}" if j+1 < len(starts) else "[]"
        lines.append(f"  obtain ⟨ok{i},safe⟩ := separate R{i}.bundle.protocols {tail} safe")
        lines.append(f"  have h{i} := R{i}.bundle.finish test{i} route{i} tab{L}_ok R{i}.coverage "
                     f"field sites (by decide) ok{i} {all_rows(proved.values())}")
        proved[gap,k] = f"h{i}"
    lines.append("  exact "+all_rows(proved[key] for key in sorted(proved)))
    return name,"\n".join(lines+["end",f"end {name}",f"#print axioms {name}.auxiliary",""])


def main_module(wide, *, masks=False, scalar=False):
    body = Path(__file__).with_name("RadiusPairMain.lean.in").read_text()
    from radius_profile import profile
    counts = profile(wide).protocols
    module = "RadiusPaid" if masks else "RadiusCellLeaf"
    if scalar:
        module = "RadiusScalarTables"
        body = body.replace(" (test : @TEST@)","").replace("@CELLS@","allCells")
    imports = f"import {module}\nimport RadiusPairProof0\nimport RadiusPairProof1\n"
    body = body.replace("@TEST@","PaidTests" if masks else "CellsCertified")
    body = body.replace("@CELLS@","paid_cells test" if masks else "test")
    return imports+"".join(body.replace("@L@",str(i)).replace("@COUNT@",str(counts[i]))
                            .replace("@BITS@",str((80,77)[i])) for i in range(2))


def list_module(wide):
    body = Path(__file__).with_name("RadiusPairList.lean.in").read_text()
    from radius_profile import profile
    counts = profile(wide).protocols
    return "import RadiusPairMain\n"+"".join(
        body.replace("@L@",str(i)).replace("@COUNT@",str(counts[i]))
            .replace("@BITS@",str((80,77)[i])) for i in range(2))
