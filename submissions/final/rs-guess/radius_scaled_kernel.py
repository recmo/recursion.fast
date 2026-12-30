"""Generate paired Lean reduction probes for the five errors alone."""
from radius_lift import corrections
from radius_scaled import M, errors, replay

# Encode signed results by adding a bias in the output units. This is
# a timing probe only. Each sampled value is checked against Python.
SCALED = """
def shifted (l h n : Nat) : Offsets :=
  let d := h-l
  let a := prev M l n
  let b := prev M h n
  let al := upper M a (n-1)
  let bh := upper M b (n-1)
  let p := a*(M-l)
  let P := al*(M-l)
  let q := b*(M-h)
  let Q := bh*(M-h)
  let U := n*d*al+Q-p
  let V := p-(Q+n*d*bh)
  let K := 2^40*M^3
  let A := K+n*d*P-(n*d*q+(M+n*l)*V)
  let B := K+(M+n*h)*U+n*d*Q-n*d*p
  let R := (n-1)*d
  let Y := fun x => max (l*x+(M-l)*K) (h*x+(M-h)*K)
  ⟨A, K+(2*M+(n-1)*h)*U+R*Q-R*p,
   K+R*P-(R*q+(2*M+(n-1)*l)*V),
   Y A+d*(M+n*l)*P-d*(M+n*h)*q,
   Y B+d*(M+n*h)*Q-d*(M+n*l)*p⟩
"""


def error_modules(count=1024):
    points = set()
    def collect(l,h,c,b,trials):
        points.update((l,h,t) for t in (c,b,*(t for t,*_ in trials)) if l and t>=2)
    replay(collect)
    points = sorted(points)
    assert 0 < count <= len(points)
    for name,fn in [('Rounded','natural'),('Scaled','shifted')]:
        mod = f'RadiusProbe{name}'
        rows = ['import RadiusAuxNatural','open RadiusHistory.AuxDebit.Floor',
                f'namespace {mod}', 'set_option maxHeartbeats 20000000',
                'set_option maxRecDepth 8192']
        if name=='Scaled':
            rows.append(SCALED)
        for i in range(count):
            l,h,t = points[len(points)*i//count]
            if name=='Rounded':
                vals=corrections(t,l,h)
            else:
                vals=[x+2**40*M**e for x,e in zip(errors(t,l,h),(3,3,3,4,4),strict=True)]
            fields=['subHit','addHit','subMarks','addMarks','subPairs']
            expr=' && '.join(f'Nat.beq v.{k} {x}' for k,x in zip(fields,vals,strict=True))
            rows.append(f'theorem t{i} : (let v := {fn} {l} {h} {t-1}; {expr}) = true := by decide +kernel')
        rows.append(f'end {mod}')
        yield mod, '\n'.join(rows)+'\n'


def power_modules():
    """Compare the two integer algorithms on exactly the same endpoint set."""
    from radius_aux_kernel import power_diagnostic
    points = set()

    def collect(l,h,c,b,trials):
        points.update((t-2,z) for t in (c,b,*(t for t,*_ in trials)) if t>=2 for z in (l,h))

    replay(collect,interpolate=True)
    points = sorted(points,key=lambda p:(p[1],p[0]))
    print(len(points),"powers at",len({z for _,z in points}),"endpoints")
    for blocks,method in enumerate(("Quick","Block")):
        for i in range(0,len(points),16384):
            name = f"Radius{method}Bench{i//16384}"
            code = power_diagnostic(points[i:i+16384],blocks=blocks)
            yield name,code.replace("def run",f"namespace {name}\ndef run")+f"end {name}\n"


def book_word(row):
    L,c,b,prices,k,m,n,debit,terms = row
    if b==0:
        assert not terms and prices[-1]==0
        b = 2
    def record(values):
        return "⟨"+",".join(map(str,values))+"⟩"
    trials = "["+",".join(map(record,terms))+"]"
    return record((k,m,n,L,debit,c,b,record(prices),trials))


def pair_modules(catalog,cells):
    """The actual endpoint lists with one complete check for each crossing."""
    ends = [[0] for _ in catalog]
    for l,h,i,_ in cells:
        assert ends[i][-1]==l and l<h<=M
        ends[i].append(h)
    for begin in range(0,len(catalog),32):
        name = f"RadiusPairRows{begin//32}"
        lines = ["import RadiusPairBook","import RadiusAuxTables",
                 "open RadiusHistory.AuxDebit RadiusHistory.AuxDebit.PairCheck",
                 f"namespace {name}","set_option maxHeartbeats 100000000",
                 "set_option maxRecDepth 8192"]
        for ix in range(begin,min(begin+32,len(catalog))):
            assert ends[ix][-1]==M<2**47
            word = sum(z<<(47*i) for i,z in enumerate(ends[ix]))
            L = catalog[ix][0]
            lines.append(f"def book{ix} : Book := {book_word(catalog[ix])}")
            lines.append(f"theorem valid{ix} : book{ix}.valid = true := by decide +kernel")
            lines.append(f"noncomputable def row{ix} : Row := book{ix}.row tab{L}")
            lines.append(f"theorem signs{ix} : valid tab{L} row{ix} {word:#x} "
                         f"{len(ends[ix])-1} = true := by decide +kernel")
            lines.append(f"theorem positive{ix} : row{ix}.Passes tab{L} := "
                         f"passes signs{ix} (by decide +kernel)")
        yield name,"\n".join(lines+[f"end {name}",""])


def routes_module(catalog):
    """Connect successive crossing rows, starting at two for every list."""
    from radius_arithmetic import log,U
    modules = [f"RadiusPairRows{i}" for i in range((len(catalog)+31)//32)]
    lines = ["import RadiusPairScalar", *("import "+s for s in modules),
             "open RadiusHistory.AuxDebit RadiusHistory.AuxDebit.PairCheck",
             "open "+" ".join(modules), "namespace RadiusPairRoutes", "open scoped Classical",
             "set_option maxHeartbeats 5000000", "set_option maxRecDepth 8192"]
    first = 0
    expected = 2
    for i,(L,c,b,_,k,m,n,_,_) in enumerate(catalog):
        assert c == expected
        if b:
            expected = b
            continue
        bits = 49 + L*log(n*k,m*m)//U
        indices = range(first,i+1)
        row = ",".join(f"book{j}" for j in indices)
        proof = "Or.inl ⟨rfl,rfl⟩"
        for j in reversed(indices):
            if j < i:
                proof = f"Or.inr {proof}"
            proof = f"⟨rfl,rfl,rfl,rfl,rfl,valid{j},positive{j},{proof}⟩"
        lines.extend([f"def books{first} : List Book := [{row}]",
                      f"theorem route{first} : Route tab{L} {k} {m} {n} {L} 2 books{first} := {proof}",
                      f"theorem test{first} : Threshold {k} {m} {n} {L} {bits} := by decide +kernel",
                      f"theorem bound{first} {{ι F : Type}} [Fintype ι] [Field F]",
                      f"    (sites : Fintype.card ι = {n}) (x : ι → F)",
                      f"    (upper : TrialBound x {k} {m} books{first}) :",
                      f"    RadiusShorten.AuxBound x Finset.univ {k} {m-k} {bits} :=",
                      f"  scalar_limit test{first} route{first} tab{L}_ok sites rfl x upper"])
        expected = 2
        first = i+1
    assert first == len(catalog)
    return "\n".join(lines+["end RadiusPairRoutes",""])
