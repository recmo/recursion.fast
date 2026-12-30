"""Generate typed Lean witnesses for the two main trees from compact group literals."""
import gzip
import json
from pathlib import Path
import subprocess
import tempfile
import time

from radius_arithmetic import U, log, up
from radius_shortening import Generator
from radius_log_table import TABLES

HEADER = """
set_option maxHeartbeats 20000000
set_option maxRecDepth 8192
namespace RadiusWitness
noncomputable section
open RadiusShorten

open RadiusSlotWord

structure Group where
  count : Nat
  pairMass : Nat
  lateMass : Nat
  two : Nat
  one : Nat
  cap : Nat
  loss : Nat
  pairLog : Nat
  missLog : Nat
  oddsLog : Nat
  inverseLog : Nat
  beta : Nat
  route : Route

def unpack (n two one : Nat) (path : Route) : Group :=
  ⟨bits n 0 16, bits n 16 48, bits n 64 32, two, one,
   bits n 96 32, bits n 128 16, bits n 144 32, bits n 176 32, bits n 208 32,
   bits n 240 32, bits n 272 32, path⟩

structure Trial where
  weight : Nat
  length : Nat
  width : Nat
  fieldLog : Nat
  inverseRankLog : Nat
  emptyLog : Nat
  tilt : Nat
  limits : Grouped.Limits
  groups : List Group

def Group.bid (g : Group) : Grouped.Bid :=
  ⟨g.count,g.pairMass,g.lateMass,g.beta,g.loss,g.pairLog,g.missLog,g.oddsLog⟩

def Trial.capped (t : Trial) :=
  Grouped.checkLimits t.limits degree t.fieldLog t.inverseRankLog (t.groups.map Group.bid)

inductive Node where
  | leaf (dual : List Nat) (trials : List Trial)
  | split (index threshold : Nat) (left right : Node)
structure Band where
  lo : Nat
  hi : Nat
  root : Node

def massOK (t : Nat) : List Group → Nat → Nat → Bool
  | [], i, mass => Nat.beq i t && Nat.blt 0 mass && Nat.blt mass 1000000000000000
  | g::gs, i, mass =>
    let rows := g.count * (2*i+g.count-1) / 2
    Nat.blt 0 g.count && Nat.blt 0 g.pairMass &&
    Nat.blt 0 g.lateMass && Nat.blt g.lateMass 100000000 &&
    massOK t gs (i+g.count) (mass+g.pairMass*rows)

def groupLogs (empty : Nat) (g : Group) : Bool :=
  let checkRatio := fun a b p => RadiusLog.check tab0 tab1 tab2 (Nat.shiftLeft a 64) b p
  let d := Nat.sub 100000000 g.lateMass
  checkRatio g.pairMass empty g.pairLog &&
  checkRatio d 100000000 g.missLog &&
  checkRatio g.lateMass d g.oddsLog &&
  checkRatio d g.lateMass g.inverseLog

def prices (t : Trial) : Bool :=
  let mass := t.groups.foldl (fun (acc : Nat × Nat) g =>
    let rows := g.count * (2*acc.1+g.count-1) / 2
    (acc.1+g.count,acc.2+g.pairMass*rows)) (1,0)
  let empty := 1000000000000000 - mass.2
  params.check (2^64) (degree+t.width) t.fieldLog &&
  params.check (Nat.shiftLeft t.width 64) (2^64) t.inverseRankLog &&
  params.check (Nat.shiftLeft empty 64) 1000000000000000 t.emptyLog &&
  t.groups.all (groupLogs empty)

def allCaps : Node → Bool
  | .leaf _ terms => terms.all Trial.capped
  | .split _ _ l r => allCaps l && allCaps r

def allPrices : Node → Bool
  | .leaf _ terms => terms.all prices
  | .split _ _ l r => allPrices l && allPrices r

def credits (t : Trial) : Bool :=
  Nat.blt 0 t.width && Nat.ble t.tilt U && params.check (2^64) t.width (15*U+49*t.tilt) &&
  t.groups.all fun g =>
    Nat.blt 0 g.lateMass && Nat.blt g.lateMass 100000000 &&
    Nat.blt 0 g.beta && Nat.ble g.beta g.cap && Nat.beq g.route.stop excess &&
    routeOK params t.tilt g.inverseLog g.loss g.beta g.route

def allCredits : Node → Bool
  | .leaf _ terms => terms.all credits
  | .split _ _ l r => allCredits l && allCredits r


def GoodTrial (t : Trial) : Prop :=
  0 < t.width ∧ t.tilt ≤ U ∧ RadiusLog.Bound U (2^64) t.width (15*U+49*t.tilt) ∧
  ∀ g ∈ t.groups, 0 < g.lateMass ∧ g.lateMass < 100000000 ∧ 0 < g.beta ∧ g.beta ≤ g.cap ∧
    ∀ x ≤ excess, ExactCredit params t.tilt g.loss g.beta
      (100000000-g.lateMass) g.lateMass x

theorem good_trial (t : Trial) (hp : prices t = true) (hc : credits t = true) :
    GoodTrial t := by
  have sound : Sound params := soundTables degree auxiliary table_ok
  simp only [credits,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq,List.all_eq_true] at hc
  refine ⟨hc.1.1.1,hc.1.1.2,sound _ _ _ hc.1.2,?_⟩
  intro g hg
  have valid := hc.2 g hg
  simp only [Nat.beq_eq] at valid
  have pos := valid.1.1.1.1
  refine ⟨pos.1,pos.2,valid.1.1.1.2,valid.1.1.2,?_⟩
  intro x hx
  simp only [prices,Bool.and_eq_true,List.all_eq_true] at hp
  have logs := hp.2 g hg
  simp only [groupLogs,Bool.and_eq_true] at logs
  have price : Priced (biased (100000000-g.lateMass) g.lateMass) g.inverseLog :=
    sound _ _ _ logs.2
  apply unbias hc.1.1.2
  apply route_sound sound hc.1.1.2 _ pos.1 price g.route valid.2
  · rw [valid.1.2]; exact hx
  · change 0 < (100000000-g.lateMass) <<< 64
    rw [Nat.shiftLeft_eq]
    exact Nat.mul_pos (Nat.sub_pos_of_lt pos.2) (Nat.two_pow_pos _)

def GoodTree : Node → Prop
  | .leaf _ terms => ∀ t ∈ terms, GoodTrial t
  | .split _ _ l r => GoodTree l ∧ GoodTree r

theorem good_tree (n : Node) (hp : allPrices n = true) (hc : allCredits n = true) :
    GoodTree n := by
  induction n with
  | leaf _ terms =>
    simp only [allPrices,allCredits,List.all_eq_true] at hp hc
    exact fun t ht => good_trial t (hp t ht) (hc t ht)
  | split _ _ l r il ir =>
    simp only [allPrices,allCredits,Bool.and_eq_true] at hp hc
    exact And.intro (il hp.1 hc.1) (ir hp.2 hc.2)

def valid (limit : Nat) : Node → Nat → Bool
  | .leaf dual terms, n =>
    Nat.beq dual.length (4+n) &&
    terms.all fun t =>
      Nat.blt 0 t.weight && Nat.ble 3 t.length && Nat.ble t.length limit &&
      Nat.ble 2 t.width && Nat.blt t.width (2^49) &&
      massOK t.length t.groups 1 0
  | .split i c l r, n =>
    Nat.ble i limit && Nat.ble c 10000000 &&
    valid limit l (n+1) && valid limit r (n+1)

def trialCount : Node → Nat
  | .leaf _ terms => terms.length
  | .split _ _ l r => trialCount l + trialCount r

def leafCount : Node → Nat
  | .leaf _ _ => 1
  | .split _ _ l r => leafCount l + leafCount r

def groupCount : Node → Nat
  | .leaf _ terms => terms.foldl (fun s t => s + t.groups.length) 0
  | .split _ _ l r => groupCount l + groupCount r

def total (f : Node → Nat) (xs : List Band) : Nat :=
  xs.foldl (fun s b => s + f b.root) 0
"""


def seq(items):
    return "["+",".join(items)+"]"


def constructor(*fields):
    return "⟨"+",".join(map(str,fields))+"⟩"


def packed(fields):
    word = offset = 0
    for value, width in fields:
        if not 0 <= value < 1 << width:
            raise ValueError(f"{value} does not fit in {width} bits")
        word |= value << offset
        offset += width
    return hex(word)


def slot(data):
    d,z,p,q = data
    fields = [(d+256,20),(z,20),(len(p),3),(len(q),3)]
    for i,g in p+q:
        fields.extend(((i,4),(g,23)))
    return packed(fields)


def group(data,empty,gen,tilt):
    count,q,r,two,one,cap,loss = data
    d = 10**8-r
    prices = [log(a,b)+64*U for a,b in ((q,empty),(d,10**8),(r,d),(d,r))]
    beta,route = gen.witness(tilt,prices[-1],loss,cap)
    fields = [(count,16),(q,48),(r,32),(cap,32),(loss,16)]
    fields.extend((v,32) for v in (*prices,beta))
    word = f"unpack {packed(fields)} {slot(two)} {slot(one)} {route}"
    return word, (count, *(x-64*U for x in prices[:3]), beta, loss)


def limits(rows, field, k):
    """The verifier checks both ends of each group against these three integers."""
    suffix = 0
    bounds = []
    for count,pair,miss,odds,beta,loss in reversed(rows):
        last = field + pair + suffix
        bounds.append((last,last+(count-1)*miss,beta,field+odds-beta-up(loss*U,k)))
        suffix += count*miss
    last,first,beta,clip = zip(*bounds)
    high = max(last)
    return constructor(f"({high})",max(0,high,high-min(first)+max(beta)),max(clip))


def algebra():
    return "\n".join(Path(__file__).with_name(f"Radius{name}.lean").read_text()
                     for name in ("Log","Shorten","Credit","Unbias","Tilt","SlotWord"))


def generate(layer,shared=False,wide=False):
    table = "".join(f"def tab{i} : Nat := {hex(t)}\n" for i,t in enumerate(TABLES))
    table += "theorem table_ok : RadiusLog.validTables tab0 tab1 tab2 = true := by decide +kernel\n"
    gen = Generator(layer,wide)
    sites = (12582912,6029312)[layer]
    table += f"def sites : Nat := {sites}\n"
    table += gen.parameters()
    table += "def params : Params := ⟨degree, auxiliary, RadiusLog.check tab0 tab1 tab2⟩\n"
    parts = ["import RadiusAlgebra\nimport RadiusBids\n" if shared else
             algebra()+"\n"+Path(__file__).with_name("RadiusBids.lean").read_text(),
             HEADER.replace("namespace RadiusWitness",f"namespace RadiusWitness{layer}")
                   .replace("structure Group",table+"structure Group")]
    counter = 0

    def trial(value):
        nonlocal counter
        w,t,width,groups = value
        empty = 10**15
        i = 1
        for r,q,*_ in groups:
            empty -= q*r*(2*i+r-1)//2
            i += r
        tilt = (log(1<<64,width)-15*U)//49
        rates = (log(1<<64,gen.k+width), log(width,1<<64)+64*U,
                 log(empty,10**15)+64*U)
        words,rows = zip(*(group(g,empty,gen,tilt) for g in groups))
        term = constructor(w,t,width,*rates,tilt,limits(rows,rates[0],gen.k),seq(words))
        name = f"t{counter}"
        parts.append(f"def {name} : Trial := {term}\n")
        counter += 1
        return name

    def node(value):
        if len(value)==2:
            dual,trials = value
            return f"(.leaf {seq(map(str,dual))} {seq(map(trial,trials))})"
        i,c,l,r = value
        return f"(.split {i} {c} {node(l)} {node(r)})"

    from radius_profile import profile
    params = profile(wide)
    kind = params.name
    path = Path(__file__).with_name(f"radius_{kind}{layer}.jsonl.gz")
    with gzip.open(path) as src:
        bands = seq(constructor(a,b,node(t)) for a,b,t in map(json.loads,src))
    parts.insert(2,"".join(gen.defs))
    parts.append(f"def bands : List Band := {bands}\n")
    counts = tuple(zip(params.leaves,params.trials,params.groups,strict=True))
    for f,n in zip(("leafCount","trialCount","groupCount"),
                   counts[layer],strict=True):
        parts.append(f"theorem {f}_ok : total {f} bands = {n} := by decide +kernel\n")
    limit = (2200,6250)[layer]
    parts.append(f"theorem valid_ok : bands.all (fun b => valid {limit} b.root 0) = true := by decide +kernel\n")
    parts.append("theorem caps_ok : bands.all (fun b => allCaps b.root) = true := by decide +kernel\n")
    parts.append("theorem prices_ok : bands.all (fun b => allPrices b.root) = true := by decide +kernel\n")
    parts.append("theorem credits_ok : bands.all (fun b => allCredits b.root) = true := by decide +kernel\n")
    parts.append("""
theorem all_good : ∀ b ∈ bands, GoodTree b.root := by
  intro b hb
  exact good_tree b.root (List.all_eq_true.mp prices_ok b hb)
    (List.all_eq_true.mp credits_ok b hb)
""")
    parts.append(f"end\nend RadiusWitness{layer}\n#print axioms RadiusWitness{layer}.all_good\n")
    return "".join(parts)


def check(layer,wide=False):
    code = generate(layer,wide=wide)
    print("layer",layer,"Lean bytes",len(code.encode()),flush=True)
    with tempfile.TemporaryDirectory() as work:
        path = Path(work)/"Witness.lean"
        path.write_text(code)
        start = time.monotonic()
        subprocess.run(["lean","-j1",path.name,"-o","Witness.olean"],cwd=work,check=True)
        print("elapsed",round(time.monotonic()-start,2),"s, olean bytes",
              path.with_suffix(".olean").stat().st_size,flush=True)


if __name__=="__main__":
    for layer in (0,1):
        import sys
        check(layer,"--wide" in sys.argv)
