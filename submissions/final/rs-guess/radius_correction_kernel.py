"""Profile corrected mean squares with witness coefficients and synthetic inputs."""
import gzip
import json
from pathlib import Path
from statistics import median

from radius_kernel import HEADER, profile

SOURCE = """
def maximum (a b : Nat) := Nat.add a (Nat.sub b a)
def corrected (a b : Nat) :=
  let q := Nat.div (Nat.add (maximum a b) 999999) 1000000
  Nat.mul 784253 (Nat.mul q q)

def field (i j : Nat) := Nat.add 15000000 (Nat.mul (Nat.add j 1) (Nat.mul 307 i))
def lower (i : Nat) := Nat.add 4000000 (Nat.mul i 71)
"""
SHIFT = 20000000
D = 10**6


def clips(node):
    if len(node)==4:
        yield from clips(node[2])
        yield from clips(node[3])
    else:
        for _,_,_,groups in node[1]:
            for g in groups:
                for d,z,plus,minus in g[3:5]:
                    if d:
                        yield 10*z,plus,minus


def sample(layer, count=32):
    path = Path(__file__).with_name(f"radius_coarse{layer}.jsonl.gz")
    with gzip.open(path) as source:
        rows = [s for _,_,t in map(json.loads,source) for s in clips(t)]
    return [rows[(2*j+1)*len(rows)//(2*count)] for j in range(count)]


def branch(z,terms,positive):
    # Shift the signed constraints, then combine the constant with the center.
    offset = SHIFT*sum(g for j,g in terms) + (-z if positive else z)*D
    left,right = str(max(offset,0)), str(max(-offset,0))
    if positive:
        left = f"(Nat.add {left} (Nat.mul 1000000 (Nat.add (lower i) 1)))"
    else:
        right = f"(Nat.add {right} (Nat.mul 1000000 (lower i)))"
    for j,g in terms:
        right = f"(Nat.add {right} (Nat.mul {g} (field i {j})))"
    return f"(Nat.sub {left} {right})"


def expected(i,row):
    z,plus,minus = row
    def corr(terms):
        return sum(g*(15000000+(j+1)*307*i-SHIFT) for j,g in terms)//D
    lo = 4000000+71*i
    q = max(0,lo+1-z-corr(plus),z-lo-corr(minus))
    return 784253*q*q


def measure(rows,n):
    source = HEADER+SOURCE
    for j,(z,plus,minus) in enumerate(rows):
        p = branch(z,plus,True)
        q = branch(z,minus,False)
        source += f"def term{j} (i : Nat) := corrected {p} {q}\n"
    body = "0"
    for j in range(len(rows)):
        body = f"(Nat.add (term{j} i) {body})"
    source += f"def row (i : Nat) := {body}\n"
    source += """def batch (n : Nat) :=
  Nat.rec (motive := fun _ => Nat) 0 (fun i acc => Nat.add acc (row i)) n
"""
    answer = sum(expected(i,s) for i in range(n) for s in rows)
    source += f"theorem checkBatch : batch {n} = {answer} := by decide +kernel\n"
    return profile(source)


if __name__ == "__main__":
    rows = sample(0)+sample(1)
    print(len(rows), "squares with", sum(len(p)+len(q) for _,p,q in rows), "coefficients")
    base = median(measure(rows,0))
    print("control", base, "ms",flush=True)
    for n in (32,64):
        times = measure(rows,n)
        print(n*len(rows), "calls", times, (median(times)-base)*1000/(n*len(rows)), "us/call",flush=True)
