"""Compare all common columns with Lean and profile the rational collision factor."""
import json
from statistics import median

from radius_kernel import HEADER, profile
from radius_pipeline import Y, TILT_DEGREE, TILT_SCALE, tilt_floor, cell_constants


def replay_source(files,wide=False):
    """Diagnostic equalities for all six common pairs, outside the certificate."""
    source = """import RadiusSite
open RadiusHistory
set_option maxRecDepth 8192
set_option exponentiation.threshold 8192
set_option maxHeartbeats 2000000
def check (k m n c l h : Nat) (s f a b d e S F A B D E : Int) : Bool :=
  let v := TiltFloor.columns c l h
  let z := Band.columns k m l h
  Site.support m n l h l == s && Site.freq k m l == f &&
  z.ll == a && z.ul == b && v.lowerLeft == d && v.upperLeft == e &&
  Site.support m n l h h == S && Site.freq k m h == F &&
  z.lh == A && z.uh == B && v.lowerRight == D && v.upperRight == E
"""
    checks = []
    layers = set()
    for path in files:
        i,cells = json.loads(path.read_text())
        assert type(i) is int and i in (0,1) and i not in layers
        layers.add(i)
        assert len(cells)==((558,544) if wide else (829,655))[i]
        k,m,n = (1556,5880,6029312) if i else (24838,67200,12582912)
        if wide:
            m = (70000,6100)[i]
        c = (278 if i else 389)*10**7
        for l,h in cells:
            assert type(l) is int and type(h) is int and 0<=l<h<=Y
            a,b = cell_constants(l,h,i,True,m)
            outputs = " ".join(f"({v})" for v in a+b)
            checks.append(f"check {k} {m} {n} {c} {l} {h} {outputs}")
        assert len(set(map(tuple,cells)))==len(cells)
    for j in range(0,len(checks),32):
        group = " &&\n    ".join(checks[j:j+32])
        source += f"theorem group{j} : ({group}) = true := by decide +kernel\n"
    return source


def benchmark(n):
    source = HEADER + f"""
def power (x : Nat) := Nat.pow x {TILT_DEGREE}
def value (c x : Nat) :=
  let b := {Y*TILT_DEGREE}
  Nat.div (Nat.mul {TILT_SCALE} (power b)) (power (b-3*c+3*x))
"""
    for j in range(n):
        peak = (389,278)[j%2]
        x = Y*j//(n-1)
        result = tilt_floor(x,peak)
        source += f"theorem at{j} : value {peak*(Y//1000)} {x} = {result} := by decide +kernel\n"
    times = profile(source)
    print(n,times,median(times)/n,"ms per floor",flush=True)


if __name__ == "__main__":
    for n in (32,128):
        benchmark(n)
