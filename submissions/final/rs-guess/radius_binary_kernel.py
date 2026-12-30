"""Measure the binary pair recurrence in Lean, checking every checksum."""
from statistics import median

from radius_batch import LANES, PLACES
from radius_binary_blocks import DIAG, MASK, MIRROR, OFFSET, SHIFT, Y, Z
from radius_join_kernel import SOURCE
from radius_kernel import HEADER, profile


def checksum(n,point,full):
    x,y = (Y-point)*Z//Y,point*Z//Y
    s,t = x,y
    u,v = 0,0
    for i in range(n):
        r,w = u+(s<<i),v+(t<<i)
        u,v = u+x*r//Z,v+(x*w+y*r)//Z
        s,t = s+x*s//Z,t+(x*t+y*s)//Z
        x,y = x*x//Z,2*x*y//Z
    return x+y+(s+t+u+v if full else 0)


def benchmark(n,full,count=12):
    code = SOURCE[:SOURCE.index("def mulM")]+f"""
def aligned (x : Nat) :=
  let d := Nat.land (Nat.shiftRight x {SHIFT}) {hex(DIAG)}
  Nat.land (Nat.shiftRight (Nat.mul d {hex(MIRROR)}) {OFFSET}) {hex(MASK)}
def mulM (a b : Mass) : Mass :=
  ⟨aligned (Nat.mul a.x b.x), aligned (Nat.add (Nat.mul a.x b.y) (Nat.mul a.y b.x))⟩
"""
    code += SOURCE[SOURCE.index("structure Blk"):SOURCE.index("def checksum")].replace(
        "twice (bias : Nat)","twice").replace("mulM bias","mulM")
    extra = " + b.sum.x + b.sum.y + b.weighted.x + b.weighted.y" if full else ""
    source = HEADER+code+f"""
def total (steps x y : Nat) : Nat :=
  let p : Mass := ⟨x,y⟩
  let init : Blk := ⟨1,p,p,⟨0,0⟩⟩
  let b := Nat.rec (motive := fun _ => Blk) init (fun _ a => twice a) steps
  b.last.x + b.last.y{extra}
"""
    for j in range(count):
        points = [(j*LANES+i+40)*100001 for i in range(LANES)]
        def packed(f):
            return hex(sum(f(z)*p for z,p in zip(points,PLACES,strict=True)))
        x = packed(lambda z:(Y-z)*Z//Y)
        y = packed(lambda z:z*Z//Y)
        want = packed(lambda z:checksum(n,z,full))
        source += f"theorem t{j} : total {n} {x} {y} = {want} := by decide +kernel\n"
    return profile(source)


if __name__ == "__main__":
    for full in (False,True):
        for n in (0,6,12):
            times = benchmark(n,full)
            if n==0:
                control = median(times)
            print("full" if full else "power",n,times,
                  (median(times)-control)/(12*n) if n else 0,"ms/join",flush=True)
