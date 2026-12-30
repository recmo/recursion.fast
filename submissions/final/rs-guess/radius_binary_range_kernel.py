"""Profile matched range packets with decimal and binary block inputs."""
from statistics import median

from radius_batch import LANES
from radius_binary_blocks import DIAG, MASK, MIRROR, OFFSET, SHIFT, Z
from radius_kernel import profile
from radius_pipeline import Pipeline
from radius_range_batch import lean_source, evaluate, Y


def source(direct=True):
    code = lean_source(direct)
    scale = "P" if direct else "U"
    a = code.index("def endpointOK")
    b = code.index("  let idx :=",a)
    return code[:a]+f"""
def aligned (x : Nat) :=
  let d := Nat.land (Nat.shiftRight x {SHIFT}) {hex(DIAG)}
  Nat.land (Nat.shiftRight (Nat.mul d {hex(MIRROR)}) {OFFSET}) {hex(MASK)}
def low (x : Nat) := Nat.land (Nat.shiftRight (x⊠{scale}) {SHIFT}) {hex(MASK)}
def high (x e : Nat) :=
  Nat.land (Nat.shiftRight (x⊠{scale} ⊞ (e⊠{scale} ⊞ {Z-1})⊠E) {SHIFT}) {hex(MASK)}
def endpointOK (b r g2 g3 rate2 rate1 eta
    x y s t c d firstMiss firstOne lastMiss lastOne
    idxW b2 t2 l2 h2 v2 b1 t1 l1 h1 v1 : Nat) :=
  let e := 4⊠b⊟2
  let firstE := 4⊠(b⊟r⊞1)⊟2
  let first2 := high (firstMiss⊞firstOne) firstE
  let last2 := low (lastMiss⊞lastOne)
  let first1 := high firstMiss firstE
  let last1 := low lastMiss
  let u := aligned (x⊠s)
  let v := aligned (x⊠t ⊞ y⊠s)
  let lo := low u
  let hi := high u (r⊠e)
  let below := low (u⊞v)
  let above := high (u⊞v) (r⊠e)
  let raw := Nat.land (Nat.shiftRight (aligned (x⊠d ⊞ y⊠c)⊠U) {SHIFT}) {hex(MASK)}
"""+code[b:].replace("(lo⊞oneLo) (hi⊞oneHi)","below above")


def sample(j,middle,binary):
    length = 6250 if middle else 2200
    a = (j*1317) % (length-1)
    b = a+1+(j*57)%(length-a)
    if j == 1:
        a,b = 0,length
    cells = []
    for i in range(LANES):
        z = (j*LANES+i+1)**3*573 % Y
        cells.append((z,min(Y,z+min(z,3000))))
    t = Pipeline(cells,middle,binary)
    inputs = t.inputs(a,b)
    outputs = evaluate(a,b,71 if middle else 50,inputs)
    def endpoint(block,want):
        if binary:
            s,w = block.full(b-a)
            cols = [*block.power(a),*s,*w,*block.power(a+1),*block.power(b)]
        else:
            cols = block.fields(a,b)
        args = " ".join(map(hex,cols+want))
        before = f"{b} " if binary else ""
        return f"(fun r s t u v e => endpointOK {before}r s t u v e {args})"
    front = " ".join(map(hex,inputs[:6]))
    left = endpoint(t.left,outputs[:11])
    right = endpoint(t.right,outputs[11:])
    return f"(checkPair {71 if middle else 50} {a} {b} {front} {left} {right})"


if __name__ == "__main__":
    for binary,direct in ((False,False),(True,False),(True,True)):
        code = source(direct) if binary else lean_source()
        tests = [sample(j,j%2==1,binary) for j in range(16)]
        for n in (0,8,16):
            parts = " && ".join(tests[:n]+["true"])
            times = profile(code+f"theorem allOK : {parts} = true := by decide +kernel\n")
            if n==0:
                control = median(times)
            print("direct" if direct else "binary" if binary else "decimal",n,times,
                  (median(times)-control)/n if n else 0,"ms/range",flush=True)
