"""Upper powers certifying directed log prices, using three 8-bit lookups."""
from math import isqrt
from pathlib import Path
from radius_arithmetic import log, U
from radius_log_kernel import ratios
from radius_kernel import HEADER, profile

S = 2**80
WIDTH = 88
MASK = (1<<WIDTH)-1


def tables():
    root = 2*S
    factors = []
    for _ in range(24):
        root = isqrt(root*S-1)+1
        factors.append(root)
    result = []
    for j in (24,16,8):
        v = S
        entries = []
        for i in range(256):
            assert v<=MASK and log(v,S) >= (i<<(24-j))
            entries.append(v)
            v = (v*factors[j-1]+S-1)//S
        result.append(sum(t<<(i*WIDTH) for i,t in enumerate(entries)))
    return tuple(result)


TABLES = tables()


def upper(p):
    assert p>=0
    x = 1<<(p>>24)
    for i,t in enumerate(TABLES):
        x *= (t>>(((p>>(8*i))&255)*WIDTH))&MASK
    return x


def audit(data):
    for a,b in data:
        p = log(a,b)+64*U
        assert upper(p)*b <= (a<<64)*S**3,(a,b,p)


def bench(inputs,n):
    code = HEADER+Path(__file__).with_name("RadiusLog.lean").read_text()
    code += "\nopen RadiusLog\n"
    code += "".join(f"def t{i} : Nat := {hex(t)}\n" for i,t in enumerate(TABLES))
    code += "theorem ok : validTables t0 t1 t2 = true := by decide +kernel\n"
    tests = [f"(check t0 t1 t2 {a<<64} {b} {log(a,b)+64*U})" for a,b in inputs[:n]]
    while len(tests)>1:
        tests = [f"(Bool.and {a} {b})" for a,b in zip(tests[::2],tests[1::2],strict=True)]
    code += f"theorem pricesOK : {(tests or ['true'])[0]} = true := by decide +kernel\n"
    return profile(code)


if __name__=="__main__":
    data = list(ratios(0))+list(ratios(1))
    audit(data)
    print(len(data),"price checks",flush=True)
    sample = [data[i*len(data)//512] for i in range(512)]
    for n in (0,128,512):
        print(n,bench(sample,n),flush=True)
