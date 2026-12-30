"""Profile directed logarithms on real ratios from both coarse layers."""
import gzip
import json
from pathlib import Path
from radius_arithmetic import U, log
from radius_kernel import HEADER, profile


def trials(node):
    if len(node)==2:
        yield from node[1]
    else:
        yield from trials(node[2])
        yield from trials(node[3])


def ratios(layer):
    with gzip.open(Path(__file__).with_name(f"radius_coarse{layer}.jsonl.gz")) as src:
        for _,_,tree in map(json.loads,src):
            for _,_,_,groups in trials(tree):
                i,empty = 1,10**15
                for count,q,*_ in groups:
                    empty -= q*count*(2*i+count-1)//2
                    i += count
                for _,q,r,*_ in groups:
                    yield q,empty
                    yield 10**8-r,10**8
                    yield r,10**8-r
                    yield 10**8-r,r


def bench(inputs,n):
    source = HEADER+Path(__file__).with_name("RadiusLog.lean").read_text()
    tests = []
    for a,b in inputs[:n]:
        assert 0 < b <= a<<64
        want = log(a,b)+64*U
        tests.append(f"(Nat.beq (RadiusLog.lower {a<<64} {b} {1<<80} 24) {want})")
    expr = " && ".join(tests+["true"])
    source += f"\ntheorem check : {expr} = true := by decide +kernel\n"
    return profile(source)


if __name__=="__main__":
    data = list(ratios(0))+list(ratios(1))
    sample = [data[i*len(data)//256] for i in range(256)]
    for n in (0,64,256):
        print(n,len(data),bench(sample,n),flush=True)
