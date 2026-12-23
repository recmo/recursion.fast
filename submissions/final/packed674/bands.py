"""Generate kernel checks with the original RawBand.check and new prices.
Run in the repo root. The output is a standalone arithmetic module.
"""
import hashlib
from pathlib import Path
import re

source = Path("submissions/final/lean/Solution.lean").read_bytes()
assert hashlib.sha256(source).hexdigest() == "32da32a228e7e05f878d9da4851758ba7281456c1bd4e0dda03869f5319759b0"
lines = source.decode().splitlines()
def extract(a,b):
    return "\n".join(lines[a-1:b]).replace("ℤ", "Int")

print("""import Std
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 32768
namespace Packed674.Numerics
""")
for part in [(173,177),(261,266),(268,273),"end Ratio",(324,332),
             (374,390),(394,401),(447,457),"end RawTrial",(504,509),(513,518),
             (797,802),(961,977),(1049,1050),(1081,1084),(1104,1106),
             (1164,1166),(1219,1237),(1240,1252),(1258,1268),(1697,1703)]:
    print(part if isinstance(part,str) else extract(*part))
    print()

def lower(y,p,q):
    acc=p-q
    for _ in range(48):
        y=y*y>>100
        b=int(y>=2**101)
        acc=2*acc+b
        y>>=b
    return acc

for i,(n,d,m,N,e) in enumerate([(8388608,32773,139937,2**17,50),
                                (4194304,2051,11748,2**23,83),
                                (2359296,131,1089,2**22,114)]):
    print(f'def layer{i} : Layer := ⟨{n},{d},{m},{N},{e}⟩')
    logs={}
    count=0
    def reprice(match):
        name,_,t,w,a,b,v,_=match[1].split(',')
        t=int(t)
        A,B,V,x,u=logs[name]
        K=max(A,V,3*A+B-V)
        fee=-(-K*(t*e*(d+1)*N+m*(t*(t-1)//2)*1000)//(1000*N))
        cost=-u*n-x*(t-1)*(d+1)+fee
        return f'⟨{name},{fee},{t},{w},{a},{b},{v},{cost}⟩'
    # First two Dual-LP grids from GumbiiDigital #939, repriced for packed dimensions.
    grid = Path(__file__).with_name('fast-grids.txt').read_text().splitlines() if i < 2 else lines
    for line in grid:
        if line.startswith(f'def test{i}_'):
            logs[line.split()[1]]=[lower(*map(int,c)) for c in re.findall(r'⟨(\d+),(\d+),(\d+)⟩',line)]
            print(line)
        if line.startswith(f'def band{i}_'):
            print(re.sub(r'⟨(test[^⟩]+)⟩',reprice,line))
            print(f'theorem band{i}_{count}_ok : band{i}_{count}.check layer{i} = true := by decide +kernel')
            count+=1
    assert count==[32,29,29][i] and len(logs)==[62,65,70][i]
    print(f'def rows{i} := ['+', '.join(f'band{i}_{j}' for j in range(count))+']')
    print(f'theorem covered{i} : bandsOK rows{i} = true := by decide +kernel')
print('end Packed674.Numerics')
