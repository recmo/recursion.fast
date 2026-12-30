"""Generate endpoint witnesses for the main shortening inequalities."""
from functools import lru_cache
import json
from pathlib import Path

from radius_arithmetic import U, log
from radius_lift import choose, chord


def cases_for(layer):
    n = (12582912,6029312)[layer]
    rows = json.loads(Path(__file__).with_name(f"radius_blocks{layer}.json").read_text())
    return sorted((g,j,49+L*log(n*j,(g+j)**2)//U) for g,j,L,_ in rows)



@lru_cache(None)
def tilt_logs(k,j,t):
    h = k*U-t*j
    return log(k*U,h)+64*U, log((k-j)*U,h)+64*U


def endpoint_ok(k,t,j,b,inverse,loss,beta,x):
    lp,lm = tilt_logs(k,j,t)
    old = choose(k+x,k)
    short = choose(k+x,k-j)
    credit = ((U-t)*(old-555*U+k*(lp-64*U)) +
              t*(short+j*(inverse-64*U)-b*U+(k-j)*(lm-64*U)))
    return credit + U*U*loss >= U*beta*x


def path(k,end,cases,t,inverse,loss,beta):
    """Cover backwards, selecting the first row that reaches the current end."""
    out = []
    while choose(k+end,k)+loss*U < beta*end:
        for i,(g,j,b) in enumerate(cases):
            if g>=end or j>=k:
                continue
            if all(endpoint_ok(k,t,j,b,inverse,loss,beta,x) for x in (end,g)):
                out.append((i,end))
                end = g
                break
        else:
            raise ValueError(f"uncovered shortening interval ending at {end}")
    return end,tuple(reversed(out))


class Paths:
    """Shortening paths for one dimension and an ordered list of earlier bounds."""
    def __init__(self,k,m,cases):
        self.k,self.m,self.cases = k,m,cases
        self.paths = {}
        self.tilts = {}
        self.defs = []
        self.lengths = []

    def witness(self,t,inverse,loss,cap):
        k,end = self.k,self.m-self.k
        beta = min(cap,chord(k,end,64*U-inverse,t,self.cases,True,loss))
        low,steps = path(k,end,self.cases,t,inverse,loss,beta)
        self.lengths.append(1+len(steps))
        key = (t,low,steps)
        if key not in self.paths:
            name = f"route{len(self.paths)}"
            expr = f"(.base {low} {choose(k+low,k)})"
            for i,v in steps:
                g,j,_ = self.cases[i]
                if (i,t) not in self.tilts:
                    lp,lm = tilt_logs(k,j,t)
                    tn = f"gain{len(self.tilts)}"
                    self.defs.append(f"def {tn} : Gain := ⟨{i},{lp},{lm}⟩\n")
                    self.tilts[i,t] = tn
                fields = [choose(k+x,c) for x in (g,v) for c in (k,k-j)]
                expr = f"(.step {expr} {v} {self.tilts[i,t]} {' '.join(map(str,fields))})"
            self.defs.append(f"def {name} : Route := {expr}\n")
            self.paths[key] = name
        return beta,self.paths[key]


class Generator(Paths):
    def __init__(self,layer,wide=False):
        from radius_profile import profile
        k,m = (24838,1556)[layer],profile(wide).marks[layer]
        super().__init__(k,m,cases_for(layer))

    def parameters(self):
        rows = ",".join(f"⟨{g},{j},{b}⟩" for g,j,b in self.cases)
        return (f"def degree : Nat := {self.k}\ndef excess : Nat := {self.m-self.k}\n"
                f"def auxiliary : List Aux := [{rows}]\n")
