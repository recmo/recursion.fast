"""Reprice fixed numerical witnesses from Solution.lean for smaller messages."""
from pathlib import Path
import re
source = (Path(__file__).resolve().parents[2]/'submissions/final/lean/Solution.lean').read_text()
S=2**48
def lower(y,p,q):
    value=p-q
    for _ in range(48):
        y=y*y>>100
        bit=int(y>=2**101)
        value=value*2+bit
        y>>=bit
    return value

def witnesses(i):
    n0,d0,m0,N,e=map(int,re.search(rf'def layer{i} : Layer := ⟨(.*?)⟩',source)[1].split(','))
    logs={}
    for name,row in re.findall(rf'def (test{i}_\d+) : RawTrial := (.*)',source):
        bits=re.findall(r'⟨(\d+),(\d+),(\d+)⟩',row)
        logs[name]=[lower(*map(int,b)) for b in bits]
    bands=[]
    for name,params,tests in re.findall(rf'def (band{i}_\d+) : RawBand := ⟨(.*?),\[(.*?)\],\[',source):
        D,H,B,_,_=map(int,params.split(','))
        entries=[]
        for raw in re.findall('⟨(.*?)⟩',tests):
            key,*args=raw.split(',')
            fee,t,w,a,b,v,cost=map(int,args)
            A,B0,V,lx,lu=logs[key]
            assert (A,B0,V)==(a,b,v)
            assert cost==-lu*n0-lx*(t-1)*(d0+1)+fee
            entries.append((t,w,max(a,v,3*a+b-v),lx,lu))
        assert entries
        bands.append((name,D,H,B,entries))
    assert len(bands)==[22,23,29][i]
    def passes(n,d,m,N=N,e=e):
        assert d<=d0
        for name,D,H,B,entries in bands:
            total=n*D+H*(d+1)*S
            for t,w,K,lx,lu in entries:
                fee=-(-K*(t*e*(d+1)*N+m*(t*(t-1)//2)*1000)//(1000*N))
                total+=w*(-lu*n-lx*(t-1)*(d+1)+fee+261*S)
            if total*N+B*S*(d*N+m-d)>m*S*S*N:
                return False
        return True
    assert passes(n0,d0,m0)
    def minimum(h,d,keep=N,loss=e,*,rows=None):
        n=2**h if rows is None else rows
        a,b=d,n
        assert passes(b,d,b,keep,loss)
        while a+1<b:
            m=(a+b)//2
            if passes(n,d,m,keep,loss): b=m
            else: a=m
        return b
    return minimum
def screen():
    from fractions import Fraction
    for i,h,d,p,N,e,bits,A,q,g in [
        (1,22,2051,4,2**23,83,66,16900,14,19),
        (2,21,131,3,2**22,114,70,1070,10,21)]:
        minimum=witnesses(i)(h,d,N,e)
        assert minimum <= A
        assert Fraction(p,p+1)**(p+1)/p+Fraction(1,d+1)<=Fraction(e,1000)
        r=(2**h*(d+1)+A-1)//A
        assert N*r**(p+1)<=(2**bits+1)*(d+1)**(p+1)
        assert (2**(15+bits))**2*(d+4)**4*2**168<=2**512
        assert 2**130*(A+18)**q<=2**(g+h*q)
        assert 2**130*(minimum+18)**q>2**(17+h*q)
        print(i,minimum,A,g)

if __name__=='__main__':
    screen()
