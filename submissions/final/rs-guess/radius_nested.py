"""Check the two nested sets example in RadiusSecantLimit.md."""
from math import comb
from fractions import Fraction as F
def terms(n,p,i,j):
 a=p*n
 assert a.denominator==1
 v=[(t*n//10,(j-i)*comb(10,t)*p.numerator**t*(p.denominator-p.numerator)**(10-t)) for t in range(11)]
 v.extend([(i,-(j-int(a))*p.denominator**10),(j,-(int(a)-i)*p.denominator**10)])
 return v

def check(v):
    for side in [v,[(1000-i,x) for i,x in v]]:
        c=[0]*1001
        for i,x in side:
            a=x
            for j in range(i+1):
                c[j]+=a
                a=a*(i-j)//(j+1)
        assert c[0]==c[1]==0 and min(c[5:])>=0
        # Drop all powers above ten. Bound each remaining monomial
        # on [0,.01] and translate by .01 to cover the rest.
        for h in range(1000):
            assert sum(c[j]*(h+(c[j]<0))**(j-2)*100000**(10-j)
                       for j in range(2,11))>=0
        for i in range(2,11):
            assert sum(c[j]*comb(j-2,i-2)*100**(10-j) for j in range(i,11))>=0


if __name__=='__main__':
    from radius_secant import exp_hi,P,up
    a=F(24838,63500)
    s,t=F(36,100),F(40,100)
    separate=0
    for p,i,j in [(s,227,533),(t,242,551)]:
        check(terms(1000,p,i,j))
        separate+=p-(1000*p-i)/(j-i)*(F(j,1000)-a)
    b=F(157,1000)
    d=t-s
    second=(s+t-2*a)**2+(s*(1-s)+t*(1-t)+2*s*(1-t))/10
    lam=13
    r=F(P,exp_hi(-5*P//2))
    u=1-F(5,2)*r/(r-1)
    def exponential(x):
        return F(exp_hi(up(P*x.numerator,x.denominator)),P)
    M=exponential(-lam*b-u)*(1+d*(exponential(F(lam,10))-1))**10
    loss=(M-1+u-lam*(d-b))/(lam*(r-1))
    joint=(s+t+2*a-b-second/(4*b)-loss)/2
    assert separate<F(616611,10**6) and joint>F(617637,10**6)
    assert joint-separate>F(1,1000)
    print(float(separate),float(joint),float(joint-separate))
