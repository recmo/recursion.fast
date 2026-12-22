"""Pairwise GF(2^32) packing in #674 with a random-domain first commitment."""
from fractions import Fraction
from statistics import median
from bands import screen,witnesses
from frontier import tree,best,convolve,quantile,time_cost
from model import service,rate,read,floor_limit
screen()
# Use the larger six-fold degree allowance from the existing band.
d=32773
N=2**19
p=8
A=128000
assert Fraction(p,p+1)**(p+1)/p+Fraction(1,d+1)<=Fraction(44,1000)
r=(2**22*(d+1)+A-1)//A
assert N*r**(p+1)<=(2**65+1)*(d+1)**(p+1)
assert (2**(15+65))**2*(d+6)**4*2**168<=2**512
m=witnesses(0)(22,d)
assert m<=A<=floor_limit(22,22,20,6)
print('band minimum, position ceiling',m,floor_limit(22,22,20,6))
extra=median(float(x['random_s']) for x in read('packed.csv') if x['level']=='packed15')+2**20/rate(16)
credit=service(25,256,True)-service(22,256,True)
base=13.103+extra-credit/2
print('additional cost, gross service credit, secure before search',extra,credit,base)
# Five folds use 6+7+8+9+10 advice, four fresh and six initial samples.
fixed=9638+2*592+16*(40+4+6-2)+46*256
trees=[tree([32]*h,q) for h,q in [(22,22),(22,14),(21,10)]]
for tries in [(1,1,1),(2,3,1),(4,3,1),(8,4,2)]:
    D={fixed:1.}
    for t,k in zip(trees,tries):
        D=convolve(D,dict(best(t,k)))
    assert abs(sum(D.values())-1)<1e-8
    costs=time_cost(2**44,tries)
    print(tries,round(sum(i*x for i,x in D.items())),[quantile(D,p) for p in (.5,.95)],
          [round(sum(x for i,x in D.items() if i+b<48786),4) for b in (0,256,512,768)],
          costs,round(base+costs[1],3))
