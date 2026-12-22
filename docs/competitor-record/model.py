"""ArthurOstapenko #674. Cost and necessary opening bounds, not a certificate."""
from csv import DictReader
from math import expm1, log1p
from pathlib import Path
from statistics import median

root = Path(__file__).parent
def read(name):
    with (root/name).open() as f:
        return list(DictReader(f))

rates = read('rates.csv')
kernels = read('kernels.csv')
mixed = read('mixed.csv')
assert len(kernels)==18 and len(rates)==27 and len(mixed)==6

def rate(size):
    return median(float(row['calls_per_s']) for row in rates if int(row['query_bytes'])==size)

def bench(name,field):
    return median(float(row[field]) for row in kernels if row['level']==name)

def service(h, width, outer):
    n = 1 << h
    if outer:
        return n/rate(width+5) + (n-1)/rate(69)
    return n/rate(width) + ((n-64)//3)/rate(128)

def siblings(h,q,widths):
    occ=[1.0]+[-2**d * expm1(q*log1p(-2.**-d)) for d in range(1,h+1)]
    return sum((2*a-b)*w for a,b,w in zip(occ,occ[1:],widths))

def floor_limit(h,q,g=17,folds=4):
    # 2^-g ((A + folds + 14) / N)^q <= 2^-130.
    low, high = 0, 1<<h
    while low+1 < high:
        m=(low+high)//2
        if (m+folds+14)**q * 2**130 <= (1<<h)**q * 2**g:
            low=m
        else:
            high=m
    return low

def main():
    data = read('yukon.csv')
    for sha in dict.fromkeys(r['commit'] for r in data):
        steps = [r for r in data if r['commit']==sha]
        assert [int(r['step']) for r in steps]==list(range(1,17))
        for mode in ('timed_s','secure_s'):
            t=[float(r[mode]) for r in steps]
            print(sha[:8],mode,'first, mean 2-15, last, total', t[0],sum(t[1:15])/14,t[-1],sum(t))
    print('level, additive, leaf, parent, service, alternative random RS')
    for row in kernels[:6]:
        name=row['level']
        print(name,*[round(bench(name,f),3) for f in ('additive_s','hash_leaves_s','hash_parents_s')],
              round(service(int(row['log_n']),8*int(row['words']),name.startswith('final')),3),
              round(bench(name,'random_s'),3))
    inner=(2**22+2**20)+((2**22-64)+(2**20-64))//3
    total=30*inner + 2*(2**25+2**24+2**24)-3
    print('tree calls, fraction',total,total/545921851)
    # #674 ShortFront includes the first two levels of bound rows.
    fixed=19622-256*(22+17)
    assert fixed==9638
    for name,heights,draws,changed in [
            ('structured',(25,24,24),(22,17,13),()),
            ('last only',(25,24,21),(22,17,10),(2,)),
            ('conservative',(25,22,22),(22,15,10),(1,2)),
            ('easier list targets',(25,22,21),(22,15,11),(1,2)),
            ('mixed',(25,22,21),(22,14,10),(1,2)),
            ('smaller domains',(25,21,20),(22,15,10),(1,2)),
            ('ambitious',(25,22,21),(22,13,9),(1,2))]:
        size=fixed
        # Six initial samples, three new ones, 6+7+8+9 advice elements,
        # replacing two OOD answers. Charge a full terminal row on conversion.
        size+=len(changed)*(6+3+6+7+8+9-2)*16
        limits=[]
        credit=extra=0
        for i,(h,q) in enumerate(zip(heights,draws)):
            size+=siblings(h,q,[32]*h)+q*(240 if i==2 and i not in changed else 256)
            if i in changed:
                limits.append(floor_limit(h,q))
                r=21 if i==1 else 20
                credit+=service(24,256,True)-service(h,256,True)
                samples = [float(x['random_s']) for x in kernels+mixed
                           if x['level']=='final'+str(i) and int(x['random_log_n'])==h]
                extra+=median(samples) if samples else bench('final'+str(i),'random_s')*2**(h-r)
                extra+=(1<<h)/4/rate(16) # conservative extra secure coordinate cost
        print(name,round(size),limits,'credit, extra, half-credit secure',round(credit,3),round(extra,3),
              round(13.694649+extra-credit/2,3))
    for k,h,q,g in [(14,21,22,21),(9,20,14,20)]:
        print('child log K',k,'floor',floor_limit(h,q,g,7 if k==14 else 5))

if __name__=='__main__':
    main()
