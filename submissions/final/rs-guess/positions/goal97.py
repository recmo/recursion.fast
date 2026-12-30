"""Cost screen for shortened 4/3/4. Run after tune.py; optional 1+1 diagnostic."""
from csv import DictReader
from itertools import product
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
capacity = 97*4096
fixed = 450*17 + 597 + 4096


def trace(k, h, r, a, b):
    # Quaternary caps, round and final-polynomial bytes, then position draws.
    path = lambda j: 168*((j-5)//2)
    extra = (a-1)//(128//k) + (b-1)//(128//h)
    return (155823 + 120*r + (16 << (15-r)) + 72*extra +
            a*(816+path(k)) + b*((16 << r)+40+path(h)))


def stride(size):
    return ((size+1)//136 + 1 + 451 + 7)//8*8


def screen():
    for row in DictReader((here/'tuned.csv').open()):
        h,a,b,_,_,_,k,r = map(int, row['shape'].split('-'))
        size = trace(k,h,r,a,b)
        assert size == int(row['trace']) and stride(size) == int(row['stride'])
        base = fixed + int(row['pass4']) + int(row['stream'])
        print(row['shape'], *[base+25*s*stride(size)-capacity for s in (5,4,3)])
    # Necessary draw counts from A-1 > sqrt(n*2^degree_bits).
    # At most 24 grinding bits. Drop the additional 2048/1895 penalty.
    def draws(h, degree_bits):
        return 208//(h-degree_bits)+1
    best = min((trace(k,h,r,a,b),k,h,r,a,b)
               for k,h,r in product(range(18,27),range(18,27),range(4,8))
               for a,b in [(draws(k,15),draws(h,15-r))])
    print('relaxed minimum bytes, h0, h1, r, a, b', *best)
    base = fixed + 133766 + 15173
    print('using 1+1 non-state cost', base, 'five-state gap', base+125*stride(best[0])-capacity)
    print('five-state maximum trace at this cost', ((capacity-base)//1000*8-451)*136-2)
    print('maximum typed + stream at relaxed minimum', capacity-fixed-125*stride(best[0]))


if __name__ == '__main__':
    screen()
    if '--diagnostic' in sys.argv:
        from tune import measure
        row = measure(Path('allresults').read_text().strip())
        assert row['shape'] == '20-1-1-20-20-2-22-6'
        assert (row['pass4'],row['stream'],row['trace']) == (133766,15173,trace(22,20,6,1,1))
        print(row)
