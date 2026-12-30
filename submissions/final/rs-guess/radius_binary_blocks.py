"""One-sided fixed-point block recurrence in RadiusBinaryBlocks.md."""
from radius_batch import DIAGONAL, ONES, PLACES
from radius_product_kernel import MIRROR, OFFSET
from radius_range_batch import U, Y

SHIFT = 72
Z = 1 << SHIFT
LOW = (1 << 98) - 1
MASK = ONES*LOW
DIAG = DIAGONAL*LOW


def error(n):
    return max(0,4*n-2)


def align(x):
    return ((((x >> SHIFT) & DIAG)*MIRROR) >> OFFSET) & MASK


def multiply(x,y):
    a,b = x
    c,d = y
    return align(a*c),align(a*d+b*c)


def add(x,y):
    return x[0]+y[0],x[1]+y[1]


def lower(x):
    return ((x*U) >> SHIFT) & MASK


def upper(x,e):
    return ((x*U+(e*U+Z-1)*ONES) >> SHIFT) & MASK


class BinaryBlocks:
    def __init__(self,frequencies):
        def initial(f):
            return sum(p*(f(z)*Z//Y) for z,p in zip(frequencies,PLACES,strict=True))
        first = initial(lambda z:Y-z),initial(lambda z:z)
        self.last = {0:(Z*ONES,0),1:first}
        self.sums = {1:(first,(0,0))}

    def power(self,n):
        if n not in self.last:
            j = n//2
            self.last[n] = multiply(self.power(j),self.power(n-j))
        return self.last[n]

    def full(self,n):
        if n not in self.sums:
            j = n//2
            s,t = self.full(j)
            u,v = self.full(n-j)
            p = self.power(j)
            self.sums[n] = (add(s,multiply(p,u)),
                            add(t,multiply(p,add(v,(j*u[0],j*u[1])))))
        return self.sums[n]

    def miss(self,n):
        return upper(self.power(n)[0],error(n))

    def below_two(self,n):
        z = sum(self.power(n))
        return lower(z),upper(z,error(n))

    def fields(self,a,b):
        s,t = self.full(b-a)
        x,y = self.power(a)
        u,v = multiply((x,y),s)
        w = align(x*t[1]+y*t[0])
        e = (b-a)*error(b)
        return [lower(u),upper(u,e),lower(u+v),upper(u+v,e),lower(w),
                self.below_two(a+1)[1],self.below_two(b)[0],
                self.miss(a+1),lower(self.power(b)[0])]
