"""Directed integer coefficients for the coarse leaf proof."""
from radius_arithmetic import U, up

SCALE = 100
P = 10**7


def centered(d,z,c,b,h,k,m,e):
    """Numerators of c+h z², b−2hz and h over one positive denominator."""
    if d == 0:
        return 0,k,0,m
    if d < 0:
        return (c*P*100000+h*z*z, (b*P-2*h*z)*P, h*P*P, 100000*P*P)
    v = (500-e)*m*m
    return (v*z*z-500*(k*P-d*m)**2,
            P*(1000*d*m*m+(1000*k-e*m)*m*P-2*v*z),
            v*P*P, 2000*d*P*m*m)


def collect(prepared,k,m,middle):
    rows = {}
    constant = 0
    e = 71 if middle else 50
    for term in prepared:
        data = iter(map(int,term))
        w,t,ca,fee,cost,num = (next(data) for _ in range(6))
        assert not cost
        s = SCALE*w
        den = U*(t-1)*k
        constant += s*fee//den
        start = 0
        for _ in range(num):
            length,base,miss,beta,cb = (next(data) for _ in range(5))
            row = rows.setdefault((start,length),[0,0,0,0,0,[]])
            row[0] += (-s*m*miss)//den
            for j,(price,linear) in enumerate(((cb,beta-base),(ca,base))):
                d,z,c,b,h = (next(data) for _ in range(5))
                C,B,H,L = centered(d,z,c,b,h,k,m,e)
                q = den*L
                factor = s*m*price
                assert H >= 0 and factor >= 0 and q > 0
                constant += factor*length*C//q
                row[1+j] += s*m*(linear*L+price*B)//q
                row[3+j] += up(factor*H,q)
                corr = []
                for _ in range(2):
                    size = next(data)
                    corr.append(size)
                    corr.extend(next(data) for _ in range(2*size))
                if H:
                    row[5].append([j,z,up(factor*length*H,q),*corr])
            start += length
        assert start==t-1 and next(data,None) is None
    result = [SCALE,constant,len(rows)]
    for (start,length),(index,b0,b1,h0,h1,squares) in rows.items():
        assert index >= 0
        result.extend([start,length,index,b0,b1,h0,h1,len(squares)])
        for square in squares:
            result.extend(square)
    return result
