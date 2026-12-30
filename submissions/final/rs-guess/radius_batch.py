"""Audit 16 endpoint scores at once by the identities in RadiusBatch.md."""
import ctypes
from dataclasses import dataclass

import numpy as np

from radius_collect import P

D = 10**6
LANES = 16
BITS = 224
BASE = 1 << BITS
GUARD = 1 << 60
SIGN = 1 << 214
SHIFT = 1 << 32
WIDE = 1 << 62


def position(i):
    """Read the binary digits of i in base three."""
    return 0 if i == 0 else i % 2 + 3*position(i//2)


PLACES = tuple(1 << (BITS*position(i)) for i in range(LANES))
ONES = sum(PLACES)
DIAGONAL = sum(p*p for p in PLACES)
GUARDS = GUARD*ONES


def relu(value):
    v = value & GUARDS
    return value & (v - (v >> 60))


@dataclass
class Formula:
    shifts: list
    linear: list
    constant: int
    squares: list
    ranges: list

    def packed(self, columns):
        """Columns are packed after translation by the specified shifts."""
        linear = self.constant*ONES + sum(c*x for c,x in zip(self.linear,columns,strict=True) if c)
        score = (linear*(D*D) + (SIGN-1)*ONES)*ONES
        for hi,lo,a,b,plus,minus,price in self.squares:
            p = a*ONES + D*columns[hi]
            for j,g in plus:
                p -= g*columns[j]
            r = relu(p)
            q = b*ONES - D*columns[lo] - r
            for j,g in minus:
                q -= g*columns[j]
            r += relu(q)
            score -= price*(r*r)
        return score

    def scalar(self, row):
        """Independent signed calculation, with division deferred."""
        x = [v+k for k,v in zip(self.shifts,row,strict=True)]
        result = self.constant + sum(c*t for c,t in zip(self.linear,x,strict=True))
        score = D*D*result
        for hi,lo,a,b,plus,minus,price in self.squares:
            p = a-GUARD + D*x[hi] - sum(g*x[j] for j,g in plus)
            q = b-GUARD - D*x[lo] - sum(g*x[j] for j,g in minus)
            score -= price*max(0,p,q)**2
        return score

    def check(self, rows):
        assert 0 < len(rows) <= LANES
        # Repeat a real endpoint for unused positions.
        values = rows + [rows[-1]]*(LANES-len(rows))
        columns = []
        for k,col in zip(self.shifts,zip(*values),strict=True):
            assert -k <= min(col) and max(col) < k
            columns.append(sum((v+k)*p for v,p in zip(col,PLACES)))
        result = self.packed(columns)
        assert result & (SIGN*DIAGONAL) == SIGN*DIAGONAL
        for i,row in enumerate(rows):
            exact = self.scalar(row)
            assert exact > 0
            assert (result >> (2*BITS*position(i))) % BASE == SIGN-1+exact


def formula(dual,data):
    fields = iter(data)
    scale,constant,n = next(fields),next(fields),next(fields)
    linear = [int(w)*scale*P for w in dual]
    shifts = [WIDE,WIDE]+[SHIFT]*(len(dual)-2)
    squares = []
    ranges = []
    for _ in range(n):
        start,count,index,b0,b1,h0,h1,size = (next(fields) for _ in range(8))
        ranges.append((start,start+count))
        first = len(linear)
        linear.append(index*P)
        shifts.append(WIDE)
        for b,h in ((b0,h0),(b1,h1)):
            linear.extend((b*P,-h,0,0))
            shifts.extend((WIDE,WIDE,SHIFT,SHIFT))
        for _ in range(size):
            j,z,price = next(fields),next(fields),next(fields)
            assert j in (0,1) and 0 <= z <= P and 0 <= price < 2**63
            lo = first+3+4*j
            plus,minus = [[(2+next(fields),next(fields)) for _ in range(next(fields))]
                          for _ in range(2)]
            for terms in (plus,minus):
                assert len(terms) < 8
                assert all(2 <= t < len(dual) and 0 <= g < 2**23 for t,g in terms)
            a = GUARD - D*(SHIFT+z) + SHIFT*sum(g for _,g in plus)
            b = GUARD + D*(SHIFT+z) + SHIFT*sum(g for _,g in minus)
            squares.append((lo+1,lo,a,b,plus,minus,price))
    assert next(fields,None) is None
    # Uniform bounds of RadiusEndpointSign.scalar_score. A translated
    # column is at most 2**63 even outside the selected lanes.
    offset = constant*P*P - sum(c*k for c,k in zip(linear,shifts,strict=True))
    assert len(linear) <= 4096 and len(squares) <= 4096
    assert all(abs(c) <= 2**80 for c in linear) and abs(offset) <= 2**144
    return Formula(shifts,linear,offset,squares,ranges)


class Audit:
    def __init__(self,kernel,shared=False):
        self.bounds = []
        self.leaves = [] if shared else None
        self.kernel = kernel
        self.example = None
        kernel.feature_size.restype = ctypes.c_int64
        kernel.feature_data.restype = ctypes.POINTER(ctypes.c_int64)
        self.endpoints = self.batches = self.squares = 0

    def check(self,dual,data,visits):
        f = formula(dual,data)
        size = self.kernel.feature_size()
        raw = np.ctypeslib.as_array(self.kernel.feature_data(),shape=(size,))
        rows = raw.reshape(-1,len(f.linear)).tolist()
        assert len(rows)%2 == 0 and len(rows)//2 <= visits < len(rows)
        self.endpoints += len(rows)
        if self.leaves is not None:
            prefix = len(dual)
            self.leaves.append((f,[(row[:prefix],f.scalar(row)) for row in rows]))
        if len(rows)>=LANES and (not self.example or
                abs(len(f.squares)-80)<abs(len(self.example[0].squares)-80)):
            start = (len(rows)-LANES)//2
            self.example = f,rows[start:start+LANES]
        for i in range(0,len(rows),LANES):
            f.check(rows[i:i+LANES])
            self.batches += 1
            self.squares += len(f.squares)
