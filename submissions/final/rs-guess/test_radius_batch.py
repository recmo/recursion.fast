"""Arithmetic checks for the packed sign test."""
import unittest

from radius_batch import (BASE, BITS, D, DIAGONAL, GUARD, GUARDS, LANES,
                          PLACES, SIGN, WIDE, formula, position, relu)
from radius_collect import P


class Packed(unittest.TestCase):
    def test_directed_products(self):
        from radius_product_kernel import product, UNIT
        xs = [0,1,UNIT-1,UNIT,UNIT+1,2*UNIT,7,2*UNIT-1]*2
        ys = [2**63,2**63-1,1,UNIT+1,UNIT-1,3,UNIT,2**63-1]*2
        def pack(row):
            return sum(p*x for p,x in zip(PLACES,row,strict=True))
        for bias in (0,UNIT-1):
            want = [(x*y+bias)//UNIT for x,y in zip(xs,ys)]
            self.assertEqual(product(pack(xs),pack(ys),bias),pack(want))

    def test_reciprocal_rounding_boundary(self):
        from radius_product_kernel import product, UNIT
        from radius_range_batch import divide, minimum, up
        from radius_batch import ONES
        # The old 120-bit reciprocal overestimated this exact product.
        self.assertEqual(product(UNIT*ONES,2**62*ONES,UNIT-1),2**62*ONES)
        for q in (1,500,6250,10000,8*10**9,3*10**10,UNIT):
            for t in (0,1,2**62,2**69):
                for n in (q*t,q*t+1,q*t+q-1):
                    self.assertLess((n+q-1)*q,2**144)
                    self.assertEqual(divide(n*ONES,q),n//q*ONES)
                    self.assertEqual(up(n*ONES,q),(n+q-1)//q*ONES)
        xs = [0,1,2**79,2**80-1]*4
        ys = xs[::-1]
        def pack(row):
            return sum(p*x for p,x in zip(PLACES,row,strict=True))
        self.assertEqual(minimum(pack(xs),pack(ys)),pack(map(min,xs,ys)))

    def test_positions(self):
        for i in range(LANES):
            for j in range(LANES):
                for k in range(LANES):
                    self.assertEqual(position(i)+position(j)==2*position(k), i==j==k)

    def test_guard_bits(self):
        xs = [-GUARD,-1,0,1,GUARD-1,31,9,-7]*2
        encoded = sum(p*x for p,x in zip(PLACES,xs))
        self.assertEqual(relu(GUARDS+encoded),sum(p*max(x,0) for p,x in zip(PLACES,xs)))

    def test_strict_sign_and_cross_terms(self):
        # One price, two signed constraints and one center.
        z = P//3
        data = [1,0,1, 0,1,0,0,0,0,0,1,
                0,z,2, 1,0,1234567, 1,1,2000000]
        f = formula([1,0,0,0],data)
        rows = []
        want = 0
        for i in range(LANES):
            support = (i%4-1)*P
            c = -P//4 if i%2 else 0
            d = P//7 if i%3 else -P//5
            m = i*P//(LANES-1)
            rows.append([support,0,c,d,0,0,0,m,m,0,0,0,0])
            r = max(0,D*(m-z)-1234567*c,D*(z-m)-2000000*d)
            score = support*P*D*D-2*r*r
            self.assertEqual(f.scalar(rows[-1]),score)
            if score>0:
                want += PLACES[i]**2
        columns = [sum((k+v)*place for v,place in zip(col,PLACES))
                   for col,k in zip(zip(*rows),f.shifts,strict=True)]
        result = f.packed(columns)
        self.assertEqual(result & (SIGN*DIAGONAL),SIGN*want)
        for i,row in enumerate(rows):
            self.assertEqual((result >> (2*BITS*position(i))) % BASE,
                             SIGN-1+f.scalar(row))

    def test_padding_and_bounds(self):
        f = formula([1,0],[1,0,0])
        f.check([[1,0]])
        with self.assertRaises(AssertionError):
            f.check([[0,0]])
        with self.assertRaises(AssertionError):
            f.check([[1,WIDE]])
        with self.assertRaises(AssertionError):
            formula([1<<200,0],[1,0,0])
