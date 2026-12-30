"""Exact checks for lower-only binary block products and accumulated error."""
from fractions import Fraction
import unittest

from radius_batch import BASE, LANES, PLACES
from radius_binary_blocks import BinaryBlocks, Z, error
from radius_range_batch import U, Y


class BinaryBlockTest(unittest.TestCase):
    def test_exact_powers_sums_and_ranges(self):
        points = [0,1,2,3,Y//1000,1234567,Y//3,Y//2,Y-1,Y]
        points.extend(314159265*i for i in range(LANES-len(points)))
        blocks = BinaryBlocks(points)
        for k,pos in enumerate(PLACES):
            y = Fraction(points[k],Y)
            x = 1-y
            def lane(v):
                return v//pos % BASE

            exact = [(1,0)]+[(x**i,i*y*x**(i-1)) for i in range(1,34)]
            for n in (1,2,3,7,16,31,33):
                s,t = blocks.full(n)
                for values,truth,budget in (
                    (blocks.power(n),exact[n],error(n)),
                    (s,[sum(a[j] for a in exact[1:n+1]) for j in (0,1)],n*error(n)),
                    (t,[sum(i*a[j] for i,a in enumerate(exact[1:n+1])) for j in (0,1)],None),
                ):
                    loss = [u*Z-lane(v) for u,v in zip(truth,values,strict=True)]
                    self.assertGreaterEqual(min(loss),0)
                    if budget is not None:
                        self.assertLessEqual(sum(loss),budget)
                for a in {0,n//2,n-1}:
                    l,h,L,H,w,f,g,F,G = map(lane,blocks.fields(a,n))
                    seq = exact[a+1:n+1]
                    one = U*sum(u for u,_ in seq)
                    two = U*sum(u+v for u,v in seq)
                    self.assertTrue(l <= one <= h <= l+2)
                    self.assertTrue(L <= two <= H <= L+2)
                    self.assertLessEqual(w,U*sum(i*v for i,(_,v) in enumerate(seq)))
                    self.assertGreaterEqual(f,U*sum(seq[0]))
                    self.assertLessEqual(g,U*sum(seq[-1]))
                    self.assertGreaterEqual(F,U*seq[0][0])
                    self.assertLessEqual(G,U*seq[-1][0])

    def test_largest_index_and_mixed_lanes(self):
        n = 6250
        self.assertLess(n*error(n)*U,Z)
        blocks = BinaryBlocks([0,Y]*(LANES//2))
        s,w = blocks.full(n)
        for i,p in enumerate(PLACES):
            self.assertEqual(s[0]//p%BASE,0 if i%2 else n*Z)
            self.assertEqual(s[1]//p%BASE,Z if i%2 else 0)
            self.assertEqual(w[0]//p%BASE,0 if i%2 else n*(n-1)//2*Z)
            self.assertEqual(w[1]//p%BASE,0)

    def test_packet_exchanges(self):
        from radius_range_batch import refine_packets

        # Interleave two almost full packets. Each leaf and each private
        # range should be paid for only once after the exchanges.
        cells = [(i,i+1) for i in range(2*LANES-1)]
        requests = {c:{(1,7),(10,11+c[0]%2)} for c in cells}
        leaves = {c:{4:0,c[0]%2:10} for c in cells}

        def packet(group):
            return (group,set().union(*(requests[c] for c in group)),
                    set().union(*(leaves[c] for c in group)))

        # A profitable swap must release the last occurrence in a packet.
        groups = [cells[::2],cells[1::2]]
        groups[0][0],groups[1][0] = groups[1][0],groups[0][0]
        result = refine_packets(list(map(packet,groups)),requests,leaves)
        self.assertEqual(sorted(c for group,_,_ in result for c in group),cells)
        self.assertEqual(len(result),2)
        for group,ranges,used in result:
            self.assertLessEqual(len(group),LANES)
            self.assertEqual(packet(group),(group,ranges,used))
            self.assertEqual(len(used),2)
            self.assertEqual(len(ranges),2)
        self.assertEqual(refine_packets(result,requests,leaves),result)
