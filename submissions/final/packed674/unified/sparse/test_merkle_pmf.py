"""Exhaustive small-tree and release-geometry tests for merkle_pmf."""

from collections import Counter
from functools import lru_cache
from itertools import product
from math import prod
import os
import unittest

import merkle_pmf as pmf
import first_eligible


def path_oracle(n, widths):
    """Enumerate the complete heap in DFS order and count missing siblings."""
    leaves = []

    def walk(v):
        if v >= n:
            leaves.append(v)
        else:
            walk(2*v)
            walk(2*v+1)

    walk(1)

    @lru_cache(maxsize=None)
    def cost(draws):
        visited = set()
        for p in draws:
            v = leaves[p]
            while v:
                visited.add(v)
                v //= 2
        return sum(widths[v.bit_length()-2] for v in visited
                   if v > 1 and (v ^ 1) not in visited)

    return lambda ps: cost(frozenset(ps))


def boundary(j, n):
    """First 40-bit draw projecting to j or above, by binary search."""
    lo, hi = 0, 1 << 40
    while lo < hi:
        mid = (lo+hi)//2
        if mid*n >> 40 < j:
            lo = mid+1
        else:
            hi = mid
    return lo


def release_moment(i, n, q):
    """Independent first moment via the probability of missing each sibling.

    Only the third production tree is ragged. Its deep prefix is the first
    eighth of the full-depth slots. Process the first three levels directly
    and group the two uniform-depth regions below them by phase mod 9.
    """
    height = (n-1).bit_length()
    deep = 2*n - (1 << height)
    words = 1 << 40
    total = 0

    def endpoint(slot):
        return boundary(slot if slot <= deep else (slot+deep)//2, n)

    for depth in range(height):
        parents = 1 << depth
        half = 1 << (height-depth-1)
        if i < 2:
            groups = [(0, parents, 1)]
        elif depth < 3:
            groups = [(0, parents, parents)]
        else:
            groups = [(0, parents//8, 9)]
            if half > 1:
                groups.append((parents//8, parents, 9))
        width = 31 - (height-depth <= pmf.schedule.SHORT[i]) \
                   - (height-depth <= pmf.schedule.SHORTEST[i])
        for lo, hi, period in groups:
            for j in range(lo, min(lo+period, hi)):
                a, b, c = (endpoint((2*j+k)*half) for k in range(3))
                multiplicity = len(range(j, hi, period))
                # All draws skip the sibling, except those that also skip
                # the child. Sum the two possible orientations.
                one = (words-b+a)**q + (words-c+b)**q - 2*(words-c+a)**q
                total += multiplicity*width*one
    return total


class MerklePMF(unittest.TestCase):
    def test_all_word_tuples(self):
        for bits in range(5):
            for n in range(1, 16):
                widths = [0, 7, 3, 5][:(n-1).bit_length()]
                cost = path_oracle(n, widths)
                projected = [u*n >> bits for u in range(1 << bits)]
                for q in range(5 if bits < 4 else 4):
                    oracle = Counter(cost(ps) for ps in product(projected, repeat=q))
                    self.assertEqual(pmf.counts(n, q, widths, bits=bits), dict(oracle),
                                     (bits, n, q))

    def test_all_leaf_tuples_40bit(self):
        for n in range(1, 16):
            cuts = [boundary(j, n) for j in range(n+1)]
            sizes = [b-a for a, b in zip(cuts, cuts[1:])]
            self.assertEqual(sizes, [pmf.leaf_weight(j, n) for j in range(n)])
            height = (n-1).bit_length()
            widths = [31]*max(0, height-2) + [30]*min(height, 2)
            cost = path_oracle(n, widths)
            for q in range(5):
                oracle = Counter()
                for ps in product(range(n), repeat=q):
                    oracle[cost(ps)] += prod(sizes[p] for p in ps)
                self.assertEqual(pmf.path_counts(2, n, q), dict(oracle), (n, q))

    def test_schedule_heap(self):
        for i, n in enumerate((37, 7, 5)):
            cost, heap = pmf.schedule.path_functions(i, n)
            oracle = Counter()
            for ps in product(range(n), repeat=3):
                self.assertEqual(cost(ps), heap(ps))
                oracle[heap(ps)] += prod(pmf.leaf_weight(p, n) for p in ps)
            self.assertEqual(pmf.path_counts(i, n, 3), dict(oracle))

    def test_packed_convolution(self):
        a = {3*i+7: (1 << (i%500))+2 for i in range(290)}
        b = {2*i+1: 10**(i%90) for i in range(220)}
        expected = Counter({8: 3})
        for x, u in a.items():
            for y, v in b.items():
                expected[x+y] += 9*u*v
        actual = {8: 3}
        pmf._convolve(actual, a, b, 9)
        self.assertEqual(actual, dict(expected))

    def test_single_draw_release(self):
        for i, n in enumerate(pmf.schedule.BASE):
            height = (n-1).bit_length()
            deep = 2*n-(1 << height)
            mass = boundary(deep, n)
            cost, _ = pmf.schedule.path_functions(i, n)
            oracle = Counter({cost([0]): mass})
            if deep < n:
                oracle[cost([deep])] += (1 << 40)-mass
            self.assertEqual(pmf.path_counts(i, n, 1), dict(oracle))

    @unittest.skipUnless(os.getenv("RF_FULL_PMF"), "set RF_FULL_PMF=1 for production trees")
    def test_release(self):
        for i, (h, n, q, observed) in enumerate(zip(
                pmf.sparse_counts(), pmf.schedule.BASE, (17, 12, 10), (9147, 6567, 4762))):
            self.assertIn(observed, h)
            self.assertEqual(sum(h.values()), 1 << (40*q))
            self.assertEqual(sum(k*v for k, v in h.items()), release_moment(i, n, q))

            self.assertEqual(first_eligible.layer(i,n,q)*sum(h.values()), sum(k*v for k,v in h.items()))

    def test_first_moment(self):
        for n in range(1,43):
            widths = [29+i%3 for i in range((n-1).bit_length())]
            for bits in (0,3,7,40):
                for q in range(6):
                    h = pmf.counts(n,q,widths,bits=bits)
                    self.assertEqual(first_eligible.numerator(n,q,widths,bits),
                                     sum(x*p for x,p in h.items()), (n,q,bits))

    def test_invalid_inputs(self):
        for args in [(0, 1, []), (1, -1, []), (3, 1, [1]), (2, 1, [-1])]:
            with self.assertRaises(ValueError):
                pmf.counts(*args)


if __name__ == "__main__":
    unittest.main()
