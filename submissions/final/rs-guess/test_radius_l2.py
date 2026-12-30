"""Small independent checks for the L2 band generator."""
from fractions import Fraction as F
import unittest

from radius_l2_bands import assembly, bands, compact_bands, generate
from radius_l2_group import D, K, M, N, COST, S, TARGET, U, block, cover, grouped, hit, partition, trial


def chance(x, i):
    y = F(x, D)
    return 0 if i < 2 else 1-(1-y)**(i-1)*(1+(i-1)*y)


class BlockTests(unittest.TestCase):
    def test_exact_enclosures(self):
        for x in (0, 1, 23000, 24609591, D-1, D):
            for a, b in ((1, 2), (1, 23), (7, 29), (45, 46)):
                values = [chance(x, i)*S for i in range(a, b)]
                mean = sum(values)/len(values)
                lo, hi, first, last = block(x, a, b)
                self.assertLessEqual(lo, mean)
                self.assertGreaterEqual(hi, mean)
                self.assertLessEqual(first, values[0])
                self.assertGreaterEqual(last, values[-1])
                self.assertEqual(hit(x, a)[0], first)
                self.assertEqual(hit(x, b-1)[1], last)

    def test_grouped_gain(self):
        t, count = 26, 159503725
        lo, hi = D//9, D//4
        ds = [(13, D//5), (12, D//3)]
        groups = [(0, 1, K*D//M), *partition(t, ds, 4)]
        check = grouped(t, ds, lo, hi, count, 4)
        ratio = F(K, M)
        for p, x, y in ((0, 0, 1), (0, lo//2, hi), (1, lo, hi), (1, hi, D)):
            for z in (x, (x+y)//2, y):
                total = 0
                for a, b, d in groups:
                    for i in range(a, b):
                        v, l, h = (chance(r, i) for r in (z, lo, hi))
                        save = (F(12, 25)*max(0, v-h)**2 if p else ratio*max(0, l-v)**2)
                        loss = ((v-ratio)**2 + ratio*v*(1-v) + F(N, 4*M*count)
                                + F(COST, S)*(1-l)**2 - save)
                        total += (v+ratio)/2 - F(d, 4*D) - loss*D/(4*d)
                self.assertLessEqual(check(x, y, p), total*S)

    def test_bands(self):
        rows = list(bands())
        self.assertEqual([sum(len(r[-1]) for _, r in region)
                          for region in (rows[:31], rows[31:])], [76, 250])
        positions = blocks = 0
        for _, row in rows:
            for _, kind, t, *args in row[-1]:
                if kind != "t":
                    continue
                groups = list(partition(t, args[-1], 16))
                self.assertTrue(all(d >= 14900000 for _, _, d in groups))
                self.assertEqual(groups[0][0], 1)
                self.assertEqual(groups[-1][1], t)
                self.assertTrue(all(b == c for (_, b, _), (c, _, _) in zip(groups, groups[1:])))
                positions += t
                blocks += 1+len(groups)
        self.assertEqual((positions, blocks), (377809, 1560))

    def test_compact_certificate(self):
        rows = list(compact_bands())
        self.assertEqual(len(rows), 41)
        self.assertIn("Segment 2 159503725 0 D 9", assembly(True))
        self.assertIn("Segment 0 2552059616 0 D 134", assembly(False))
        cells = positions = pieces = masks = 0
        for count, row, budget in rows:
            (o, outside), (i, inside) = cover(row, count, budget)
            self.assertGreater((1000*M-TARGET)*o + TARGET*i, 0)
            self.assertEqual((outside[-1], inside[-1]), (row[1], D))
            cells += len(outside) + len(inside)
            for _, kind, t, *args in row[-1]:
                if kind != "t":
                    continue
                groups = list(partition(t, args[-1], budget))
                self.assertTrue(all(d >= 14900000 for _, _, d in groups))
                positions += t
                masks += 1
                pieces += 1 + len(groups)
        self.assertEqual((cells, masks, positions, pieces), (2185, 38, 46108, 310))

    def test_chord_cover(self):
        for i in (0, 44, 70):
            count, row = list(bands())[i]
            lo, hi, dual, *rest = row
            fee = rest[0] if len(rest) == 2 else 0
            terms = [trial(t, lo, hi, count, 16) for t in rest[-1]]

            def outside(x, y):
                adjustment = dual*S*U*(M*D-N*y)//(N*y) + fee*S*U*(-2*TARGET)//(1000*M)
                return adjustment + sum(f(x, y, False) for f, _ in terms)

            (limit, xs), (inside, ys) = cover(row, count)
            self.assertGreater((1000*M-TARGET)*limit + TARGET*inside, 0)
            self.assertEqual((xs[-1], ys[-1]), (hi, D))
            self.assertGreaterEqual(outside(0, xs[0]), limit)
            for x, y in zip(xs, xs[1:]):
                self.assertLess(x, y)
                debt = sum(penalty(x, y) for _, penalty in terms)
                self.assertGreaterEqual(min(outside(x, x), outside(y, y))-debt, limit)

    def test_generated_boundary(self):
        data = generate(0, *next(bands()))
        self.assertIn("data.Covered true", data)
        self.assertIn("data.Covered false", data)
        self.assertIn("theorem done : data.Done", data)
        self.assertNotIn("sorry", data)
