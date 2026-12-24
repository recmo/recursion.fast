"""Small checks for the analytical model and its isolated reference codec."""
from itertools import product
from math import fsum
import unittest

import wire_savings as w


class Wire(unittest.TestCase):
    def setUp(self):
        self.codec = w.OpeningCodec()
        self.logical = bytearray((i*37+3)%256 for i in range(w.PATHS+2000))
        for p in self.codec.rows:
            self.logical[p:p+64] = bytes(64)
        for p, bits in zip(self.codec.compact, self.codec.widths, strict=True):
            self.logical[p:p+8] = ((1 << bits)-1).to_bytes(8, "little")

    def roundtrip(self, raw):
        physical = self.codec.encode(self.logical)
        self.assertEqual(len(self.logical)-len(physical), 1087 if raw else 1220)
        self.assertEqual(physical[w.TABLE] & 1, raw)
        self.assertEqual(self.codec.decode(physical), self.logical)
        for p, n in [(0,6208), (6208,32), (7280,32), (12664,32),
                     (7216,64), (12600,64), (16704,2112)]:
            self.assertEqual(physical[p:p+n], self.logical[p:p+n])

    def test_roundtrip(self):
        self.roundtrip(False)
        for p, bits in zip(self.codec.compact, self.codec.widths, strict=True):
            for x in (1 << bits, (1 << 64)-1):
                self.logical[p:p+8] = x.to_bytes(8, "little")
                self.roundtrip(True)
            self.logical[p:p+8] = bytes(8)

    def test_rejection(self):
        with self.assertRaises(ValueError):
            self.codec.decode(bytes(w.PATHS-1))
        with self.assertRaises(ValueError):
            self.codec.encode(self.logical[:w.PATHS+1219])
        self.logical[w.TABLE] = 3
        with self.assertRaises(ValueError):
            self.codec.decode(self.logical)
        with self.assertRaises(ValueError):
            self.codec.encode(self.logical)

    def test_greedy(self):
        ts = [w.WORDS//4, w.WORDS//9, w.WORDS//13]
        for widths in w.allocations(ts, 14):
            oracle = min(w.fit_failure(ts, ws) for ws in product(range(1,13), repeat=3)
                         if sum(ws) == sum(widths))
            self.assertAlmostEqual(oracle, w.fit_failure(ts, widths))

    def test_rice_rounding(self):
        # For p=1/2 the selected k is zero. Enumerate both quotient
        # terminators and raw escapes explicitly, including byte rounding.
        table = [(j+1, 2**(-j-1)) for j in range(32)] + [(96, 2**-32)]
        expected = fsum(((1+a+b+7)//8)*x*y for a,x in table for b,y in table)
        measured, _ = w.bounded_rice([w.WORDS//2]*2, 17)
        self.assertAlmostEqual(measured, expected)
        count, tail = w.bounded_rice(w.FRONT+w.OPEN, 1382)
        self.assertAlmostEqual(count, 89.36859563)
        self.assertLess(tail, -1800)

    def test_tail_and_duplicates(self):
        self.assertLess(w.union(w.OPEN, w.OPEN_BITS), 2**-210)
        self.assertLess(w.union(w.FRONT, w.FRONT_BITS), 2**-44)
        self.assertGreater(w.union(w.FRONT, w.FRONT_BITS), 2**-45)
        for n in (1, 2, 4, 8):
            q = 3
            total = sum(q-len(set(ps)) for ps in product(range(n), repeat=q))
            self.assertEqual(w.duplicate_bytes(n, q, 1)*n**q, total)
        self.assertLess(fsum(float(w.duplicate_bytes(n,q,b)) for n,q,b in zip(
            w.model.BASE, w.QUERIES, (192,256,240), strict=True)), 0.012)


if __name__ == "__main__":
    unittest.main()
