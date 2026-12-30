"""Regression checks for the common conditional clipping partitions."""
from fractions import Fraction
import json
from pathlib import Path
import unittest

from radius_chord import GRID
from radius_moments import shared_chords


class SharedClipping(unittest.TestCase):
    def test_partitions(self):
        data = json.loads(Path(__file__).with_name("radius_cclose.json").read_text())
        for params, count in (((24838,67200,100),59), ((1556,5880,142),76),
                              ((24838,69000,100),59), ((1556,6000,142),77),
                              ((24838,70000,100),65), ((1556,6100,142),81)):
            rows, pieces = shared_chords(*params, data)
            self.assertEqual(len(rows), 185)
            self.assertEqual(len(pieces), count)
            start = 0
            for l,r,u,v,_ in pieces:
                self.assertEqual(l, start)
                self.assertGreater(r, l)
                start = r
                # Independently minimize chord minus quadratic at its
                # vertex clamped to the interval, without the square test.
                slope = Fraction(v-u, r-l)
                for c,b,h in rows.tolist():
                    x = (100*b*GRID - slope*GRID**2)/(200*h)
                    x = max(Fraction(l), min(Fraction(r), x))
                    z = x / GRID
                    self.assertGreaterEqual(u + slope*(x-l), c + 100*z*(b-h*z))
            self.assertEqual(start, GRID)
