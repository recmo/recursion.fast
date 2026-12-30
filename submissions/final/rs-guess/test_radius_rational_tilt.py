"""Check the collision columns against exact rational values from the paper."""
from fractions import Fraction
import unittest

from radius_pipeline import cell_constants, rational_tilt, tilt_floor, P, Y


def exact(y,peak):
    return (1 + 3*(y-Fraction(peak,1000))/4096)**-4096


class Tilt(unittest.TestCase):
    def test_floor(self):
        for peak in (278,389):
            for x in (0,1,peak*10**7,Y//2,Y-1,Y):
                self.assertEqual(tilt_floor(x,peak),int(10**13*exact(Fraction(x,Y),peak)))

    def test_whole_cells(self):
        for middle,peak in enumerate((389,278)):
            for l,h in [(0,1),(0,Y),(Y//8,Y//4),(Y//2-1,Y//2),(Y-1,Y)]:
                left,right = cell_constants(l,h,middle,rational=True)
                for t in (Fraction(0),Fraction(1,3),Fraction(1,2),Fraction(1)):
                    y = ((1-t)*l + t*h)/Y
                    z = P*y*exact(y,peak)
                    self.assertTrue((1-t)*left[4]+t*right[4] <= z)
                    self.assertTrue(z <= (1-t)*left[5]+t*right[5])
                lo,hi = rational_tilt(l,h,peak)
                self.assertLessEqual(lo[1],lo[0])
                self.assertLessEqual(hi[1],hi[0])

    def test_decreasing_pair_can_be_negative(self):
        self.assertLess(rational_tilt(0,Y,389)[0][1],0)
