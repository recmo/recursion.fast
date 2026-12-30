"""Cross-check the block kernel against unrounded binomial sums."""
import ctypes
from fractions import Fraction as Q
from pathlib import Path
import subprocess
import tempfile
import unittest

GRID = 10**10
P = 10**7
UNIT = 10**11
SOURCE = r"""
#include "radius_slots.cpp"
#ifdef RATIONAL_TILT
extern "C" void tilt_lines(L l,L h,L* out){
  Chords cell(l,h);
  for(auto& side:cell.side){
    *out++=side.lower;
    *out++=side.tilt;
  }
}
#endif
extern "C" void shared(L* out){
  frequencies.clear();
  // Two cells require lengths 5 and 6 at their common endpoint.
  // Descendants of 5 are 2 and 3. Length 6 adds only its own power.
  auto& at = frequencies[Y/2];
  at.full.set(5);
  at.all.set(5);
  at.all.set(6);
  frequencies[Y].all.set(2);
  projection_counts(out);
}
#ifdef COARSE
extern "C" void combined(L l,L h,const L* p,L size,L* out){
  Chords cell(l,h);
  const L* end=p+size;
  Collected data;
  data.read(p);
  assert(p==end && data.rows.size()==1);
  L constraints[2]={P/4,-P/5};
  for(auto& side:cell.side){
    I value=data.score(side.powers,constraints,0);
    // Exact signed output in two base-10^12 pieces.
    *out++=value/1000000000000;
    *out++=value%1000000000000;
  }
}
#endif
extern "C" void sample(L l,L h,int a,int b,L* out){
  Chords cell(l,h);
  for(auto& side:cell.side){
    const auto& p=side.powers;
    auto first=p.at(a).last;
    auto block=p.at(b-a);
    for(auto hits:{first*block.last,first*block.sum,first*block.indexed})
      for(auto x:{hits.miss,hits.one}){
        *out++=x.lo;
        *out++=x.hi;
      }
    *out++=p.linear(a,b,-12,3,7);
    *out++=p.cut(b,1);
    *out++=p.cut(b,-1);
    Slot s{};
    for(L d:{-1L,P/8})for(L z:{P/4,3*P/4}){
      s.d=d; s.z=z; s.a=30000; s.b=40000;
      for(int j:{0,1})
        *out++=group_clip(s,p,a,b,P/10,-P/20,j,8);
    }
  }
}
"""


class Jump(unittest.TestCase):
    flags = []
    @classmethod
    def setUpClass(cls):
        with tempfile.TemporaryDirectory() as work:
            lib = Path(work)/"jump.so"
            subprocess.run(["g++", "-std=c++17", "-shared", "-fPIC", "-O2",
                            "-DCHORDS", "-DGROUPS", "-DJUMP", "-DMARKS=67200", *cls.flags,
                            "-fsanitize=undefined", "-fsanitize-undefined-trap-on-error",
                            "-I", str(Path(__file__).parent), "-x", "c++", "-", "-o", str(lib)],
                           input=SOURCE, text=True, check=True)
            kernel = ctypes.CDLL(str(lib))
            if "-DRATIONAL_TILT" in cls.flags:
                cls.tilt_lines = kernel.tilt_lines
                cls.tilt_lines.argtypes = [ctypes.c_int64, ctypes.c_int64,
                                           ctypes.POINTER(ctypes.c_int64)]
                cls.tilt_lines.restype = None
            cls.shared = kernel.shared
            cls.shared.argtypes = [ctypes.POINTER(ctypes.c_int64)]
            cls.shared.restype = None
            if "-DCOARSE" in cls.flags:
                cls.combined = kernel.combined
                cls.combined.argtypes = [ctypes.c_int64, ctypes.c_int64,
                                         ctypes.POINTER(ctypes.c_int64), ctypes.c_int64,
                                         ctypes.POINTER(ctypes.c_int64)]
                cls.combined.restype = None
            cls.sample = kernel.sample
            cls.sample.argtypes = [ctypes.c_int64, ctypes.c_int64, ctypes.c_int, ctypes.c_int,
                                   ctypes.POINTER(ctypes.c_int64)]
            cls.sample.restype = None

    def test_blocks(self):
        for l,h in [(0,1), (12,19), (GRID//40,GRID//30),
                    (GRID//4,GRID//2), (GRID-1,GRID)]:
            for a,b in [(0,1), (0,2), (2,7), (9,40)]:
                with self.subTest(l=l,h=h,a=a,b=b):
                    self.check_block(l,h,a,b)

    def check_block(self,l,h,a,b):
        out = (ctypes.c_int64*46)()
        self.sample(l,h,a,b,out)
        for t in (Q(0), Q(1), Q(1,3), Q(1,2), Q(2,3)):
            y = (l+(h-l)*t)/GRID
            x = 1-y
            miss = [x**i for i in range(a+1,b+1)]
            one = [i*y*x**(i-1) for i in range(a+1,b+1)]
            if t in (0,1):
                offset = 23*int(t)
                for j,seq in enumerate((miss,one)):
                    for k,v in enumerate((seq[-1],sum(seq),sum(i*w for i,w in enumerate(seq)))):
                        low = offset+2*j+4*k
                        self.assertLessEqual(out[low],UNIT*v)
                        self.assertLessEqual(UNIT*v,out[low+1])
            tails = [[1-u-v for u,v in zip(miss,one)], [1-u for u in miss]]
            def bound(j):
                return ((1-t)*out[j]+t*out[j+23])/P
            cost = sum((-12+3*i)*w for i,w in enumerate(one))+7*sum(tails[0])
            self.assertLessEqual(bound(12),cost)
            self.assertLessEqual(bound(13),tails[0][-1])
            self.assertLessEqual(tails[0][-1],bound(14))
            for mode in range(4):
                z = Q(1,4) if mode%2==0 else Q(3,4)
                for j,seq in enumerate(tails):
                    r = len(seq)
                    mean = sum(seq)/r
                    var = sum(u*(1-u)*y/x for u in seq) if x else Q(0)
                    def square(u):
                        return max(0,u-z-Q(1,10),z+Q(1,20)-u)**2
                    if "-DCOARSE" in self.flags:
                        loss = r*square(mean)+sum((u-mean)**2 for u in seq)
                    else:
                        loss = sum(square(u) for u in seq)
                    J = 2*z*sum(seq)-r*z*z+loss
                    if mode<2:
                        value = Q(2,5)*sum(seq)-Q(3,10)*(J+var/10)
                    else:
                        a0,d = Q(24838,67200),Q(1,8)
                        M = Q(9,10)*J+(Q(1,10)-2*a0)*sum(seq)+r*a0*a0+Q(9,100)*var
                        value = (sum(seq)+r*a0)/2-(r*d+M/d)/4
                    self.assertLessEqual(bound(15+2*mode+j),value)


class Coarse(Jump):
    flags = ["-DCOARSE"]

    def test_shared_lengths(self):
        counts = (ctypes.c_int64*2)()
        self.shared(counts)
        self.assertEqual(list(counts), [3, 2])

    def test_collection_against_unrounded_trials(self):
        from radius_collect import SCALE, U, collect

        k,m = 24838,67200
        a = Q(k,m)
        r = 6
        # Both trials use the same range, opposite price signs and two
        # corrections. Exercise each of the three clipping estimates.
        corr = [1,0,400000,1,1,250000]
        quad = [-1,P//4,123456,40000,30000,*corr]
        moment = [P//8,3*P//4,0,0,0,*corr]
        chord = [0,0,0,0,0,0,0]
        data = collect([
            [12345,r+1,3*U,-11*U,0,1,r,-7*U,-2*U,5*U,U,*quad,*moment],
            [6789,r+1,U,-19*U,0,1,r,4*U,-U,U,2*U,*moment,*chord],
        ],k,m,False)
        self.assertEqual(data[2],1)
        buf = (ctypes.c_int64*len(data))(*data)
        res = (ctypes.c_int64*4)()
        for l,h in [(0,1),(GRID//16,GRID//12),(GRID//4,GRID//2),(GRID-1,GRID)]:
            self.combined(l,h,buf,len(data),res)
            endpoints = [Q(res[i]*10**12+res[i+1],SCALE*P*P) for i in (0,2)]
            for t in (Q(0), Q(1,3), Q(1,2), Q(1)):
                y = (l+(h-l)*t)/GRID
                x = 1-y
                hits = [i*y*x**(i-1) for i in range(1,r+1)]
                one = [1-x**i for i in range(1,r+1)]
                two = [u-h0 for u,h0 in zip(one,hits)]
                def clip(seq,z,moment):
                    mean = sum(seq)/r
                    radius = max(0,mean-z-Q(1,10),z+Q(1,20)-mean)
                    variance = sum(u*(1-u)*y/x for u in seq) if x else Q(0)
                    J = 2*z*sum(seq)-r*z*z+r*radius**2+sum((u-mean)**2 for u in seq)
                    if moment:
                        M = Q(9,10)*J+(Q(1,10)-2*a)*sum(seq)+r*a*a+Q(9,100)*variance
                        return (sum(seq)+r*a)/2-(Q(r,8)+8*M)/4
                    return Q(r*123456,P)+Q(2,5)*sum(seq)-Q(3,10)*(J+variance/10)
                row1 = sum((-7+2*i)*u for i,u in enumerate(hits))+5*sum(two)
                row1 += clip(two,Q(1,4),False)+3*clip(one,Q(3,4),True)
                row2 = sum((4+i)*u for i,u in enumerate(hits))+sum(two)
                row2 += 2*clip(two,Q(3,4),True)+a*sum(one)
                exact = (12345*(m*row1-11)+6789*(m*row2-19))/(k*r)
                self.assertLessEqual((1-t)*endpoints[0]+t*endpoints[1],exact)


class SimpleHistory(Coarse):
    flags = ["-DCOARSE","-DSIMPLE_HISTORY","-DRATIONAL_TILT"]

    def test_tilt_search_bounds(self):
        from radius_pipeline import cell_constants
        peak = 389*GRID//1000
        for left,right in [(0,1),(0,GRID//2200),(peak-1,peak),
                           (peak,peak+1),(GRID//2,GRID),(GRID-1,GRID)]:
            out = (ctypes.c_int64*4)()
            self.tilt_lines(left,right,out)
            for i,side in enumerate(cell_constants(left,right,False,True)):
                self.assertLessEqual(out[2*i],side[4])
                self.assertGreaterEqual(out[2*i+1],side[5])
