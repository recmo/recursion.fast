"""Regression tests for the two collision regimes in the slot checker."""
import unittest
from unittest.mock import call, patch

import radius_blend as blend
import radius_slots as slots
from radius_blend import U, log, up


class PackedScores(unittest.TestCase):
    def test_signed_columns(self):
        from radius_aux_kernel import pack_score
        for n in (0, 1, 31):
            base = 1 - 2**168
            weights = [2**96-1-i for i in range(n)]
            left = [i-2**63 for i in range(n)]
            right = [2**63-i-1 for i in range(n)]
            row = pack_score((base, weights, left, right))
            self.assertEqual(row % 32, n)
            self.assertEqual((row >> 5) % 2**169 - 2**168, base)
            row >>= 174
            for w,x,y in zip(weights,left,right,strict=True):
                self.assertEqual(row % 2**96, w)
                self.assertEqual((row >> 96) % 2**64 - 2**63, x)
                self.assertEqual((row >> 160) % 2**64 - 2**63, y)
                row >>= 224
            self.assertEqual(row, 0)


class RepeatCharge(unittest.TestCase):
    def test_deleting_a_hit_from_a_surviving_star(self):
        # A three-hit star becoming a two-hit star loses the hit odds
        # as well as an edge. Compare fifth powers to clear X = 281/5.
        odds = blend.D - 1
        self.assertGreater((1 << 281) * odds**5, 1 << (5 * 60))
        self.assertLess((1 << 281) * odds**5, 1 << (5 * 83))
        with patch.multiple(blend, price=281, X=281*U//5, k=101,
                            m=590, n=2752512):
            def fee(size):
                return blend.prefix(7120, 30565, 30, 8, N=size, loss=3341)[1]

            # One more expected repeat must cost 83 bits per mark.
            pairs = 7120 * 7119 // 2
            self.assertEqual(fee(pairs) - fee(pairs//2), 83 * 590 * U)

    def test_root_cut_selects_the_regime_even_below_another_cut(self):
        left = [[0]*6, [[1]]]
        right = [[0]*5, [[2]]]
        for middle, cutoff in ((False, 2000000), (True, 1800000)):
            tree = [0, cutoff, [2, 0, left, left], right]
            with patch.multiple(slots, partition=True, middle=middle, bands=1), \
                    patch.object(slots, "prepare", return_value=[]) as prepare, \
                    patch("builtins.print"):
                slots.check_tree([(0, 1, tree)], lambda *_: 0)
                self.assertEqual(prepare.call_args_list, [
                    call([1], 4, low=True), call([1], 4, low=True), call([2], 3, low=False)
                ])

    def test_pair_price_does_not_select_the_collision_bound(self):
        # Nine identical slots, with r = 1/2 and the slope capped at one.
        # The last pair price exceeds the first by exactly eight bits.
        clip = [0, 0, [], []]
        for middle, k, m, n, high_n, low_n in (
            (False, 24838, 64000, 12582912, 295000, 14000000),
            (True, 1556, 5600, 6029312, 524288, 9000000),
            (True, 1556, 5450, 5242880, 1000000, 50000000),
        ):
            with patch.multiple(slots, partition=True, tilt=True, ladder=True,
                                middle=middle, compact=m==5450, k=k, m=m, n=n, N=high_n,
                                prices=lambda r, theta, loss: (-U, 0, U)):
                rank = 63*U
                F = log(1 << 64, k+2)
                for q in (1, 10**7):
                    empty = slots.S - 45*q
                    last = F + log(q, empty)
                    self.assertEqual(last-8*U > 0, q > 1)
                    charge = max(last, 9*U) + rank-U
                    fee = n*log(empty, slots.S) - rank*9*k - (280+80)*U
                    if m != 5450:
                        fee += 10*log(1, n*10+1)
                    term = [1, 10, 2, [[9, q, slots.D//2, clip, clip, U, 0]]]
                    for low, denominator in ((False, high_n), (True, low_n)):
                        with self.subTest(middle=middle, q=q, low=low):
                            got = slots.prepare(term, 3, low=low)[3]
                            self.assertEqual(got, fee-up(45*m*charge, denominator))
                            if m != 5450:
                                with patch.object(slots, "coarse", True):
                                    exact = slots.prepare(term, 3, low=low)[3]
                                self.assertEqual(exact-got, 17*U-10*log(1, n*10+1))


class RevealCredit(unittest.TestCase):
    def test_entropy_and_singleton_charges_are_paired(self):
        k, m, n = 101, 500, 2490368
        clip = [0, 0, [], []]
        term = [1, 10, 2, 0, [[9, 10**7, slots.D//2, clip, clip, U, 1]]]
        with patch.multiple(slots, partition=True, tilt=True, ladder=True,
                            middle=False, reveal=True, k=k, m=m, n=n,
                            N=65536, bands=34, beta0=U, create=True):
            for low, denominator in ((False, 65536), (True, 1 << 24)):
                # Change only the entropy band. The repeat debit cancels.
                first = slots.prepare(term, 3, low=low, band=0)
                self.assertEqual(first[4], 0)
                term[3] = 1
                base = slots.prepare(term, 3, low=low, band=0)
                late = slots.prepare(term, 3, low=low, band=25)
                self.assertEqual(late[3]-base[3], 10*45*U)
                self.assertEqual(late[4], up(77*U*m*10, m-k+1))
                self.assertEqual(base[4], late[4])
                charge = first[6+1] + 8*U + first[6+4] + first[2] + 2*U
                debit = lambda c: up(c*m*45, denominator)
                self.assertEqual(base[3]-first[3],
                                 10*(76*U+6*log(m*m,n*k)-102)
                                 + debit(charge)-debit(charge+up(154*U,m-k+1)))
                term[3] = 0


class TwoBlockClipping(unittest.TestCase):
    def test_shared_secants(self):
        from fractions import Fraction
        from radius_lift import D, GRID, STEP, debit_table

        self.assertEqual(GRID*STEP, D)
        for L in (80, 120, 140):
            table = debit_table(L)
            self.assertEqual(len(table), GRID+1)
            for i, d in enumerate(table):
                self.assertTrue(0 <= d < 2**44)
                self.assertGreaterEqual(16*L*d*(i*STEP+d), D**2)
                if i:
                    self.assertLessEqual(d, table[i-1])
            for i, j in ((0, 0), (0, 1), (0, GRID), (34, 400), (GRID-1, GRID)):
                for t in (Fraction(1, 3), Fraction(2, 5)):
                    x = ((1-t)*i+t*j)*STEP
                    d = (1-t)*table[i]+t*table[j]
                    self.assertGreaterEqual(16*L*d*(x+d), D**2)

    def test_rounding_and_reuse(self):
        from fractions import Fraction as Q
        from radius_lift import D, GRID, STEP, U, debit_table, late_slopes, slope, prev_upper

        for L in (80, 120, 140):
            table = debit_table(L)
            for j, r in enumerate(late_slopes(L)):
                self.assertEqual(r, slope(table, 0, j))
                self.assertTrue(0 <= r <= U)
                self.assertGreaterEqual(U*table[0]-r*j*STEP, U*table[j])
            for i, j in ((23, 23), (17, 18), (155, GRID)):
                s = slope(table, i, j)
                self.assertGreaterEqual(U*table[i]-s*(j-i)*STEP, U*table[j])
        for t in (1, 2, 3, 5, 65, 200):
            for z in (1, D//200, D//2, D-1, D):
                x = Q(D-z, D)
                tail = 0 if t < 3 else 1-x**(t-2)*(1+(t-2)*(1-x))
                self.assertGreaterEqual(prev_upper(t,z), D*tail)

    def test_signed_agreement_price(self):
        from fractions import Fraction
        from math import floor
        from radius_lift import D, U, reprice

        c,b,k,m = 2,4,3,7
        terms = [(2,4,9,13,6,-5),(4,7,3,1,7,-31),(9,2,4,1,6,-8)]
        for dual in (-11,0,9):
            cash, prices = reprice(c,b,terms,k,m,13,-17,dual)
            exact = dual*U*U*Fraction(k*D,m)
            for (_,w,*_,fee),(t,_,_,J) in zip(terms,prices,strict=True):
                exact += U*(w*fee-13*J)
                if t>=b:
                    exact += U*J*((t-c-1)*Fraction(k*D,m)-17*(t-c))
            self.assertEqual(cash,floor(exact))

    def test_collected_prices_against_slots(self):
        from radius_lift import D, U, collect_prices, reprice

        c, b = 3, 5
        a, m = D//4, 4
        zero, debit = -D//20, D//10
        tails = [0, 0, D//8, D//6, D//5, D//3, D//2, 2*D//3, 3*D//4]
        terms = [(t, 17+t, 102, 55, 39, -7*t) for t in (c,b,6,8)]
        for selected in (terms, terms[:1], terms[1:], []):
            cash, prices = reprice(c,b,selected,1,m,debit,zero)
            late = [0 if t <= b else U//(t-b+1) for t,*_ in prices]
            for s in (0, U//5, U):
                e = U*D//20
                base,H,B,mc,mb,weights = collect_prices(c,b,cash,prices,(s,e),late)
                score = (base + H*tails[c] - B*tails[b] + mc*sum(tails[:c])
                         + mb*sum(tails[:b]))
                score += sum(R*tails[t]+V*sum(tails[:t]) for t,R,V in weights)
                direct = 0
                for term, price, r in zip(selected, prices, late, strict=True):
                    t,R,V,J = price
                    gain = -U*debit
                    for i in range(t):
                        mark = tails[i] if i<=c else a if i>=b else tails[i]+a-tails[b]
                        gain += U*mark
                        if i<c:
                            gain += s*(tails[c]-tails[i])-e
                        elif i<b:
                            gain += U*zero
                        else:
                            gain += U*zero+r*(tails[i]-tails[b])
                    direct += U*(term[1]*term[-1]+R*tails[t]+V*sum(tails[:t]))+J*gain
                self.assertEqual(score, direct)

    def test_cleared_offsets(self):
        from fractions import Fraction as Q
        from math import ceil
        from radius_lift import D, corrections, endpoint

        for t in (2, 3, 83, 19800, 32768):
            n = t - 1
            for l,h in ((1,2), (D//8192,D//4096), (D//7,D//2), (D-1,D)):
                p,P,s,S,a,A = endpoint(t,l)
                q,Qh,r,R,b,B = endpoint(t,h)
                delta = Q(h-l,D)
                U = delta*n*A - (p-Qh)
                V = max(0,p-Qh-delta*n*B)
                Us = (delta*(S-r) - (delta*n*a-(P-q)))*Q(D,l)
                Ls = max(0,(delta*(s-R) - (P-q-delta*n*b))*Q(D,h))
                five = (n*delta*(P-q)-(1+n*Q(l,D))*V,
                        (1+n*Q(h,D))*U-n*delta*(p-Qh),
                        (n-1)*U-2*Ls,2*Us-(n-1)*V,Us-n*V)
                self.assertEqual(corrections(t,l,h),tuple(ceil(Q(max(0,z),4)) for z in five))

    def test_geometric_corrections(self):
        from fractions import Fraction as Q
        from radius_lift import D, corrections, totals, lower_power

        def exact(t,z):
            x = 1-Q(z,D)
            tail = [1-x**i-i*(1-x)*x**(i-1) if i else 0 for i in range(t+1)]
            return [tail[t]*D, sum(tail[:t])*D, tail[t]*D/(1-x)]

        for lo,hi in ((1,2), (D//8192, D//4096), (D//7, D//2), (D//2, D), (D-1, D)):
            for t in (0, 1, 2, 3, 5, 16, 29, 65):
                a, b = totals(t,lo), totals(t,hi)
                offsets = corrections(t,lo,hi)
                for w in (0, Q(1,7), Q(1,2), Q(4,5), 1):
                    hit, marks, pair = exact(t,lo+(hi-lo)*w)
                    values = [hit,hit,marks,marks,pair]
                    for i,value in enumerate(values):
                        chord = (1-w)*a[i]+w*b[i]
                        if i in (0,2,4):
                            self.assertLessEqual(chord-offsets[i],value)
                        else:
                            self.assertLessEqual(value,chord+offsets[i])
        for n in (0,1,2,29,1000,19998,32767):
            for z in (0, D//2, D):
                a = lower_power(n,z)
                value = D*Q(D-z,D)**n
                self.assertLessEqual(a,value)
                self.assertLessEqual(value,a+n)

    def test_tail_and_prefix_rounding(self):
        from fractions import Fraction
        from radius_lift import D, stats

        for z in (0, 1, D//1000, D//5, 9*D//10, D-1, D):
            x = 1 - Fraction(z, D)
            total = 0
            for i in range(51):
                tail = 0 if i < 2 else 1 - x**i - i*(1-x)*x**(i-1)
                lo, hi, mean_lo, total_hi = stats(i, z, True)
                with self.subTest(i=i, z=z):
                    self.assertEqual(stats(i, z), (lo, hi, mean_lo))
                    self.assertLessEqual(lo, D*tail)
                    self.assertLessEqual(D*tail, hi)
                    self.assertLessEqual(i*mean_lo, D*total)
                    self.assertLessEqual(D*total, total_hi)
                total += tail

    def test_history_charge(self):
        from fractions import Fraction

        for j in range(1, 20):
            y = Fraction(j, 20)
            x = 1-y
            total = 0
            for i in range(2, 60):
                tail = 1 - x**i - i*y*x**(i-1)
                total += tail*(1-tail)*y/x
                first = 1-x**(i-1)
                self.assertLessEqual(total, first + tail)
