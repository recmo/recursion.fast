"""First-eligible screening under the 21-bit stack and existing list proof.

Run with a candidate29 directory containing unbundled/lean and rows/lean.
No Lean or native code is changed. Each candidate still needs certification.
"""
import argparse
from dataclasses import dataclass
from fractions import Fraction
from itertools import product
from math import expm1, log1p
from pathlib import Path
import re

from first_eligible import layer, w

S, DEN, UNIT = 2**48, 2**64, 2**18
K = 32774, 2052, 132  # degree + 1
BITS = 65, 66, 70
TARGETS = 139937, 11748, 1089
POWER = 7, 4, 3
EXTRA = 3, 2, 1
MASK = 658, 49, 21
WIDTH = 192, 256, 240
BASE = 32, 16, 9
GROUP_LIMITS = 32, 16, 16  # PackedDomainLog.groups, in 2^18 domain positions
NONCE_BITS = 36, 34, 36
FIXED = w.FIXED - sum(x*y for x, y in zip(WIDTH, w.QUERIES))
# PackedBundle0323.load_price now charges *all* passing requests at width 29.
POOL_CAP = (1893*2**93 - 4440) // (33*2**51)


def ceildiv(x, y):
    return -(-x//y)


def trial_logs(text, i):
    """Integer repeated-squaring lower bounds for the same RawTrial witnesses."""
    logs = {}
    for name, row in re.findall(rf'def (test{i}_\d+) : RawTrial := (.*)', text):
        values = []
        for y, p, q in re.findall(r'⟨(\d+),(\d+),(\d+)⟩', row):
            y, v = int(y), int(p)-int(q)
            for _ in range(48):
                y = y*y >> 100
                bit = int(y >= 2**101)
                v = 2*v + bit
                y >>= bit
            values.append(v)
        logs[name] = values
    return logs


def bands(text, i):
    """Reuse the checked cells for fixed degree, replacing fees and prices only."""
    logs = trial_logs(text, i)
    n, d, m, retained, loss = map(int, re.search(
        rf'def layer{i} : Layer := ⟨(.*?)⟩', text)[1].split(','))
    assert (n, d+1, m) == (BASE[i]*UNIT, K[i], TARGETS[i])
    rows = []
    end = 0
    for params, tests in re.findall(rf'def band{i}_\d+ : RawBand := ⟨(.*?),\[(.*?)\],\[', text):
        D, H, B, lo, hi = map(int, params.split(','))
        assert lo <= end and H <= 0 <= B
        end = hi
        terms = []
        for raw in re.findall('⟨(.*?)⟩', tests):
            name, *values = raw.split(',')
            fee, t, wt, a, b, v, cost = map(int, values)
            A, beta, V, x, u = logs[name]
            assert (a, b, v) == (A, beta, V) and cost == fee-u*n-x*(t-1)*(d+1)
            k = max(a, v, 3*a+b-v)
            assert fee*1000*retained >= k*(t*loss*(d+1)*retained+m*(t*(t-1)//2)*1000)
            terms.append((t, wt, k, x, u))
        assert terms
        rows.append((D, H, B, terms))
    assert 0 < len(rows) <= 32 and end == 1 << 30
    return rows, retained, loss


def model(i, raw, power, *, dimension=None):
    k = K[i] if dimension is None else dimension
    p = power
    z = (p+1)**(p+1)
    loss = ceildiv(1000*(p**p*k + z), z*k)
    labels = (2**BITS[i]+1)*k**(p+1)
    tight = []
    for D, H, B, terms in raw:
        D -= sum(wt*u for t, wt, a, x, u in terms)
        C = H*k*S + B*S*(k-1) + sum(wt*(261*S-x*(t-1)*k) for t, wt, a, x, u in terms)
        fees = [(wt, a*t*loss*k, a*(t*(t-1)//2)*1000) for t, wt, a, x, u in terms]
        tight.append((D, C, B*S, fees))
    max_t = max(t for *_, terms in raw for t, *_ in terms)

    def fit(n, m, retained=None):
        # The largest list retained by witness_of_marks minimizes both the
        # collision fee and the correction B*S*(m-degree)/retained.
        r = ceildiv(n*k, m)
        bound = labels // r**(p+1)
        N = bound if retained is None else retained
        if not (k <= m <= n and max_t <= N <= bound):
            return None
        for D, C, b, fees in tight:
            fees_sum = sum(wt*ceildiv(au*N+av*m, 1000*N) for wt, au, av in fees)
            if (D*n+C-m*S*S+fees_sum)*N + b*(m+1-k) > 0:
                return None
        return N

    def search(n):
        # A monotonicity heuristic proposes candidates. Only exact checked
        # points are returned, with no claim of global optimality.
        low, high = k-1, n//8
        while low+1 < high:
            m = (low+high)//2
            if fit(n, m):
                high = m
            else:
                low = m
        if N := fit(n, high):
            return high, p, loss, N

    return fit, search


def static_bounds(i):
    k = K[i]
    assert k == (1 << (15-4*i)) + (6, 4, 4)[i]
    assert dimension_fits(i,k)


def dimension_fits(i, k):
    """Check the existing collision and seed bounds at a proposed dimension."""
    if (2**(15+BITS[i]))**2 * (k+5)**4 * 2**168 > 2**512:
        return False
    assert MASK[i] == 7*(2**w.model.SHORT[i]-1) + 31*(2**w.model.SHORTEST[i]-1)
    # Parameters.seedBound with the production list pruning cutoffs.
    Q = 2**128
    g, cuts = [(6889, [1395, 2955, 6261, 13265]), (128, [9, 26, 81, 257]),
               (11, [2, 4, 10, 28])][i]
    mass = Fraction()
    triples = Q**2*(Q**2-1)*(Q**2-2)
    for j, c in enumerate(cuts):
        t = (c+2)*Q
        mass += Fraction(triples*2**(3*BITS[i])*(k+3-j)**(6+j)*Q**j,
                         t*(t-1)*(t-2*Q)*Q**(6+j)*g**j)
    return mass*Q <= g


def ticket(i, n, m, q, price=1895):
    """Full per-query bound on draw_mass, plus the independent load_price."""
    bad = (m + MASK[i] + 20)*ceildiv(2**40, n)
    t = min(POOL_CAP, (price << (40*q-75))//bad**q)
    assert (33*2**51*t + 4440)*2**139 <= 1893*2**232
    # Reconstruct the actual digest-block accounting, including unused bytes.
    total = bad**4*t*256**4
    for j in range(EXTRA[i]):
        used = min(6, max(0, q-4-6*j))
        total *= bad**used * 256**(32-5*used)
    assert total*2**139 <= price*2**(256*(1+EXTRA[i]))
    return t


@dataclass(frozen=True)
class Choice:
    n: int
    q: int
    ticket: int
    terms: tuple
    cost: Fraction

    @property
    def mean(self):
        return w.BATCH / -expm1(w.BATCH*log1p(-self.ticket/DEN))


def choose(i, n, q, terms, price=1895):
    assert n <= GROUP_LIMITS[i]*UNIT and n <= 2**23
    assert n % (1 << (15-4*i)) == 0
    assert 4+6*(EXTRA[i]-1) < q <= 4+6*EXTRA[i]
    assert q*w.model.WIDTH[i] <= 5376
    assert (n+MASK[i])**q <= 2*n**q
    m = terms[0]
    t = ticket(i, n, m, q, price)
    if t:
        return Choice(n, q, t, terms, q*WIDTH[i]+layer(i, n, q))


def matrix(a, b):
    # Upper triangular 3x3 transient transition, with completion absorbing.
    x, y, z, u, v, w0 = a
    X, Y, Z, U, V, W = b
    return x*X, x*Y+y*U, x*Z+y*V+z*W, u*U, u*V+v*W, w0*W


def work(plan):
    """Exact batch rounding, geometric stages, no optional grinding window."""
    a, b, c = [w.BATCH/t.mean for t in plan]
    powers = [(1-a, a, 0., 1-b, b, 1-c)]
    while sum(powers[-1][:3]) > .001:
        powers.append(matrix(powers[-1], powers[-1]))

    def percentile(tail):
        state = (1., 0., 0., 1., 0., 1.)
        k = 0
        for i in reversed(range(len(powers))):
            longer = matrix(state, powers[i])
            if sum(longer[:3]) > tail:
                state = longer
                k += 1 << i
        return (k+1)*w.BATCH

    return sum(t.mean for t in plan), percentile(.05), percentile(.01)


def screen(src, i):
    static_bounds(i)
    raw = (src / 'unbundled/lean/PackedBands.lean').read_text()
    lite = (src / f'rows/lean/PackedBandLayer{i}.lean').read_text()
    fits = []
    standard = None
    for name, text in [('original', raw), ('compact', lite)]:
        rows, N, loss = bands(text, i)
        for p in range(1, 11):
            fit, search = model(i, rows, p)
            if p == POWER[i]:
                assert fit(BASE[i]*UNIT, TARGETS[i], N)
                standard = TARGETS[i], p, loss, N, name
            fits.append((name, search))
    assert standard is not None
    options = []
    by_q = {}
    shorter = 0
    for units in range(1, GROUP_LIMITS[i]+1):
        n = units*UNIT
        candidates = [(*terms, name) for name, f in fits if (terms := f(n))]
        if not candidates:
            continue
        terms = min(candidates)
        if i == 0:
            shorter = max(shorter, ticket(i, n, terms[0], 16))
        for q in range(4+6*(EXTRA[i]-1)+1, min(5376//w.model.WIDTH[i], 4+6*EXTRA[i])+1):
            t = choose(i, n, q, terms)
            if t:
                by_q[q] = min(by_q.get(q, float('inf')), t.mean)
                if t.mean < 5e9:
                    options.append(t)
    print(f'L{i} best mean trials by q (millions)',
          ' '.join(f'{q}={trials/1e6:.3g}' for q, trials in sorted(by_q.items())))
    if shorter:
        print(f'L0 hypothetical q=16 with one fewer continuation, best mean {DEN/shorter/1e9:.3f}B')
    # Refine the chosen opening counts down to the native CRT block size.
    # Reuse the compact cells, all agreements and retained list lengths.
    # For each draw bit budget find the first block count that meets the
    # ticket target, then recheck the complete integer mixture budget.
    fine = []
    fit, _ = model(i, rows, POWER[i])
    q = (17, 12, 9)[i]
    block = 1 << (15-4*i)
    m = standard[0]
    for b in range(32, 39):
        minimum = ceildiv(140*DEN, 1 << b)
        lo, hi = 1, BASE[i]*UNIT//block
        while lo+1 < hi:
            mid = (lo+hi)//2
            if ticket(i, block*mid, m, q) >= minimum:
                hi = mid
            else:
                lo = mid
        n = block*hi
        if ticket(i, n, m, q) >= minimum and fit(n, m, N):
            fine.append(choose(i, n, q, standard))
    return standard, options, fine


def nonce_minimum(t):
    # Three draw failure bounds exp(-140) plus the unchanged non-draw
    # union bound below 2^-210 give native overflow probability < 2^-200.
    return (ceildiv(140*DEN, t.ticket)-1).bit_length()


def projected(trials):
    return (.021*(667.66 + 62e-9*trials), .035*(350 + 53e-9*trials))


def display(name, plan):
    mean, p95, p99 = work(plan)
    timed, secure = projected(p99)
    print(f'{name:14s}', '/'.join(str(t.n) for t in plan), '/'.join(str(t.q) for t in plan),
          f'{float(FIXED+sum(t.cost for t in plan)):.3f}',
          *(f'{x/1e6:.2f}' for x in (mean, p95, p99)), f'{timed:.3f} {secure:.3f}')
    print('  tickets', [t.ticket for t in plan], 'required draw bits', [nonce_minimum(t) for t in plan])
    print('  (agreement, power, allowance in 1/1000, retained, source)',
          *(t.terms for t in plan))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('stage', type=Path)
    args = parser.parse_args()
    base, options, fine = zip(*(screen(args.stage, i) for i in range(3)))
    old = tuple(choose(i, BASE[i]*UNIT, w.QUERIES[i], base[i], 512) for i in range(3))
    assert tuple(t.ticket for t in old) == w.TICKETS
    assert abs(work(old)[0] - w.work((0, 0, 0))[1]) < 1
    assert tuple(work(old)[1:]) == tuple(w.work((0, 0, 0))[2:])
    proposed = tuple(choose(i, BASE[i]*UNIT, q, base[i]) for i, q in enumerate((17, 12, 9)))
    assert tuple(t.ticket for t in proposed) == (77010469981, 200535640034, 37817565423)
    assert all(nonce_minimum(t) <= b for t, b in zip(proposed, NONCE_BITS))
    assert FIXED + sum(t.q * row for t, row in zip(proposed, WIDTH)) == 19776
    for i, t in enumerate(proposed):
        bad = (TARGETS[i]+MASK[i]+20)*ceildiv(2**40, t.n)
        assert (t.ticket+1)*bad**t.q > 1895 << (40*t.q-75)
        switch = 1895*2**53//(9+t.q)
        assert 0 < switch < DEN and (9+t.q)*switch*2**139 <= 1895*DEN*2**128

    print('name domains q mean_bytes mean_M p95_M p99_M p99_timed_s p99_secure_s')
    display('candidate29', old)
    display('unchanged', proposed)
    aligned = [plan for plan in product(*fine) if
               sum(map(nonce_minimum, plan)) <= sum(NONCE_BITS) and max(projected(work(plan)[2])) < 20]
    display('CRT aligned', min(aligned, key=lambda p: sum(t.cost for t in p)))
    # A rejected slower or larger point can never improve the frontier.
    # Preserve the nonce-width dimension because it is a joint budget.
    def frontier(rows):
        return [r for r in rows if not any(t.cost <= r.cost and t.ticket > r.ticket for t in rows)]

    feasible = []
    for plan in product(*(frontier(rows) for rows in options)):
        if sum(map(nonce_minimum, plan)) > sum(NONCE_BITS):
            continue
        mean, _, p99 = work(plan)
        if max(projected(p99)) < 20:
            feasible.append((sum(t.cost for t in plan), mean, p99, plan))
    feasible.sort(key=lambda t: t[:3])
    for name, test in (
        ('coarse best', lambda _: True),
        ('fixed bits', lambda p: all(nonce_minimum(t) <= b for t, b in zip(p, NONCE_BITS))),
        ('high margin', lambda p: max(projected(work(p)[2])) < 16),
    ):
        result = next((p for *_, p in feasible if test(p)), None)
        if result is not None:
            display(name, result)


if __name__ == '__main__':
    main()
