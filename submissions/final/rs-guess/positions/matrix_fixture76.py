"""Factor the fixed 14/11/9 matrix assets into reusable low-bit patterns.

No packet, challenge, or key is an input. Run with the staged r14/src
directory and an output path for the differential-test fixture. Use
--embed TEMPLATE RECOVERED OUTPUT to emit the static Lean input module.
Its strings are checked by the pure Lean setup before use.
"""
from collections import defaultdict
from pathlib import Path
from struct import iter_unpack, pack, unpack_from
import sys


def asset(path):
    data = iter(path.read_bytes())
    buf = bytearray()

    def length(n):
        if n == 15:
            while True:
                k = next(data)
                n += k
                if k != 255:
                    break
        return n

    for tag in data:
        buf.extend(bytes(next(data) for _ in range(length(tag >> 4))))
        lo = next(data, None)
        if lo is None:
            break
        offset = lo + 256*next(data)
        if not 0 < offset <= len(buf):
            raise ValueError("invalid LZ4 offset")
        n = length(tag & 15) + 4
        while n:
            count = min(n, offset)
            start = len(buf) - offset
            buf.extend(buf[start:start+count])
            n -= count
    return buf


def build(src, out):
    blob = asset(src / 'public.bin.lz4')
    plan = asset(src / 'public.bin.plan.lz4')
    assert unpack_from('<8sQQ', blob) == (b'UniTy001', 1648897, 0)
    assert len(blob) == 24*1648898 and len(plan) == 16*32812
    dynamic = {}
    for word, idx, base in iter_unpack('<IIQ', plan):
        i, field = divmod(word, 3)
        assert i not in dynamic and 1 <= i <= 1648897
        assert (idx >= 2**31) == (field == 0)
        idx %= 2**31
        assert idx < (11137 if field else 1756)
        dynamic[i] = field, idx, base
    groups = defaultdict(list)
    coeffs = {}
    patches = bytearray()
    for i, (k, a, b) in enumerate(iter_unpack('<QQQ', blob)):
        if not i:
            continue
        if i in dynamic:
            field, idx, base = dynamic[i]
            if field == 0:
                k = base
            elif field == 1:
                a = 0
            else:
                b = 0
            assert (k >> 2) % 2**20 < 524288 and (k >> 22) + 279 < 2**21
            patches.extend(pack('<QQQII', k, a, b, field, idx))
            continue
        o, x, y = k % 4, (k >> 2) % 2**20, k >> 22
        assert x < 524288 and y < 2**21
        assert not 152555 <= y < 154601
        if 1116163 <= y < 1116171:
            y += 154593 - 1116163
        if 1116175 <= y < 1116265:
            y += 152555 - 1116175
        assert not (1116163 <= y < 1116171 or 1116175 <= y < 1116265)
        coeff = coeffs.setdefault((a, b), len(coeffs))
        groups[o, x >> 7, y >> 6].append(x % 128 + (y % 64)*128 + coeff*8192)

    patterns = {}
    headers = bytearray()
    for (o, x, y), taps in groups.items():
        key = tuple(taps)
        index = patterns.setdefault(key, len(patterns))
        headers.extend(pack('<HHHH', o, x, y, index))
    buf = bytearray(pack('<IIII', len(coeffs), len(patterns), len(groups), len(dynamic)))
    for a, b in coeffs:
        buf.extend(pack('<QQ', a, b))
    for taps in patterns:
        buf.extend(pack(f'<{len(taps)+1}I', len(taps), *taps))
    buf.extend(headers)
    buf.extend(patches)
    out.write_bytes(buf)
    print(f'{len(coeffs)} constants, {len(patterns)} patterns, {len(groups)} groups, '
          f'{len(dynamic)} variable entries, {len(buf)} bytes')


def records(root, name):
    """Read each uninstantiated record, including its variable field if any."""
    plan = {}
    for word, idx, base in iter_unpack('<IIQ', (root/(name+'.plan')).read_bytes()):
        i, field = divmod(word, 3)
        assert i not in plan
        plan[i] = field, idx, base
    data = (root/'fixture0'/name).read_bytes()
    start = 0
    if name.endswith('.bin'):
        tag, terms, aux = unpack_from('<8sQQ', data)
        start = 1 + aux
        assert tag == b'UniTy001' and len(data) == 24*(start+terms)
    for i, record in enumerate(iter_unpack('<QQQ', data)):
        if i >= start:
            yield (*record, *plan.pop(i, (-1, 0, 0)))
    assert not plan


def symbolic_inverse(root, name):
    inv = defaultdict(list)
    for k, y, v, field, idx, base in records(root, name):
        route, atom = 0, ()
        if field == 1:
            route = idx - 2**31 + 1
            y = base
            assert y >= 2**20 and 0 < route <= 1756
        elif field == 2:
            assert idx < 11137
            atom, v = (idx,), 1
        else:
            assert field < 0
        inv[k].append((y, route, v, atom))
    return inv


def times(x, y):
    """Multiply in the binary field modulo X^64 + X^4 + X^3 + X + 1."""
    if not x or not y:
        return 0
    z = 0
    while y:
        if y & 1:
            z ^= x
        x = (x << 1) ^ ((2**64+27) if x >> 63 else 0)
        y >>= 1
    return z


def compare(src, root):
    """Compare every symbolic selector after all three inverse substitutions."""
    for name in ('raw.bin', 'public.bin', 'raw.bin.plan', 'public.bin.plan'):
        path = (root if name.endswith('.plan') else root/'fixture0') / name
        assert asset(src/(name+'.lz4')) == path.read_bytes()
    inv = [symbolic_inverse(root, n+'.inv') for n in ('release', 'reduce0', 'reduce1')]
    counts = defaultdict(int)
    terms = {}

    def emit(k, y, route, coef, atom):
        assert y < 2**21 and k < 2**22 and len(atom) <= 1
        key = (k | y << 22 | route << 43, atom)
        terms[key] = terms.get(key, 0) ^ coef
        counts[len(atom), bool(route)] += 1

    def expand(k, y, route, coef, atom, i):
        # The release acts on private ranges only. The other passes act
        # on dense private prefixes. Missing private rows are zero.
        if (i == 3 or y >= (53*16384, 188718, 163165)[i]
                or (i == 0 and 17*16384 <= y < 48*16384)):
            emit(k, y, route, coef, atom)
            return
        assert not route
        for z, move, v, label in inv[i].get(y, ()):
            new = coef
            if v != 1:
                new = times(coef % 2**64, v) | times(coef >> 64, v) << 64
            expand(k, z, move, new, atom + label, i+1)

    for name in ('raw.bin', 'public.bin'):
        for k, x, y, field, idx, base in records(root, name):
            atom, route = (), 0
            coef = x | y << 64
            if field == 0:
                k, route = base, idx - 2**31 + 1
                assert k >> 22 >= 2**20 and 0 < route <= 1756
            elif field > 0:
                assert idx < 11137 and (y if field == 1 else x) == 0
                atom = (idx,)
                coef = 1 if field == 1 else 1 << 64
            # Merge only the additive selectors.
            at = (k % 4194304) - (k % 4 == 3)
            if name == 'raw.bin':
                expand(at, k >> 22, route, coef, atom, 0)
            else:
                emit(at, k >> 22, route, coef, atom)
        print(name, sum(counts.values()), 'taps', dict(counts))
        counts.clear()
    for key, value in terms.items():
        if value:
            raise ValueError(f'nonzero residual {key} {value}')
    print(f'all {len(terms)} symbolic coefficients cancel')


def digits(x, n):
    alphabet = 'ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_'
    assert 0 <= x < 64**n
    return ''.join(alphabet[(x >> (j*6)) & 63] for j in reversed(range(n)))


def compact_template(template):
    buf = template.read_bytes()
    assert unpack_from('<IIII', buf) == (253, 16741, 34442, 32812)
    out = []
    pos = 16
    for _ in range(253):
        for v in unpack_from('<QQ', buf, pos):
            out.append(digits(v, 11))
        pos += 16
    for _ in range(16741):
        n, = unpack_from('<I', buf, pos)
        pos += 4
        out.append(digits(n, 2))
        for tap in unpack_from(f'<{n}I', buf, pos):
            out.append(digits(tap, 4))
        pos += 4*n
    for _ in range(34442):
        o, x, y, key = unpack_from('<HHHH', buf, pos)
        assert o < 4 and x < 4096 and y < 32768
        out.append(digits(o | x << 2 | y << 14 | key << 29, 8))
        pos += 8
    for k, a, b, field, idx in iter_unpack('<QQQII', buf[pos:]):
        assert k < 2**43 and a < 2 and b == 0 and field < 3
        out.append(digits(k | a << 43 | field << 44 | idx << 46, 10))
    return ''.join(out)


def compact_plan(root, name):
    coeff = {}
    runs = []
    for x, y, v, field, idx, base in records(root, name):
        if field == 1:
            assert v == 1 and 0 <= idx-2**31 < 1756
            tag = 1024 + idx - 2**31
            y = base - 2**20
        elif field == 2:
            tag = 3072 + idx
        else:
            assert field < 0
            tag = coeff.setdefault(v, len(coeff))
        assert x < 2**20 and 0 <= y < 2**21
        if runs:
            a, b, t, n = runs[-1]
            if (x, y, tag) == (a+n, b+n, t):
                runs[-1][-1] += 1
                continue
        runs.append([x, y, tag, 1])
    assert len(coeff) < 1024
    out = [digits(len(coeff), 2)]
    out.extend(digits(c, 11) for c in coeff)
    for x, y, tag, n in runs:
        out.append(digits(x | n << 20, 6))
        out.append(digits(y | tag << 21, 6))
    return ''.join(out)


def embed(template, root, target):
    parts = [compact_template(template)]
    parts.extend(compact_plan(root, name+'.inv') for name in ('release', 'reduce0', 'reduce1'))
    code = ['import DynamicMatrix76Compact', '', 'namespace Trial.Entry.DynamicMatrix', '',
            'def staticSetup (data : String × String × String × String) : Option Child.Shape.Setup :=',
            '  Compact.setup data.1 data.2.1 data.2.2.1 data.2.2.2',
            'def staticInput : String × String × String × String :=',
            '  (' + ', '.join('"' + s + '"' for s in parts) + ')']
    code.extend(['', 'end Trial.Entry.DynamicMatrix', ''])
    target.write_text('\n'.join(code))
    print(f'{target} has {target.stat().st_size} bytes, encoded components {list(map(len,parts))}')


if __name__ == '__main__':
    if sys.argv[1] == '--embed':
        embed(*map(Path, sys.argv[2:]))
    elif sys.argv[1] == '--compare':
        compare(*map(Path, sys.argv[2:]))
    else:
        build(*map(Path, sys.argv[1:]))
