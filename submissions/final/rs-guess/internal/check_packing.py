"""Compile the staged writer. Test it against an independent little-endian decoder."""
from pathlib import Path
import argparse
import collections
import io
import statistics
import subprocess
import tempfile

WIDTHS = ([11] + [6]*7 + [7]*15 + [8]*10 + [7,6,6] + [7]*24 +
          [8] + [7]*24 + [8,9,7] + [7]*5 + [20])
assert len(WIDTHS) == 94 and sum(WIDTHS) == 680
MARK = 3767
HIGH = 4824
MIN = 19638
SAVINGS = (0, 48, 22, 38)


def widths(drop):
    return [w - drop if 8 <= i < 93 else w for i, w in enumerate(WIDTHS)]


def unpack(pi):
    if not MIN <= len(pi) <= 1 << 20 or pi[0] != 83 or pi[7] != 3:
        raise ValueError('bad size or magic')
    marker = pi[MARK]
    tag = marker >> 6
    if not tag:
        if marker:
            raise ValueError('bad padding')
        return pi
    if len(pi) + SAVINGS[tag] > 1 << 20:
        raise ValueError('oversized')
    out = bytearray(pi)
    if tag in (1, 3):
        out.extend(pi[HIGH:HIGH+16])
        out[HIGH:HIGH+16] = bytes(16)
    start = MARK - (32 if tag == 1 else 22)
    out.extend(pi[start+1:MARK])
    out.append((pi[start] & 192) | (marker & 63))
    raw = int.from_bytes(pi[1:7] + pi[3688:start] + bytes([pi[start] & 63]), 'little')
    value = offset = 0
    for w, k in zip(WIDTHS, widths(3 if tag == 1 else 2)):
        value |= (raw % (1 << k)) << offset
        offset += w
        raw >>= k
    if raw:
        raise ValueError('nonzero padding')
    put(out, value)
    return bytes(out)


def put(pi, value):
    data = value.to_bytes(86, 'little')
    pi[1:7], pi[3688:3768] = data[:6], data[6:]


def cases():
    pi = bytearray((i * 73 + 9) % 256 for i in range(22000))
    pi[0], pi[7] = 83, 3
    pi[HIGH:HIGH+16] = bytes(16)
    put(pi, 0)
    for n in (0, 7, 3767, 4839, MIN-1, MIN, MIN+21, MIN+22, MIN+37, MIN+38, MIN+47, MIN+48):
        yield pi[:n], next(k for k in (48,38,22,0) if n-k >= MIN or not k)
    for n in (1 << 20, (1 << 20) + 1):
        yield pi + bytes(n - len(pi)), 48 if n == 1 << 20 else 0
    for j in (0,7,MARK):
        bad = pi.copy()
        bad[j] ^= 1
        yield bad, 0
    for j in range(16):
        bad = pi.copy()
        bad[HIGH+j] = 1
        yield bad, 22
    for i, w in enumerate(WIDTHS):
        for drop, saved in ((3,48), (2,38), (0,0)):
            if not 8 <= i < 93 and drop:
                continue
            put(pi, ((1 << (w-drop))-1) << sum(WIDTHS[:i]))
            yield pi.copy(), saved if 8 <= i < 93 else 48


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('stage', type=Path)
    parser.add_argument('files', nargs='*', type=Path, help='signed files or trace prefixes')
    parser.add_argument('--out', type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as td:
        root = Path(td)
        src = args.stage.resolve()/'src/terminal'
        (root/'check.rs').write_text(f'''
#[path="{src}/front.rs"] mod front;
#[path="{src}/packing.rs"] mod packing;
use std::io::{{Read,Write}};
fn main() {{
    let mut len = [0;8];
    while std::io::stdin().read_exact(&mut len).is_ok() {{
        let mut v = vec![0; usize::from_le_bytes(len)];
        std::io::stdin().read_exact(&mut v).unwrap();
        packing::pack(&mut v);
        std::io::stdout().write_all(&v.len().to_le_bytes()).unwrap();
        std::io::stdout().write_all(&v).unwrap();
    }}
}}
''')
        subprocess.run(['rustc','--edition=2024','-Adead_code',root/'check.rs','-o',root/'check'],check=True)
        samples = list(cases())
        if args.out and len({f.name for f in args.files}) != len(args.files):
            parser.error('output files must have distinct names')
        raw = [f.read_bytes() for f in args.files]
        for data in raw:
            length = int.from_bytes(data[:8], 'little')
            if not MIN <= length <= len(data)-8 or data[8+MARK] != 0:
                parser.error('expected an uncompressed length-prefixed terminal proof')
        samples.extend((r[8:8+int.from_bytes(r[:8],'little')], None) for r in raw)
        data = b''.join(len(pi).to_bytes(8,'little') + pi for pi,_ in samples)
        result = io.BytesIO(subprocess.check_output([root/'check'], input=data))
        savings = []
        for pi, want in samples:
            size = int.from_bytes(result.read(8),'little')
            packed = result.read(size)
            saved = len(pi)-size
            if want is not None:
                assert saved == want, (saved,want)
            if saved or want is None:
                assert unpack(packed) == pi
                if saved == 48:
                    bad = bytearray(packed)
                    bad[MARK-32] |= 2
                    try:
                        unpack(bad)
                    except ValueError:
                        pass
                    else:
                        raise AssertionError('accepted nonzero padding')
            else:
                assert packed == pi
            if want is None:
                j = len(savings)
                if args.out:
                    args.out.mkdir(exist_ok=True, parents=True)
                    (args.out/args.files[j].name).write_bytes(size.to_bytes(8,'little') + packed + raw[j][8+len(pi):])
                print(args.files[j].name,len(pi),size,saved)
                savings.append(saved)
        assert not result.read()
        print(len(samples)-len(raw),'synthetic cases passed')
        if savings:
            print(collections.Counter(savings),statistics.mean(savings))


if __name__ == '__main__':
    main()
