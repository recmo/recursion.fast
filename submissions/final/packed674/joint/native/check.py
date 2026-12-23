"""Cross-check every written word and exclude overlap with both typed page maps."""
from pathlib import Path
import re
import struct
import sys
import subprocess

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from states import RATE, ROWS, keccak, signed, single_round


def pad(message):
    data = bytearray(message + b'\x01')
    data.extend(bytes(-len(data) % 136))
    data[-1] |= 128
    return data


def check(binary, stream, step, dest, lean):
    proof = stream / f'proof-{step}.bin'
    header = stream / 'joint.header'
    subprocess.run([binary, proof, header, dest, stream / 'setup'], check=True)
    words = memoryview(dest.read_bytes()).cast('Q')
    assert len(words) == 1 << 20 and sys.byteorder == 'little'
    committed = bytearray(len(words))
    source = (lean / 'Lvm6NodeBView.lean').read_text()
    for copy, entries in enumerate([101, 190]):
        text = source.split(f'def comMoves{copy} :', 1)[1].split(':= [', 1)[1].split(']', 1)[0]
        moves = re.findall(r'\((\d+), (\d+), (\d+)\)', text)
        assert len(moves) == entries
        for _, dst, count in moves:
            start, end = int(dst)*64, (int(dst)+int(count))*64
            assert end <= 127 << 13 and not any(committed[start:end])
            committed[start:end] = bytes([1])*(end-start)
    assert sum(committed) == 413248
    committed[127 << 13:] = bytes([1])*(1 << 13)

    def visit(i, w):
        assert not committed[i], ('overlap', i)
        assert words[i] == w, ('mismatch', i)
        committed[i] = 2

    packet = proof.read_bytes()
    joint = signed.parse(packet)
    body = packet[16+len(joint.pi):-4776]
    for base, data in [(29 << 15, pad(b'T'+body[:158063])),
                       (30 << 15, pad(b'T'+body[158063:])),
                       (479 << 11, packet[-4776:])]:
        for j, (word,) in enumerate(struct.iter_unpack('<Q', data)):
            visit(base + j, word)
    rows = (stream / 'joint.rows').read_bytes()
    assert len(rows) == ROWS*136 and rows[:2752*136] == pad(b'T'+body)
    h = header.read_bytes()
    leaf = b'L' + h[64:]
    rows += pad(leaf) + pad(b'N' + bytes(32) + keccak.keccak256(leaf)) + bytes(136*(3712-3202))
    assert len(rows) == 3712*136
    for r, msg in enumerate(RATE.iter_unpack(rows)):
        if not (0 < r < 2752 or 3151 < r < 3183):
            state = [0]*25
        for lane, w in enumerate(msg):
            if 2752 <= r < 3200:
                visit((992 + lane)*1024 + 60 + r - 2752, w)
            elif 3200 <= r < 3202:
                visit((992 + lane)*1024 + 1019 + r - 3200, w)
            state[lane] ^= w
        expected = keccak.keccak_f(state.copy())
        for i, rc in enumerate(keccak.RC, 1):
            state = single_round(state, rc)
            if i % 4 == 0:
                for lane, w in enumerate(state):
                    visit((25*(i//4-1) + lane)*4096 + r, w)
        assert state == expected
    assert all(w == 0 for i, w in enumerate(words) if committed[i] == 0)
    print(f'{committed.count(2)} sponge, stream, X and signature words matched, '
          f'{committed.count(1)} typed and bit-plane words disjoint')


if __name__ == '__main__':
    check(Path(sys.argv[1]), Path(sys.argv[2]), int(sys.argv[3]), Path(sys.argv[4]), Path(sys.argv[5]))
