"""Generate dense Keccak witness columns and cross-check every permutation."""
from pathlib import Path
import struct
import sys

sys.path.insert(0, str(Path("harness").resolve()))
from rfh import keccak, signed

LANES = struct.Struct("<25Q")
RATE = struct.Struct("<17Q")
ROWS = 3200


def rotate(x, r):
    return ((x << r) | (x >> (64-r))) & keccak.M64


def single_round(a, rc):
    c = [a[i] ^ a[i+5] ^ a[i+10] ^ a[i+15] ^ a[i+20] for i in range(5)]
    d = [c[i-1] ^ rotate(c[(i+1) % 5], 1) for i in range(5)]
    b = [0]*25
    for i, x in enumerate(a):
        y, z = divmod(i, 5)
        b[y+5*((2*z+3*y) % 5)] = rotate(x ^ d[z], keccak.RHO[i])
    for y in range(0, 25, 5):
        row = b[y:y+5]
        for x in range(5):
            b[y+x] = row[x] ^ (~row[(x+1) % 5] & row[(x+2) % 5])
    b[0] ^= rc
    return b


def build(stream, step):
    data = (stream / "joint.rows").read_bytes()
    assert len(data) == ROWS * RATE.size
    header = (stream / "joint.header").read_bytes()
    packet = signed.parse((stream / f"proof-{step}.bin").read_bytes())
    columns = bytearray(ROWS * 4 * LANES.size)
    answers = []
    for r, block in enumerate(RATE.iter_unpack(data)):
        if not (0 < r < 2752 or 3151 < r < 3183):
            state = [0]*25
        for k, lane in enumerate(block):
            state[k] ^= lane
        expected = keccak.keccak_f(state.copy())
        for i, rc in enumerate(keccak.RC, 1):
            state = single_round(state, rc)
            if i % 6 == 0:
                for k, value in enumerate(state):
                    col = 25 * (i//6 - 1) + k
                    struct.pack_into("<Q", columns, 8*(col*ROWS + r), value)
        assert state == expected
        answers.append(LANES.pack(*state)[:32])

    # The full oracle trace ends before the first signature row.
    digits = [(byte >> shift) & 3 for byte in answers[2751] for shift in range(0, 8, 2)]
    checksum = sum(3 - d for d in digits)
    digits += [(checksum >> shift) & 3 for shift in range(0, 10, 2)]
    key = bytearray(b"K" + packet.idx.to_bytes(8, "little"))
    for i, (digit, v) in enumerate(zip(digits, packet.ots, strict=True)):
        for t in range(3):
            row = 2752 + 3*i + t
            message = b"W" + key[1:9] + bytes([i, t]) + v
            assert answers[row] == keccak.keccak256(message)
            if t >= digit:
                v = answers[row]
        key.extend(v)
    assert answers[3182] == keccak.keccak256(key)
    for i, sibling in enumerate(packet.path):
        prev = answers[3182+i]
        pair = sibling + prev if packet.idx >> i & 1 else prev + sibling
        assert answers[3183+i] == keccak.keccak256(b"M" + pair)
    assert answers[3198] == header[:32] and answers[3199] == header[32:64]
    (stream / "joint.states").write_bytes(columns)
    print(f"{ROWS} permutations, {len(columns)//8} dense state words, verified both public digests")


if __name__ == "__main__":
    build(Path(sys.argv[1]), int(sys.argv[2]))
