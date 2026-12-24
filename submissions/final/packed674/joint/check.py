"""Check the real intermediate under both independently derived statements."""
from pathlib import Path
import os
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path("harness").resolve()))
from rfh import digest, signed


def check(badge, oracle, stream, step, rows):
    vk = (stream / "vk.hex").read_text().strip()
    inputs = [stream / f"leaf-{i}.bin" for i in range(1, step + 1)]
    leaves = digest.leaf_digests(inputs, oracle, 2)
    statements, _ = digest.stream_statements(leaves)
    a, b = statements[-2], leaves[-1]
    packet = (stream / f"proof-{step}.bin").read_bytes()
    joint = signed.parse(packet)
    previous = signed.parse((stream / f"proof-{step-1}.bin").read_bytes())
    assert joint and previous and joint.idx == 2 * step - 2
    assert len(joint.pi) == 225256 and joint.pi[:8] == b"SJoint01"
    assert joint.pi[8:95808] == previous.pi
    assert len(joint.trace) == 2112 and joint.trace[:886] == previous.trace
    assert digest.node_stmt(a, b) == statements[-1]
    sizes = [sum(40 + len(q) for q, _ in part)
             for part in (joint.trace[:886], joint.trace[886:])]
    assert sizes == [158063, 216191]
    root = joint.pi[95808 + 24:95808 + 56]
    assert digest.leaf_stmt(root, 1 << 17) == b
    header = stream / "joint.header"
    header.write_bytes(bytes.fromhex(vk) + a + root + digest.enc64(1 << 17))
    inputs = stream / "joint.rows"
    subprocess.run([rows, stream / f"proof-{step}.bin", header, inputs], check=True)
    lanes = inputs.read_bytes()
    assert len(lanes) == 3200 * 136
    def pad(m):
        p = bytearray(m + b"\x01")
        p.extend(bytes(-len(p) % 136))
        p[-1] |= 128
        return p
    assert lanes[:2752 * 136] == pad(b"T" + packet[16 + len(joint.pi):-4776])
    assert lanes[-136:] == pad(b"N" + previous.pi[56:88] + previous.pi[24:56])
    assert lanes[3151 * 136:3151 * 136 + 9] == b"K" + digest.enc64(joint.idx)
    print(f"proof={len(joint.pi)} file={len(packet)} queries={len(joint.trace)} "
          f"sponge blocks={sum((n+1)//136 + 1 for n in sizes)} separate, "
          f"{(sum(sizes)+1)//136 + 1} joint", flush=True)
    with tempfile.TemporaryDirectory(dir=stream) as directory, subprocess.Popen(
        [badge, "--serve"], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
        env=dict(os.environ, LEAN_NUM_THREADS="1"), text=True,
    ) as proc:
        def expect(label, statement, data, verdict):
            path = Path(directory) / label
            path.write_bytes(data)
            print(vk, statement.hex(), path, file=proc.stdin, flush=True)
            actual, ns = proc.stdout.readline().split()
            print(label, actual, ns, flush=True)
            if verdict != actual:
                raise RuntimeError(f"{label} expected {verdict}")

        expect("previous", a, packet, "accept")
        expect("fresh", b, packet, "accept")
        expect("parent", statements[-1], packet, "reject")
        expect("truncated", a, packet[:-1], "reject")
        for label, offset, c in [("tag", 8, a), ("left", 16 + 840, b),
                                 ("right", 8 + 95808 + 824, a), ("signature", -1, a)]:
            data = bytearray(packet)
            data[offset] ^= 1
            expect(label, c, data, "reject")
        proc.stdin.close()
        if proc.wait():
            raise RuntimeError("joint checker failed")


if __name__ == "__main__":
    check(*map(Path, sys.argv[1:4]), int(sys.argv[4]), Path(sys.argv[5]))
