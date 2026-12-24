"""Check the real assembled entry points without requesting any signatures."""
import os
from pathlib import Path
import resource
import subprocess
import sys
import tempfile


def check(asm, engine, stream, step):
    stream = stream.resolve()
    packet = (stream / f"proof-{step}.bin").read_bytes()
    assert len(packet) == 613952
    with tempfile.TemporaryDirectory() as td:
        tmp = Path(td)
        name = f"unified_step_lvm_unified{engine}"
        launcher = f"extern void {name}(void); int main(void) {{ {name}(); return 0; }}\n"
        cc = ["gcc", "-static", "-O2", "-pthread"]
        if "GLIBC_STATIC_LIB" in os.environ:
            cc.append("-L" + os.environ["GLIBC_STATIC_LIB"])
        binary = tmp / "dispatch"
        subprocess.run(cc + [asm, "-x", "c", "-", "-o", binary, "-lm"],
                       input=launcher.encode(), check=True)
        env = dict(os.environ, RF_SETUP=str(stream / "setup"), RF_ORACLE="./no-test-oracle")
        def run():
            return subprocess.run([binary], cwd=tmp, env=env, capture_output=True, timeout=15)
        assert run().returncode == 0
        prev = tmp / "prev.bin"
        prev.write_bytes((stream / f"proof-{step-1}.bin").read_bytes())
        assert run().returncode == 0
        (tmp / "vk.hex").write_bytes((stream / "vk.hex").read_bytes())
        stmt = (stream / "statements").read_bytes()[32*(step-1):32*step]
        (tmp / "prev.stmt").write_text(stmt.hex() + "\n")
        (tmp / "leaf.bin").write_bytes((stream / f"leaf-{step}.bin").read_bytes())
        prev.write_bytes(packet[:-1] + bytes([packet[-1] ^ 1]))
        bad = run()
        assert bad.returncode and b"requires a signed checkpoint" in bad.stderr, bad.stderr
        prev.write_bytes(packet)
        good = run()
        # The valid checkpoint must reach the deliberately absent service.
        assert good.returncode and b"no-test-oracle" in good.stderr, good.stderr
        print(engine, "passed first, regular, altered checkpoint and valid checkpoint dispatch")


if __name__ == "__main__":
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    check(Path(sys.argv[1]).resolve(), sys.argv[2], Path(sys.argv[3]), int(sys.argv[4]))
