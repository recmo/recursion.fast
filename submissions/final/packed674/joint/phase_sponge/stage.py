"""Generate the three joint sponge modules after phase_typed/stage.py."""
from pathlib import Path
import subprocess
import sys


def stage(base, out):
    out.mkdir(exist_ok=True, parents=True)
    for name, script in [
        ("Lvm6PhBSp", "sponge"),
        ("Lvm6VTwBSp", "fast"),
        ("Subfield32TwinVTwBFast", "fact"),
    ]:
        dest = out / (name + ".lean")
        source = base / dest.name
        if script == "fact" and dest.is_file():
            # Preserve the typed phase's view redirects in this shared module.
            source = dest
        code = subprocess.check_output(
            [sys.executable, "-B", Path(__file__).with_name(script + ".py"), source]
        )
        dest.write_bytes(code)


if __name__ == "__main__":
    stage(Path(sys.argv[1]), Path(sys.argv[2]))
