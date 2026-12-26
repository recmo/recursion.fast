"""Stage the shortened Merkle proof modules in an isolated Lean build directory."""

from pathlib import Path
import re
import sys


def stage(out: Path) -> None:
    src = Path(__file__).resolve().parents[1] / "lean"
    out.mkdir(parents=True, exist_ok=True)
    if out.resolve() == src:
        raise ValueError("use a separate directory for the candidate modules")
    for name in ("BipartiteMerkle", "BipartiteIndex", "PackedBundle0301",
                 "PackedBundle0303", "PackedBundle0318"):
        path = src / (name + ".lean")
        # 181 is both the old leaf query size and the rHa machine register.
        lines = path.read_text().splitlines(keepends=True)
        text = "".join(
            line if "def rHa :" in line or "have h1' : r ≠ 181 := h1" in line
            else re.sub(r"\b181\b", "229", line)
            for line in lines
        )
        text = text.replace("=> 176 | _ => 256", "=> 224 | _ => 256")
        text = text.replace("l.payloadSize = 176", "l.payloadSize = 224")
        text = text.replace("five zero field elements after the eleven",
                            "two zero field elements after the fourteen")
        if name == "BipartiteIndex" and text.count("181") < 2:
            raise ValueError("missing rHa register references")
        (out / path.name).write_text(text)


if __name__ == "__main__":
    stage(Path(sys.argv[1]))
