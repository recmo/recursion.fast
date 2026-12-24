"""Install the step-15 witness sender at the existing two-borrow hook."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "joint"))
from assemble import TIERS, install

def stage(src, out, step):
    if not 3 <= step <= 15:
        raise ValueError(step)
    for tier in TIERS:
        file = f"prover-{tier}.s"
        text = install((src / file).read_bytes(), tier, 2 * (step - 2))
        old = "joint_finish_lvm_joint"
        if text.count(old) != 1:
            raise ValueError(f"{tier} missing signing hook")
        (out / file).write_text(text.replace(old, "handoff_finish_lvm_handoff"))

if __name__ == "__main__":
    stage(Path(sys.argv[1]), Path(sys.argv[2]), int(sys.argv[3]))
