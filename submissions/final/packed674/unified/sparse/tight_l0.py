"""Reprice the 17/11/9 draw for the revised 65-bit L0 theorem."""
import argparse
from pathlib import Path

import eleven_domain as base
from schedule_screen import ticket

SCHEDULE = ((1 << 23, 132000, 678, 17), *base.SCHEDULE[1:])
NEW = (206778922038, *base.NEW[1:])
NONCE_WIDTHS = base.NONCE_WIDTHS
LIMITS = Path(__file__).with_name("adaptive_limits_132.json")


def profile(width=False):
    if width:
        import width_l0
        return width_l0
    import tight_l0
    return tight_l0


def stage(directory, kind, *, width=False):
    spec = profile(width)
    agreement = spec.SCHEDULE[0][1]
    if any(ticket(i, n, m, q) != limit for i, ((n, m, _, q), limit) in
           enumerate(zip(spec.SCHEDULE, spec.NEW, strict=True))):
        raise ValueError("unexpected ticket price")
    path = directory/("mod.rs" if kind == "native" else "PackedBundle0301.lean")
    edits = {path: base.once(path.read_text(), str(base.NEW[0]), str(spec.NEW[0]))}
    if kind == "lean":
        if f"if l = 0 then {agreement} else" not in (directory/"PackedBundle0320.lean").read_text():
            raise ValueError("stage the tightened marked-family theorem before repricing")
        bound = directory/"PackedBundle0343.lean"
        edits[bound] = base.once(bound.read_text(), "139937+658+20", f"{agreement}+658+20")
    for path, text in edits.items():
        path.write_text(text)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("kind", choices=("lean", "native"))
    parser.add_argument("directory", type=Path)
    parser.add_argument("--width", action="store_true")
    args = parser.parse_args()
    stage(args.directory, args.kind, width=args.width)
