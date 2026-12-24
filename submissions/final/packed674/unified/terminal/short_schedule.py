"""Generate an isolated 17/12/10 overlay from the 6208-byte unary package."""
from pathlib import Path
import argparse
import re

# The first two layers each lose one 256-byte row. Each draw still
# consumes the same number of oracle blocks. Replay indices stay fixed.
OFFSETS = {
    "0301": {12856: 12600, 19264: 18752, 21736: 21224,
             1241277175149: 20807050464, 19231137994910: 54181661054},
    "0335": {4608: 4352, 13056: 12800, 13872: 13616, 3328: 3072, 17416: 16904},
    "0339": {12856: 12600, 17216: 16704},
    "0342": {12920: 12664},
    "0349": {13056: 12800, 12040: 11784, 17416: 16904, 16400: 15888},
    "0354": {12960: 12704, 13976: 13720, 13056: 12800},
    "0356": {16400: 15888},
    "0361": {12040: 11784},
}


def rewrite(name, text):
    changes = OFFSETS.get(name.removeprefix("PackedBundle"))
    if not changes:
        return text
    if name == "PackedBundle0301":
        old = "| .first => 18 | .middle => 13 | .last => 10"
        if text.count(old) != 1:
            raise ValueError("unexpected draw schedule")
        text = text.replace(old, "| .first => 17 | .middle => 12 | .last => 10")
    seen = set()

    def move(match):
        n = int(match[0])
        if n in changes:
            seen.add(n)
            return str(changes[n])
        return match[0]

    result = re.sub(r"\b[0-9]+\b", move, text)
    if changes.keys() != seen:
        raise ValueError(f"{name} missing expected offsets {changes.keys() - seen}")
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("overlay", type=Path)
    args = parser.parse_args()
    args.overlay.mkdir(parents=True, exist_ok=True)
    for suffix in OFFSETS:
        name = "PackedBundle" + suffix
        path = args.source / (name + ".lean")
        (args.overlay / path.name).write_text(rewrite(name, path.read_text()))
