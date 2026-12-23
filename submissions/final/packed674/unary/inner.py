"""Build the ordinary Pure4 merge at every node, including step 16."""
from hashlib import sha256
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integrated"))
from splice import TIERS


def inner(data, tier):
    if sha256(data).hexdigest() != TIERS[tier][0]:
        raise ValueError(f"unrecognized #674 {tier} assembly")
    # Keep setup and execution in sync. The first selector controls preloading,
    # the second branches to the ordinary prover after parsing the child.
    text = data.decode()
    for pattern, replacement in [
        (r"\tcmpq\t\$28, -4776\(%rcx,%rax\)\n\tsete\t%r12b\n", "\txorl\t%r12d, %r12d\n"),
        (r"\tcmpq\t\$28, 112\(%rbx\)\n\tjne\t(\.LBB\d+_\d+)\n", r"\tjmp\t\1\n"),
    ]:
        text, count = re.subn(pattern, replacement, text)
        if count != 1:
            raise ValueError(f"{tier}: expected exactly one selector, found {count}")
    return text


if __name__ == "__main__":
    src, dst = map(Path, sys.argv[1:])
    dst.mkdir(parents=True, exist_ok=True)
    for tier in TIERS:
        file = f"prover-{tier}.s"
        (dst / file).write_text(inner((src / file).read_bytes(), tier))
